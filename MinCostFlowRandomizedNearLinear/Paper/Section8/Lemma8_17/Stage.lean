module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_17.Round

/-!
# The names in a stage

`phi` is the vertex `φ_j(v)` whose name `v` carries after `j` rounds, and `successes` counts the rounds with
`ω < 1/8`. After `κ` such rounds all names in a candidate are equal.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

namespace Lemma8_17

variable {V E : Type*} [Fintype V] [Fintype E] {H : CutGraph V E} {𝓡 : TreeRules H}
  {P : ℕ → Setoid V} {i : ℕ} {cand : Setoid V}

/-- The vertex `φ_j(v)` whose name `v` carries after `j` rounds. -/
noncomputable def phi (𝓡 : TreeRules H) (P : ℕ → Setoid V) (i : ℕ) (cand : Setoid V) (ω : ℕ → ℝ) :
    ℕ → V → V
  | 0 => id
  | j + 1 => fun v => phi 𝓡 P i cand ω j (𝓡.partner P i (𝓡.stageState P i cand ω j) (ω j) v)

/-- "Every name is the original name of some vertex." -/
theorem name_eq (ω : ℕ → ℝ) (j : ℕ) (v : V) :
    (𝓡.stageState P i cand ω j).name v = 𝓡.name (phi 𝓡 P i cand ω j v) := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => exact ih _

/-- The state after `j` rounds depends only on the first `j` random numbers. -/
theorem stageState_congr {ω ω' : ℕ → ℝ} {j : ℕ} (h : ∀ k < j, ω k = ω' k) :
    𝓡.stageState P i cand ω j = 𝓡.stageState P i cand ω' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [TreeRules.stageState]
    rw [ih fun k hk => h k (by omega), h j (by omega)]

theorem phi_congr {ω ω' : ℕ → ℝ} {j : ℕ} (h : ∀ k < j, ω k = ω' k) :
    phi 𝓡 P i cand ω j = phi 𝓡 P i cand ω' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [phi]
    rw [ih fun k hk => h k (by omega), h j (by omega), stageState_congr fun k hk => h k (by omega)]

/-- The number of the first `j` rounds with `ω < 1/8`. -/
noncomputable def successes (ω : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => successes ω j + if ω j < 1 / 8 then 1 else 0

theorem successes_congr {ω ω' : ℕ → ℝ} {j : ℕ} (h : ∀ k < j, ω k = ω' k) :
    successes ω j = successes ω' j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [successes, ih fun k hk => h k (by omega), h j (by omega)]

/-- The index of the current bit. -/
theorem bit_eq (hH : H.IsValid) (ω : ℕ → ℝ) (j : ℕ) :
    (𝓡.stageState P i cand ω j).bit = min (successes ω j) (H.κ - 1) := by
  have := hH.κ_ge
  induction j with
  | zero => simp [TreeRules.stageState, successes]
  | succ j ih =>
    simp only [TreeRules.stageState, TreeRules.round, successes, ih]
    by_cases h : ω j < 1 / 8
    · simp only [h, true_and, ite_true]
      split_ifs <;> omega
    · simp only [h, false_and, ite_false]
      omega

/-- "All names in this child now have the same current bit. Later rounds copy names only inside
candidates, so the names in a candidate keep agreeing on this bit." -/
theorem names_agree (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hP : IsSequence H P i) {ω : ℕ → ℝ}
    (hω : ∀ k, 0 ≤ ω k ∧ ω k < 1) (j : ℕ) {v v' : V} (hv : 0 < H.crossing (P i) v)
    (hv' : 0 < H.crossing (P i) v') (hc : (𝓡.stageState P i cand ω j).cand v v') {b : ℕ}
    (hb : b < successes ω j) (hbκ : b < H.κ) :
    ((𝓡.stageState P i cand ω j).name v).testBit b =
      ((𝓡.stageState P i cand ω j).name v').testBit b := by
  induction j generalizing v v' with
  | zero => exact absurd hb (Nat.not_lt_zero _)
  | succ j ih =>
    set s := 𝓡.stageState P i cand ω j with hs
    have hc' : childrenOf 𝓡 P i s v v' := hc
    obtain ⟨hu, hvu⟩ := partner_child hH h𝓡 hP s hv (hω j).1 (hω j).2
    obtain ⟨hu', hvu'⟩ := partner_child hH h𝓡 hP s hv' (hω j).1 (hω j).2
    have huu := (childrenOf 𝓡 P i s).trans ((childrenOf 𝓡 P i s).symm hvu)
      ((childrenOf 𝓡 P i s).trans hc' hvu')
    change (s.name (𝓡.partner P i s (ω j) v)).testBit b =
      (s.name (𝓡.partner P i s (ω j) v')).testBit b
    by_cases hold : b < successes ω j
    · exact ih hu hu' huu.1 hold
    · -- The bit `b` is the current bit of a round with `ω < 1/8`.
      have h8 : ω j < 1 / 8 := by
        by_contra h
        simp only [successes, h, ite_false] at hb
        omega
      have hbit : s.bit = b := by
        rw [hs, bit_eq hH]
        simp only [successes, h8, ite_true] at hb
        omega
      have hm := (partner_marked hH h𝓡 hP s hv (hω j).1 h8).2
      have hm' := (partner_marked hH h𝓡 hP s hv' (hω j).1 h8).2
      have hside := (hm.symm.trans huu.2).trans hm'
      simp only [TreeRules.side, hbit, Bool.not_eq_true'] at hside
      rcases h1 : (s.name (𝓡.partner P i s (ω j) v)).testBit b <;>
        rcases h2 : (s.name (𝓡.partner P i s (ω j) v')).testBit b <;> simp_all

/-- "If `ω < 1/8` in at least `κ` rounds, then the names in each candidate agree on all `κ` bits, so they
are equal." -/
theorem phi_agree (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hP : IsSequence H P i) {ω : ℕ → ℝ}
    (hω : ∀ k, 0 ≤ ω k ∧ ω k < 1) {j : ℕ} (hj : H.κ ≤ successes ω j) {v v' : V}
    (hv : 0 < H.crossing (P i) v) (hv' : 0 < H.crossing (P i) v')
    (hc : (𝓡.stageState P i cand ω j).cand v v') :
    phi 𝓡 P i cand ω j v = phi 𝓡 P i cand ω j v' := by
  refine h𝓡.name_injective ?_
  rw [← name_eq, ← name_eq]
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < H.κ
  · exact names_agree hH h𝓡 hP hω j hv hv' hc (by omega) hb
  · have hlt : ∀ v, (𝓡.stageState P i cand ω j).name v < 2 ^ b := fun v => by
      rw [name_eq]
      exact (h𝓡.name_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow (hlt v), Nat.testBit_lt_two_pow (hlt v')]

/-- `μ(z)` is at most the value of every vector that is constant on the candidates. -/
theorem distToConst_le (Q cand : Setoid V) (z c : V → ℝ) (hc : ∀ v v', cand v v' → c v = c v') :
    distToConst H Q cand z ≤ ∑ v, (H.crossing Q v : ℝ) * |z v - c v| := by
  refine ciInf_le (f := fun c : { c : V → ℝ // ∀ v v', cand v v' → c v = c v' } =>
    ∑ v, (H.crossing Q v : ℝ) * |z v - c.1 v|) ⟨0, ?_⟩ ⟨c, hc⟩
  rintro _ ⟨c, rfl⟩
  exact Finset.sum_nonneg fun v _ => by positivity

/-- `Δ_j = ∑_v d̄_v |z_v - z_{φ_j(v)}|`. -/
noncomputable def Δ (𝓡 : TreeRules H) (P : ℕ → Setoid V) (i : ℕ) (cand : Setoid V) (z : V → ℝ)
    (ω : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ v, roundedDegree H (P i) v * |z v - z (phi 𝓡 P i cand ω j v)|

theorem roundedDegree_nonneg (Q : Setoid V) (v : V) : 0 ≤ roundedDegree H Q v :=
  (Nat.cast_nonneg _).trans (le_roundedDegree Q v)

/-- The case in which the names of every candidate are equal: `μ(z) ≤ Δ_j`. -/
theorem dist_le_of_agree (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hP : IsSequence H P i) {ω : ℕ → ℝ}
    (hω : ∀ k, 0 ≤ ω k ∧ ω k < 1) {j : ℕ} (hj : H.κ ≤ successes ω j) (z : V → ℝ) :
    distToConst H (P i) (𝓡.stageState P i cand ω j).cand z ≤ Δ 𝓡 P i cand z ω j := by
  classical
  let C := (𝓡.stageState P i cand ω j).cand
  -- On every candidate that meets `V_+`, take the price of the vertex that all its vertices name.
  let c : V → ℝ := fun v =>
    if h : ∃ u, 0 < H.crossing (P i) u ∧ C v u then z (phi 𝓡 P i cand ω j h.choose) else 0
  have hcv : ∀ v u, 0 < H.crossing (P i) u → C v u → c v = z (phi 𝓡 P i cand ω j u) := by
    intro v u hu hvu
    have h : ∃ u, 0 < H.crossing (P i) u ∧ C v u := ⟨u, hu, hvu⟩
    simp only [c, h, dite_true]
    rw [phi_agree hH h𝓡 hP hω hj h.choose_spec.1 hu (C.trans (C.symm h.choose_spec.2) hvu)]
  refine (distToConst_le (P i) C z c fun v v' hvv => ?_).trans ?_
  · by_cases h : ∃ u, 0 < H.crossing (P i) u ∧ C v u
    · obtain ⟨u, hu, hvu⟩ := h
      rw [hcv v u hu hvu, hcv v' u hu (C.trans (C.symm hvv) hvu)]
    · have h' : ¬∃ u, 0 < H.crossing (P i) u ∧ C v' u :=
        fun ⟨u, hu, hvu⟩ => h ⟨u, hu, C.trans hvv hvu⟩
      simp only [c, h, h', dite_false]
  · refine Finset.sum_le_sum fun v _ => ?_
    rcases Nat.eq_zero_or_pos (H.crossing (P i) v) with h | h
    · rw [h, Nat.cast_zero, zero_mul]
      exact mul_nonneg (roundedDegree_nonneg _ _) (abs_nonneg _)
    · rw [hcv v v h (C.refl v)]
      exact mul_le_mul_of_nonneg_right (le_roundedDegree _ _) (abs_nonneg _)

/-- The other case: "we use a constant vector `c` whose value is the price of one vertex. Hence
`μ(z) ≤ d(V) |z|_H ≤ 2 W |z|_H`." -/
theorem dist_le_always (hH : H.IsValid) (Q C : Setoid V) (z : V → ℝ) :
    distToConst H Q C z ≤ 2 * H.W * H.variation z := by
  have hcard := hH.two_le
  obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine (distToConst_le Q C z (fun _ => z u) fun _ _ _ => rfl).trans ?_
  calc ∑ v, (H.crossing Q v : ℝ) * |z v - z u|
      ≤ ∑ v, (H.crossing Q v : ℝ) * H.variation z := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (abs_sub_le_variation hH z u v) (Nat.cast_nonneg _)
    _ = ((∑ v, H.crossing Q v : ℕ) : ℝ) * H.variation z := by rw [← Finset.sum_mul, Nat.cast_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (variation_nonneg z)
        exact_mod_cast sum_crossing_le Q

/-- "Taking the expectation over `ω`": the average of `Δ_{j+1}` over the number of round `j + 1` is at most
`2 Λ p(ẑ) + Δ_j`. -/
theorem average_Δ_step (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hP : IsSequence H P i) (s : StageState V)
    (φ : V → V) (z : ℕ → Finset V → ℝ) :
    average (fun a : Fin (2 ^ (128 * H.κ)) => ∑ v, roundedDegree H (P i) v *
        |atVertices P i z v -
          atVertices P i z (φ (𝓡.partner P i s ((a : ℕ) / ((2 ^ (128 * H.κ) : ℕ) : ℝ)) v))|) ≤
      2 * H.Λ * priceSize H P i z +
        ∑ v, roundedDegree H (P i) v * |atVertices P i z v - atVertices P i z (φ v)| := by
  have hpair := h𝓡.pair P i s.cand (TreeRules.side s) hP
  set J := 𝓡.pair P i s.cand (TreeRules.side s)
  set x := atVertices P i z
  have hrow : ∀ v, average (fun a : Fin (2 ^ (128 * H.κ)) => roundedDegree H (P i) v *
      |x v - x (φ (𝓡.partner P i s ((a : ℕ) / ((2 ^ (128 * H.κ) : ℕ) : ℝ)) v))|) =
      ∑ u, J v u * |x v - x (φ u)| := by
    intro v
    rcases Nat.eq_zero_or_pos (H.crossing (P i) v) with h | h
    · simp only [roundedDegree_zero h, zero_mul]
      rw [average_const]
      refine (Finset.sum_eq_zero fun u _ => ?_).symm
      have : J v u = 0 := by
        by_contra hne
        exact absurd (hpair.support v u hne).1 (by omega)
      rw [this, zero_mul]
    · rw [average_const_mul, average_partner hH h𝓡 hP s h fun u => |x v - x (φ u)|, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      change _ * (J v u / _ * _) = _
      rw [← mul_assoc, mul_div_cancel₀ _ (roundedDegree_pos h).ne']
  rw [average_sum, Finset.sum_congr rfl fun v _ => hrow v]
  have hcol : ∀ u, ∑ v, J v u ≤ roundedDegree H (P i) u := by
    intro u
    rcases Nat.eq_zero_or_pos (H.crossing (P i) u) with h | h
    · rw [Finset.sum_eq_zero fun v _ => ?_]
      · exact roundedDegree_nonneg _ _
      · by_contra hne
        exact absurd (hpair.support v u hne).2 (by omega)
    · rw [← hpair.row_sum u h]
      exact (Finset.sum_congr rfl fun v _ => hpair.symm v u).le
  calc ∑ v, ∑ u, J v u * |x v - x (φ u)|
      ≤ ∑ v, ∑ u, (J v u * |x v - x u| + J v u * |x u - x (φ u)|) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hpair.nonneg v u)
    _ = ∑ v, ∑ u, J v u * |x v - x u| + ∑ u, (∑ v, J v u) * |x u - x (φ u)| := by
        simp only [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
    _ ≤ _ := add_le_add (hpair.cost z) (Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_right (hcol u) (abs_nonneg _))

end Lemma8_17

end MinCostFlowRandomizedNearLinear
