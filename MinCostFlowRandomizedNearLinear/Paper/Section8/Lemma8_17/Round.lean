module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_17.Average
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_17.Graph

/-!
# One round of Algorithm 7

The partner of a vertex has the probabilities `J_{vv'} / d̄_v`, lies in the same child, and is marked if
`ω < 1/8`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

namespace Lemma8_17

variable {V E : Type*} [Fintype V] [Fintype E] {H : CutGraph V E}

theorem up_natCast {d : ℕ} (hd : 0 < d) : up (d : ℝ) = 2 ^ Nat.clog 2 d := by
  have h : ¬(d : ℝ) ≤ 0 := by
    rw [not_le]
    exact_mod_cast hd
  have h2 := Int.clog_natCast (R := ℝ) 2 d
  rw [up, ite_eq_right h, h2, zpow_natCast]

theorem le_roundedDegree (P : Setoid V) (v : V) : (H.crossing P v : ℝ) ≤ roundedDegree H P v := by
  rcases Nat.eq_zero_or_pos (H.crossing P v) with h | h
  · simp [roundedDegree, h, up]
  · rw [roundedDegree, up_natCast h]
    exact_mod_cast Nat.le_pow_clog (by norm_num) _

theorem roundedDegree_pos {P : Setoid V} {v : V} (h : 0 < H.crossing P v) :
    0 < roundedDegree H P v :=
  lt_of_lt_of_le (by exact_mod_cast h) (le_roundedDegree P v)

theorem roundedDegree_zero {P : Setoid V} {v : V} (h : H.crossing P v = 0) :
    roundedDegree H P v = 0 := by
  simp [roundedDegree, h, up]

/-- "`R ≤ 2^(5κ+1)` is a power of two", in the form that we need. -/
theorem R_eq (hH : H.IsValid) : ∃ ρ, H.R = 2 ^ ρ ∧ ρ + 1 ≤ 63 * H.κ := by
  obtain ⟨j, hj⟩ := hH.κ_powTwo
  have h32 := hH.κ_ge
  have hlt : j < 2 ^ j := Nat.lt_two_pow_self
  rw [← hj] at hlt
  rcases hH.m_eq with h | h
  · refine ⟨39 + 4 * j, ?_, by omega⟩
    simp only [CutGraph.R, CutGraph.Q₀, CutGraph.A, CutGraph.Γ, CutGraph.Λ, h, CutGraph.K, hj]
    ring
  · refine ⟨45 + 5 * j, ?_, by omega⟩
    simp only [CutGraph.R, CutGraph.Q₀, CutGraph.A, CutGraph.Γ, CutGraph.Λ, h, CutGraph.K, hj]
    ring

/-- "So all partial sums are multiples of `2^(-128 κ)`". -/
theorem grid_div (hH : H.IsValid) {P : Setoid V} {v : V} (hv : 0 < H.crossing P v) {x : ℝ}
    (hx : 0 ≤ x) (hg : OnGrid ((2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹) x) :
    ∃ c : ℕ, x / roundedDegree H P v = c / ((2 ^ (128 * H.κ) : ℕ) : ℝ) := by
  obtain ⟨a, rfl⟩ := hg
  obtain ⟨ρ, hR, hρ⟩ := R_eq hH
  have hpos : (0 : ℝ) < (2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹ := by rw [hR]; positivity
  have ha : 0 ≤ a := by
    have := nonneg_of_mul_nonneg_left hx hpos
    exact_mod_cast this
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  have hd : Nat.clog 2 (H.crossing P v) ≤ H.κ := by
    refine Nat.clog_le_of_le_pow ?_
    have := two_mul_W_le hH
    have := crossing_le (H := H) P v
    omega
  obtain ⟨t, ht⟩ : ∃ t, 128 * H.κ = 64 * H.κ + (ρ + 1) + Nat.clog 2 (H.crossing P v) + t :=
    ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  refine ⟨n * 2 ^ t, ?_⟩
  rw [roundedDegree, up_natCast hv, hR, ht]
  push_cast
  field_simp
  ring

section Round

variable {𝓡 : TreeRules H} {P : ℕ → Setoid V} {i : ℕ}

/-- The children of a round. -/
noncomputable def childrenOf (𝓡 : TreeRules H) (P : ℕ → Setoid V) (i : ℕ) (s : StageState V) :
    Setoid V :=
  (roundData H P i s.cand (TreeRules.side s)).children
    (𝓡.split (roundData H P i s.cand (TreeRules.side s)))

/-- The vertex `v` is marked after the round. -/
def Marked (𝓡 : TreeRules H) (P : ℕ → Setoid V) (i : ℕ) (s : StageState V) (v : V) : Prop :=
  IsMarked H (P i) (TreeRules.side s) (𝓡.split (roundData H P i s.cand (TreeRules.side s))) v

/-- A vertex outside `V_+` keeps its name. -/
theorem partner_of_zero (s : StageState V) {ω : ℝ} (hω : 0 ≤ ω) {v : V}
    (hv : H.crossing (P i) v = 0) : 𝓡.partner P i s ω v = v := by
  classical
  unfold TreeRules.partner
  simp only [roundedDegree_zero hv, div_zero, not_lt.mpr hω, decide_false]
  rw [List.findIdx_eq_length_of_false (by simp)]
  simp

variable (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hP : IsSequence H P i) (s : StageState V)

include hH h𝓡 hP

/-- The partner of `v ∈ V_+` is the entry of the row at which the partial sum exceeds `ω`. -/
theorem partner_spec {v : V} (hv : 0 < H.crossing (P i) v) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω < 1) :
    let row := 𝓡.order (Marked 𝓡 P i s) v
    let J := 𝓡.pair P i s.cand (TreeRules.side s) v
    ∃ k, ∃ hk : k < row.length, 𝓡.partner P i s ω v = row[k] ∧
      ((row.take k).map J).sum / roundedDegree H (P i) v ≤ ω ∧
      ω < ((row.take (k + 1)).map J).sum / roundedDegree H (P i) v := by
  classical
  intro row J
  have hpair := h𝓡.pair P i s.cand (TreeRules.side s) hP
  have hd := roundedDegree_pos hv
  obtain ⟨hnodup, hmem⟩ := h𝓡.order_mem (Marked 𝓡 P i s) v
  have hsum : (row.map J).sum = roundedDegree H (P i) v := by
    rw [← hpair.row_sum v hv, ← List.sum_toFinset _ hnodup]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp [hmem u]
  obtain ⟨k, hk, hk1, hk2, hk3⟩ := findIdx_spec (row := row)
    (S := fun k => ((row.take k).map J).sum / roundedDegree H (P i) v) (ω := ω)
    (p := fun v' => decide (ω < ((row.take (row.idxOf v' + 1)).map J).sum / roundedDegree H (P i) v))
    (by
      intro k hk
      simp only [decide_eq_true_eq]
      rw [hnodup.idxOf_getElem k hk])
    (by simpa using h0)
    (by
      simp only [List.take_length]
      rwa [hsum, div_self hd.ne'])
  refine ⟨k, hk, ?_, hk2, hk3⟩
  have : 𝓡.partner P i s ω v = (row[row.findIdx fun v' => decide (ω <
      ((row.take (row.idxOf v' + 1)).map J).sum / roundedDegree H (P i) v)]?).getD v := by
    unfold TreeRules.partner
    simp only [row, J]
    congr!
  rw [this, hk1, List.getElem?_eq_getElem hk, Option.getD_some]

/-- The partner has a positive entry in the row. -/
theorem partner_pos {v : V} (hv : 0 < H.crossing (P i) v) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω < 1) :
    0 < 𝓡.pair P i s.cand (TreeRules.side s) v (𝓡.partner P i s ω v) := by
  obtain ⟨k, hk, hp, h2, h3⟩ := partner_spec hH h𝓡 hP s hv h0 h1
  have h4 := (div_lt_div_iff_of_pos_right (roundedDegree_pos hv)).mp (h2.trans_lt h3)
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append] at h4
  rw [hp]
  simpa using h4

/-- The partner is in `V_+` and in the same child. -/
theorem partner_child {v : V} (hv : 0 < H.crossing (P i) v) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω < 1) :
    0 < H.crossing (P i) (𝓡.partner P i s ω v) ∧ childrenOf 𝓡 P i s v (𝓡.partner P i s ω v) := by
  have hpair := h𝓡.pair P i s.cand (TreeRules.side s) hP
  have h := partner_pos hH h𝓡 hP s hv h0 h1
  exact ⟨(hpair.support _ _ h.ne').2, hpair.same_child _ _ h⟩

/-- "Suppose `ω < 1/8`. By Lemma 8.15(c) and the order of the entries, every `v ∈ V_+` chooses a marked
partner." -/
theorem partner_marked {v : V} (hv : 0 < H.crossing (P i) v) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω < 1 / 8) :
    Marked 𝓡 P i s (𝓡.partner P i s ω v) := by
  classical
  obtain ⟨k, hk, hp, h2, h3⟩ := partner_spec hH h𝓡 hP s hv h0 (by linarith)
  have hpair := h𝓡.pair P i s.cand (TreeRules.side s) hP
  obtain ⟨hnodup, hmem⟩ := h𝓡.order_mem (Marked 𝓡 P i s) v
  have hsorted := h𝓡.order_marked (Marked 𝓡 P i s) v
  set row := 𝓡.order (Marked 𝓡 P i s) v
  set J := 𝓡.pair P i s.cand (TreeRules.side s) v
  rw [hp]
  by_contra hnot
  have hd := roundedDegree_pos hv
  -- Otherwise all marked vertices come before the entry `k`, and their sum exceeds `ω`.
  have hsum : ∑ u with Marked 𝓡 P i s u, J u ≤ ((row.take k).map J).sum := by
    rw [← List.sum_toFinset _ (hnodup.sublist (List.take_sublist _ _))]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hpair.nonneg _ _
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem (hmem u)
    have hu' := (Finset.mem_filter.mp hu).2
    rw [List.mem_toFinset, List.mem_take_iff_getElem]
    refine ⟨l, ?_, rfl⟩
    have : l < k := by
      by_contra hkl
      rcases Nat.lt_or_eq_of_le (not_lt.mp hkl) with h | h
      · exact hnot (List.pairwise_iff_getElem.mp hsorted k l hk hl h hu')
      · subst h
        exact hnot hu'
    omega
  have h4 : roundedDegree H (P i) v / 8 ≤ ∑ u with Marked 𝓡 P i s u, J u := by
    have := hpair.marked_sum v hv
    refine this.trans_eq (Finset.sum_congr ?_ fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter]
    rfl
  have h5 := (div_le_iff₀ hd).mp h2
  have h6 : ω * roundedDegree H (P i) v < 1 / 8 * roundedDegree H (P i) v :=
    mul_lt_mul_of_pos_right h1 hd
  linarith

/-- "The choice of `v'` has exactly the stated probabilities." -/
theorem average_partner {v : V} (hv : 0 < H.crossing (P i) v) (g : V → ℝ) :
    average (fun a : Fin (2 ^ (128 * H.κ)) =>
        g (𝓡.partner P i s ((a : ℕ) / ((2 ^ (128 * H.κ) : ℕ) : ℝ)) v)) =
      ∑ u, 𝓡.pair P i s.cand (TreeRules.side s) v u / roundedDegree H (P i) v * g u := by
  have hpair := h𝓡.pair P i s.cand (TreeRules.side s) hP
  have hN : 0 < 2 ^ (128 * H.κ) := by positivity
  have hN' : ((2 ^ (128 * H.κ) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  choose c hc using fun u => grid_div hH hv (hpair.nonneg v u) (hpair.grid v u)
  obtain ⟨hnodup, hmem⟩ := h𝓡.order_mem (Marked 𝓡 P i s) v
  have hS : ∀ l : List V, (l.map (𝓡.pair P i s.cand (TreeRules.side s) v)).sum /
      roundedDegree H (P i) v = ((l.map c).sum : ℕ) / ((2 ^ (128 * H.κ) : ℕ) : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      simp only [List.map_cons, List.sum_cons, add_div, ih, hc u, Nat.cast_add]
  have hcsum : ∑ u, c u = 2 ^ (128 * H.κ) := by
    have h1 : ∑ u, (c u : ℝ) / ((2 ^ (128 * H.κ) : ℕ) : ℝ) = 1 := by
      simp only [← hc]
      rw [← Finset.sum_div, hpair.row_sum v hv, div_self (roundedDegree_pos hv).ne']
    rw [← Finset.sum_div, div_eq_one_iff_eq hN'] at h1
    exact_mod_cast h1
  rw [average_pick hN hnodup hmem hcsum (q := fun ω => 𝓡.partner P i s ω v) ?_ g]
  · exact Finset.sum_congr rfl fun u _ => by rw [hc u]
  · intro ω h0 h1
    obtain ⟨k, hk, hp, h2, h3⟩ := partner_spec hH h𝓡 hP s hv h0 h1
    exact ⟨k, hk, hp, by rwa [hS] at h2, by rwa [hS] at h3⟩

end Round

end Lemma8_17

end MinCostFlowRandomizedNearLinear
