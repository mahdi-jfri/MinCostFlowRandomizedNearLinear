module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_15.Terminals

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

open scoped Classical in
/-- The weight that picks out the records between the terminals of `v` and `v'`, in both directions, if
`v` and `v'` lie in the same child. -/
noncomputable def pairWeight (Q : Setoid V) (v v' : V) (a b : Finset V ⊕ V) : ℝ :=
  (if (a = .inr v ∧ b = .inr v') ∧ Q v v' then 1 else 0) +
    if (a = .inr v' ∧ b = .inr v) ∧ Q v v' then 1 else 0

/-- The matrix `J' + J'ᵀ`. -/
noncomputable def pairSum (Q : Setoid V) (L : Multiset (FlowRecord (Finset V ⊕ V))) (v v' : V) : ℝ :=
  FlowRecord.total (pairWeight Q v v') L

/-- `d ≤ up(d) ≤ 2 d` for a positive integer `d`, and `up(d)` is an integer. -/
theorem up_nat {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ≤ up n ∧ up n ≤ 2 * n ∧ ∃ k : ℕ, up n = k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hup : up n = (2 : ℝ) ^ Int.clog 2 (n : ℝ) := ite_eq_right (not_le.2 hn')
  rw [hup]
  refine ⟨by simpa using Int.self_le_zpow_clog (b := 2) (by norm_num) (n : ℝ), ?_, ?_⟩
  · have h := (Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) hn').le
    push_cast at h
    rw [zpow_sub_one₀ (by norm_num)] at h
    linarith
  · rw [Int.clog_natCast, zpow_natCast]
    exact ⟨2 ^ Nat.clog 2 n, by push_cast; rfl⟩

section Matrix

open FlowRecord
open scoped Classical

variable {H : CutGraph V E} {S : SplitData V} {f : SplitFlow V E}
  {L : Multiset (FlowRecord (Finset V ⊕ V))} {Q : Setoid V}

omit [Fintype V] in
theorem pairWeight_nonneg (Q : Setoid V) (v v' : V) (a b : Finset V ⊕ V) :
    0 ≤ pairWeight Q v v' a b := by
  unfold pairWeight; split_ifs <;> norm_num

theorem pairSum_nonneg (hL : IsTerminalRecords H S f L) (v v' : V) : 0 ≤ pairSum Q L v v' := by
  have h := total_mono hL.isRecords (w := fun _ _ => 0) (w' := pairWeight Q v v')
    fun r _ => pairWeight_nonneg Q v v' _ _
  rwa [total_zero_weight] at h

omit [Fintype V] in
theorem pairSum_symm (v v' : V) : pairSum Q L v v' = pairSum Q L v' v := by
  have h : Q v v' ↔ Q v' v := ⟨fun h => Q.symm h, fun h => Q.symm h⟩
  refine total_congr fun r _ => ?_
  unfold pairWeight
  rw [add_comm]
  simp only [h]

omit [Fintype V] in
theorem pairSum_child {v v' : V} (h : ¬Q v v') : pairSum Q L v v' = 0 := by
  have : pairWeight Q v v' = fun _ _ => 0 := by
    funext a b; simp [pairWeight, h]
  rw [pairSum, this, total_zero_weight]

theorem pairSum_grid (hL : IsTerminalRecords H S f L) (v v' : V) :
    OnGrid (flowGrid H) (pairSum Q L v v') := by
  have hr := hL.isRecords
  clear hL
  unfold pairSum
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons r L ih =>
    obtain ⟨k, hk⟩ := ih fun r' h' => hr r' (Multiset.mem_cons_of_mem h')
    obtain ⟨_, _, ⟨l, hl⟩, _⟩ := hr r (Multiset.mem_cons_self r L)
    have hw : ∃ c : ℤ, pairWeight Q v v' r.tail r.head = c := by
      unfold pairWeight
      split_ifs
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    obtain ⟨c, hc⟩ := hw
    exact ⟨l * c + k, by rw [total_cons, hk, hc, hl]; push_cast; ring⟩

omit [Fintype V] in
/-- The sum of `pairWeight` over some partners `v'` of `v`, for a record from `u` to `u'`. -/
theorem sum_pairWeight (s : Finset V) (v u u' : V) :
    ∑ v' ∈ s, pairWeight Q v v' (.inr u) (.inr u') =
      (if u = v ∧ u' ∈ s ∧ Q v u' then 1 else 0) + if u' = v ∧ u ∈ s ∧ Q v u then 1 else 0 := by
  have key : ∀ (p : Prop) (x : V), ∑ v' ∈ s, (if (p ∧ x = v') ∧ Q v v' then (1 : ℝ) else 0) =
      if p ∧ x ∈ s ∧ Q v x then 1 else 0 := by
    intro p x
    have : ∀ v', (if (p ∧ x = v') ∧ Q v v' then (1 : ℝ) else 0) =
        if x = v' then (if p ∧ Q v x then 1 else 0) else 0 := by
      intro v'
      by_cases h : x = v'
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl fun v' _ => this v', Finset.sum_ite_eq]
    by_cases h1 : x ∈ s <;> simp [h1]
  unfold pairWeight
  simp only [Sum.inr.injEq]
  rw [Finset.sum_add_distrib, key (u = v) u']
  have h2 := key (u' = v) u
  simp only [and_comm (a := u' = v)] at h2 ⊢
  rw [h2]

/-- The row of `v` in `J' + J'ᵀ` sums to at most the amount on the spoke of `v`. -/
theorem sum_pairSum_le (hL : IsTerminalRecords H S f L) (v : V) :
    ∑ v', pairSum Q L v v' ≤ |spoke f v| := by
  unfold pairSum
  rw [← hL.amount v, ← total_sum_weight]
  refine total_mono hL.isRecords fun r hr => ?_
  obtain ⟨u, u', e1, e2⟩ := hL.terminal r hr
  rw [e1, e2, sum_pairWeight]
  simp only [Sum.inr.injEq]
  refine add_le_add ?_ ?_
  · by_cases h : u = v
    · simp only [h, ite_true]; split_ifs <;> norm_num
    · simp [h]
  · by_cases h : u' = v
    · simp only [h, ite_true]; split_ifs <;> norm_num
    · simp [h]

/-- The paragraph "Unmarked vertices": all partners of an unmarked vertex `v` are marked and in the same
child. So the entries of its row at marked vertices sum to the whole amount on its spoke. -/
theorem sum_pairSum_marked {P : ℕ → Setoid V} {i : ℕ} {cand : Setoid V} {isLeft : V → Bool}
    (hf : (roundData H P i cand isLeft).IsSplit H f)
    (hL : IsTerminalRecords H (roundData H P i cand isLeft) f L) {v : V}
    (hv : 0 < H.crossing (P i) v) (hm : ¬IsMarked H (P i) isLeft f v) :
    3 / 4 * (H.crossing (P i) v : ℝ) ≤ ∑ v' with IsMarked H (P i) isLeft f v',
      pairSum ((roundData H P i cand isLeft).children f) L v v' := by
  have hfacts := spokeFacts hf
  have hd : ∀ u, (0 : ℝ) ≤ H.crossing (P i) u := fun u => Nat.cast_nonneg _
  have hunm : ¬(f.low {v} ↔ isLeft v = true) := fun h => hm ⟨hv, h⟩
  have hspoke : 3 / 4 * (H.crossing (P i) v : ℝ) ≤ |spoke f v| := by
    by_cases hl : f.low {v}
    · have h1 : isLeft v = false := by
        cases h : isLeft v
        · rfl
        · exact absurd (iff_of_true hl h) hunm
      exact ((hfacts v).low_right h1 hl).trans (neg_le_abs _)
    · have h1 : isLeft v = true := by
        cases h : isLeft v
        · exact absurd (iff_of_false hl (by simp [h])) hunm
        · rfl
      exact ((hfacts v).high_left h1 hl).trans (le_abs_self _)
  refine hspoke.trans ?_
  unfold pairSum
  rw [← hL.amount v, ← total_sum_weight]
  refine total_mono hL.isRecords fun r hr => ?_
  obtain ⟨u, u', e1, e2⟩ := hL.terminal r hr
  obtain ⟨_, _, _, hs, hc, _, hcand, hlow⟩ := hL.isRecords r hr
  rw [e1] at hs hcand hlow
  rw [e2] at hc hcand hlow
  have hs : 0 < spoke f u := hs
  have hc : spoke f u' < 0 := hc
  have hcand : cand u u' := hcand u (Finset.mem_singleton_self u) u' (Finset.mem_singleton_self u')
  have hlow : f.low {u'} → f.low {u} := hlow
  rw [e1, e2, sum_pairWeight]
  simp only [Sum.inr.injEq, Finset.mem_filter, Finset.mem_univ, true_and]
  refine add_le_add ?_ ?_
  · -- `v` is a source, so it is high and on the left side. Its partner is high, a sink, and so on the
    -- right side.
    by_cases h : u = v
    · subst h
      have hh : ¬f.low {u} := by
        intro hl
        have h1 : isLeft u = false := by
          cases h : isLeft u
          · rfl
          · exact absurd (iff_of_true hl h) hunm
        have := (hfacts u).low_right h1 hl
        linarith [hd u]
      have hh' : ¬f.low {u'} := fun h => hh (hlow h)
      have h1 : isLeft u' ≠ true := by
        intro h1
        have := (hfacts u').high_left h1 hh'
        linarith [hd u']
      have hmark : IsMarked H (P i) isLeft f u' :=
        ⟨(hfacts u').pos hc.ne, iff_of_false hh' h1⟩
      have hch : (roundData H P i cand isLeft).children f u u' := ⟨hcand, iff_of_false hh hh'⟩
      simp [hmark, hch]
    · simp only [h, ite_false, false_and, le_refl]
  · -- `v` is a sink, so it is low and on the right side. Its partner is low, a source, and so on the left
    -- side.
    by_cases h : u' = v
    · subst h
      have hl : f.low {u'} := by
        by_contra hh
        have h1 : isLeft u' = true := by
          cases h : isLeft u'
          · exact absurd (iff_of_false hh (by simp [h])) hunm
          · rfl
        have := (hfacts u').high_left h1 hh
        linarith [hd u']
      have hl' : f.low {u} := hlow hl
      have h1 : isLeft u = true := by
        cases h : isLeft u
        · have := (hfacts u).low_right h hl'
          linarith [hd u]
        · rfl
      have hmark : IsMarked H (P i) isLeft f u := ⟨(hfacts u).pos hs.ne', iff_of_true hl' h1⟩
      have hch : (roundData H P i cand isLeft).children f u' u :=
        ⟨cand.symm hcand, iff_of_true hl hl'⟩
      simp [hmark, hch]
    · simp only [h, ite_false, false_and, le_refl]

/-- The cost of `J' + J'ᵀ` is at most twice the cost of the records. -/
theorem sum_pairSum_cost (hL : IsTerminalRecords H S f L) (ζ : Finset V → ℝ) :
    ∑ v, ∑ v', pairSum Q L v v' * |ζ {v} - ζ {v'}| ≤
      2 * (5 / 4 * S.networkVariation H (fun _ => True) ζ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hL.cost ζ) (by norm_num))
  unfold pairSum
  simp_rw [← total_mul_weight, ← total_sum_weight]
  rw [mul_comm, ← total_mul_weight]
  refine total_mono hL.isRecords fun r hr => ?_
  obtain ⟨u, u', e1, e2⟩ := hL.terminal r hr
  rw [e1, e2]
  have key : ∀ x y : V, ∑ v, ∑ v', (if (x = v ∧ y = v') ∧ Q v v' then (1 : ℝ) else 0) *
      |ζ {v} - ζ {v'}| ≤ |ζ {x} - ζ {y}| := by
    intro x y
    rw [Finset.sum_eq_single x (fun v _ hv => Finset.sum_eq_zero fun v' _ => by simp [Ne.symm hv])
      (fun h => absurd (Finset.mem_univ x) h),
      Finset.sum_eq_single y (fun v' _ hv => by simp [Ne.symm hv])
      (fun h => absurd (Finset.mem_univ y) h)]
    split_ifs
    · simp
    · simp
  have h1 := key u u'
  have h2 : ∑ v, ∑ v', (if (u = v' ∧ u' = v) ∧ Q v v' then (1 : ℝ) else 0) * |ζ {v} - ζ {v'}| ≤
      |ζ {u} - ζ {u'}| := by
    have := key u' u
    rw [abs_sub_comm (ζ {u})]
    simpa only [and_comm (a := u' = _)] using this
  unfold pairWeight
  simp only [Sum.inr.injEq, add_mul, Finset.sum_add_distrib, Sum.elim_inr]
  linarith

end Matrix

/-- **Lemma 8.15** (Pairing), without its running time and the number of nonzero entries. -/
theorem lemma_8_15 {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) (cand : Setoid V) (isLeft : V → Bool) {f : SplitFlow V E}
    (hf : (roundData H P i cand isLeft).IsSplit H f) :
    ∃ J, IsPairing H P i cand isLeft f J := by
  classical
  obtain ⟨L, _, hL⟩ := exists_terminal_records hH (S := roundData H P i cand isLeft) hP.bot
    hP.i_range.1 hf
  have hfacts := spokeFacts hf
  set Q := (roundData H P i cand isLeft).children f with hQ
  -- `T = J' + J'ᵀ`, and the diagonal makes the row of every `v` sum to `d̄_v`.
  let T := pairSum Q L
  let D : V → ℝ := fun v =>
    if 0 < H.crossing (P i) v then roundedDegree H (P i) v - (∑ v', T v v') / 2 else 0
  have hT0 : ∀ v v', 0 ≤ T v v' := pairSum_nonneg hL
  have hrow : ∀ v, ∑ v', T v v' ≤ 5 / 4 * H.crossing (P i) v := fun v =>
    (sum_pairSum_le hL v).trans (hfacts v).abs_le
  have hup : ∀ v, 0 < H.crossing (P i) v → (H.crossing (P i) v : ℝ) ≤ roundedDegree H (P i) v :=
    fun v hv => (up_nat hv).1
  have hD : ∀ v, 0 < H.crossing (P i) v → 3 / 8 * roundedDegree H (P i) v ≤ D v := by
    intro v hv
    simp only [D, ite_eq_left hv]
    linarith [hrow v, hup v hv]
  have hD0 : ∀ v, 0 ≤ D v := by
    intro v
    by_cases hv : 0 < H.crossing (P i) v
    · have h1 := hup v hv
      have h2 : (0 : ℝ) ≤ H.crossing (P i) v := Nat.cast_nonneg _
      linarith [hD v hv]
    · simp only [D, ite_eq_right hv, le_refl]
  have hTpos : ∀ v v', T v v' ≠ 0 → 0 < H.crossing (P i) v := by
    intro v v' h
    by_contra h0
    have h1 : H.crossing (P i) v = 0 := by omega
    have h2 := (Finset.single_le_sum (fun x _ => hT0 v x) (Finset.mem_univ v')).trans (hrow v)
    rw [h1, Nat.cast_zero, mul_zero] at h2
    exact h (h2.antisymm (hT0 v v'))
  let J : V → V → ℝ := fun v v' => T v v' / 2 + if v = v' then D v else 0
  have hJT : ∀ v v', T v v' / 2 ≤ J v v' := fun v v' => by
    have := hD0 v
    simp only [J]
    split_ifs <;> linarith
  have hJ0 : ∀ v v', 0 ≤ J v v' := fun v v' => (by linarith [hT0 v v'] : 0 ≤ T v v' / 2).trans (hJT v v')
  refine ⟨J, ?_, hJ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Symmetry.
    intro v v'
    by_cases h : v = v'
    · rw [h]
    · simp only [J, h, Ne.symm h, ite_false]
      rw [show T v v' = T v' v from pairSum_symm v v']
  · -- `J` is a matrix on `V_+`.
    intro v v' h
    by_cases hT : T v v' = 0
    · by_cases hv : v = v'
      · subst hv
        have : 0 < H.crossing (P i) v := by
          by_contra h0
          exact h (by simp [J, D, hT, h0])
        exact ⟨this, this⟩
      · exact absurd (by simp [J, hT, hv]) h
    · exact ⟨hTpos v v' hT, hTpos v' v (by rwa [show T v' v = T v v' from pairSum_symm v' v])⟩
  · -- (a)
    intro v v' h
    by_contra hc
    have hne : v ≠ v' := fun h => hc (h ▸ Q.refl v)
    have hT : T v v' = 0 := pairSum_child hc
    simp [J, hne, hT] at h
  · -- (b)
    intro v hv
    simp only [J, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_div, D, ite_eq_left hv]
    ring
  · -- (c)
    intro v hv
    have h2 := (up_nat hv).2.1
    have h0 : 0 ≤ roundedDegree H (P i) v := (Nat.cast_nonneg _).trans (hup v hv)
    by_cases hm : IsMarked H (P i) isLeft f v
    · -- The diagonal entry is enough.
      have h1 : J v v ≤ ∑ v' with IsMarked H (P i) isLeft f v', J v v' :=
        Finset.single_le_sum (fun x _ => hJ0 v x) (Finset.mem_filter.2 ⟨Finset.mem_univ v, hm⟩)
      have h3 : D v ≤ J v v := by
        simp only [J, ite_true]
        linarith [hT0 v v]
      linarith [hD v hv]
    · have h1 := sum_pairSum_marked hf hL hv hm
      have h3 : (∑ v' with IsMarked H (P i) isLeft f v', T v v') / 2 ≤
          ∑ v' with IsMarked H (P i) isLeft f v', J v v' := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum fun v' _ => hJT v v'
      have h4 : 3 / 4 * (H.crossing (P i) v : ℝ) ≤
        ∑ v' with IsMarked H (P i) isLeft f v', T v v' := h1
      have h5 : roundedDegree H (P i) v ≤ 2 * H.crossing (P i) v := h2
      linarith
  · -- (d)
    intro z
    have h1 := sum_pairSum_cost (Q := Q) hL ((roundData H P i cand isLeft).copyPrice z)
    have h2 := lemma_8_12 hH hP cand isLeft z
    have h3 : ∀ v, (roundData H P i cand isLeft).copyPrice z {v} = atVertices P i z v :=
      SplitData.copyPrice_singleton (S := roundData H P i cand isLeft) hP.bot hP.i_range.1 z
    simp only [h3] at h1
    have h4 : ∑ v, ∑ v', J v v' * |atVertices P i z v - atVertices P i z v'| =
        (∑ v, ∑ v', T v v' * |atVertices P i z v - atVertices P i z v'|) / 2 := by
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
      by_cases h : v = v'
      · simp [h]
      · simp only [J, h, ite_false]; ring
    have h5 : 0 ≤ (H.Λ : ℝ) * priceSize H P i z :=
      mul_nonneg (Nat.cast_nonneg _) (priceSize_nonneg z)
    have h6 : ∑ v, ∑ v', T v v' * |atVertices P i z v - atVertices P i z v'| ≤
      2 * (5 / 4 * (H.Λ * priceSize H P i z)) := h1.trans (by linarith)
    rw [h4]
    linarith
  · -- The grid.
    have hR : (0 : ℝ) < H.R := by
      have := hH.Q₀_ge
      exact_mod_cast (by unfold CutGraph.R; omega : 0 < H.R)
    have hg : flowGrid H = 2 * (2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹ := by
      unfold flowGrid
      field_simp
    have hhalf : ∀ x, OnGrid (flowGrid H) x → OnGrid ((2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹) (x / 2) := by
      rintro x ⟨k, rfl⟩
      exact ⟨k, by rw [hg]; ring⟩
    have hadd : ∀ {x y : ℝ}, OnGrid (flowGrid H) x → OnGrid (flowGrid H) y →
        OnGrid (flowGrid H) (x + y) := by
      rintro x y ⟨k, rfl⟩ ⟨l, rfl⟩
      exact ⟨k + l, by push_cast; ring⟩
    have hTg : ∀ v v', OnGrid (flowGrid H) (T v v') := pairSum_grid hL
    have hDg : ∀ v, OnGrid ((2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹) (D v) := by
      intro v
      by_cases hv : 0 < H.crossing (P i) v
      · obtain ⟨k, hk⟩ := (up_nat hv).2.2
        have hsum : OnGrid (flowGrid H) (∑ v', T v v') :=
          Finset.sum_induction _ _ (fun _ _ => hadd) ⟨0, by simp⟩ fun v' _ => hTg v v'
        obtain ⟨l, hl⟩ := hhalf _ hsum
        refine ⟨k * (2 ^ (64 * H.κ) * (2 * H.R)) - l, ?_⟩
        simp only [D, ite_eq_left hv, hl]
        rw [show roundedDegree H (P i) v = (k : ℝ) from hk]
        push_cast
        field_simp
      · exact ⟨0, by simp [D, hv]⟩
    intro v v'
    obtain ⟨k, hk⟩ := hhalf _ (hTg v v')
    obtain ⟨l, hl⟩ := hDg v
    simp only [J, hk]
    split_ifs
    · exact ⟨k + l, by rw [hl]; push_cast; ring⟩
    · exact ⟨k, by ring⟩

end MinCostFlowRandomizedNearLinear
