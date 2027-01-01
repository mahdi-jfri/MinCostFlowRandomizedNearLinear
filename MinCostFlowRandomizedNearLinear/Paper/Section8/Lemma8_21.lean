module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_18
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_19

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

section LastSplit

variable {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ} (hP : IsSequence H P i)
  {cand : Setoid V} (hc : IsAfterRounds H P i H.m cand)

include hH hP hc

omit hP hc in
open scoped Classical in
/-- The sum of `w_{vv'} (z_v + z_{v'})` over the edges that cross `𝒫_{i+1}` and have a high end is at most
`2 d_{i+1}ᵀ z_hi + |z|_H`, since `z_{v'} ≤ z_v + |z_v - z_{v'}|` for a high end `v`. -/
theorem Lemma8_21.high_edges_le (f : SplitFlow V E) (P' : Setoid V) (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    (∑ e, if ¬P' (H.graph.src e) (H.graph.tgt e) ∧
        (¬f.low {H.graph.src e} ∨ ¬f.low {H.graph.tgt e}) then
      (H.w e : ℝ) * (z (H.graph.src e) + z (H.graph.tgt e)) else 0) ≤
      2 * ∑ v with ¬f.low {v}, (H.crossing P' v : ℝ) * z v + H.variation z := by
  have h1 := CutGraph.sum_crossing hH P' fun v => if ¬f.low {v} then z v else 0
  simp only [mul_ite, mul_zero] at h1
  unfold CutGraph.variation
  rw [Finset.sum_filter, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hw : (0 : ℝ) ≤ H.w e := Nat.cast_nonneg _
  have ha := mul_nonneg hw (hz (H.graph.src e))
  have hb := mul_nonneg hw (hz (H.graph.tgt e))
  have hc := mul_nonneg hw (abs_nonneg (z (H.graph.src e) - z (H.graph.tgt e)))
  -- `z_{v'} ≤ z_v + |z_v - z_{v'}|` for both choices of `v`.
  have hd := mul_le_mul_of_nonneg_left (le_abs_self (z (H.graph.src e) - z (H.graph.tgt e))) hw
  have hd' := mul_le_mul_of_nonneg_left (neg_abs_le (z (H.graph.src e) - z (H.graph.tgt e))) hw
  by_cases c1 : P' (H.graph.src e) (H.graph.tgt e) <;>
    by_cases c3 : f.low {H.graph.src e} <;> by_cases c4 : f.low {H.graph.tgt e} <;>
    simp only [c1, c3, c4, ite_true, ite_false, not_true, not_false_iff, add_zero, zero_add,
      mul_zero, and_true, and_false, or_false, or_true, or_self] <;> linarith

omit hP hc in
open scoped Classical in
/-- `(d^new_i)ᵀ z ≤ 2 d_{i+1}ᵀ z_hi + |z|_H`. Every edge that is counted in `d^new_i` has a high end,
because an edge with two low ends that crosses `𝒫_{i+1}` also crosses `𝒫_i`. -/
theorem Lemma8_21.newDegree_le {f : SplitFlow V E} {P' : Setoid V} (hP' : IsNextPartition P i cand f P')
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∑ v, (newDegree H (P i) P' v : ℝ) * z v ≤
      2 * ∑ v with ¬f.low {v}, (H.crossing P' v : ℝ) * z v + H.variation z := by
  refine le_trans ?_ (high_edges_le hH f P' z hz)
  unfold newDegree
  rw [H.sum_ends (fun e => ¬P' (H.graph.src e) (H.graph.tgt e) ∧
    P i (H.graph.src e) (H.graph.tgt e)) (fun e _ => hH.ne e) z]
  refine Finset.sum_le_sum fun e _ => ?_
  have hw : (0 : ℝ) ≤ (H.w e : ℝ) * (z (H.graph.src e) + z (H.graph.tgt e)) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hz _) (hz _))
  by_cases h : ¬P' (H.graph.src e) (H.graph.tgt e) ∧ P i (H.graph.src e) (H.graph.tgt e)
  · have hhigh : ¬f.low {H.graph.src e} ∨ ¬f.low {H.graph.tgt e} := by
      by_contra hlow
      rw [not_or, not_not, not_not] at hlow
      exact h.1 ((hP' _ _).2 (.inr ⟨hlow.1, hlow.2, h.2⟩))
    have hc : ¬P' (H.graph.src e) (H.graph.tgt e) ∧
        (¬f.low {H.graph.src e} ∨ ¬f.low {H.graph.tgt e}) := ⟨h.1, hhigh⟩
    rw [ite_eq_left h, ite_eq_left hc]
  · rw [ite_eq_right h]
    split_ifs
    · exact hw
    · exact le_rfl

omit hP hc in
open scoped Classical in
/-- `d_{i+1}ᵀ z ≤ d_iᵀ (z - z_hi) + 2 d_{i+1}ᵀ z_hi + |z|_H`. An edge that is counted in `d_{i+1}` either
has a high end, or it has two low ends and crosses `𝒫_i`. -/
theorem Lemma8_21.nextDegree_le {f : SplitFlow V E} {P' : Setoid V} (hP' : IsNextPartition P i cand f P')
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∑ v, (H.crossing P' v : ℝ) * z v ≤ ∑ v with f.low {v}, (H.crossing (P i) v : ℝ) * z v +
      (2 * ∑ v with ¬f.low {v}, (H.crossing P' v : ℝ) * z v + H.variation z) := by
  refine le_trans ?_ (add_le_add_right (high_edges_le hH f P' z hz) _)
  have h1 := CutGraph.sum_crossing hH (P i) fun v => if f.low {v} then z v else 0
  simp only [mul_ite, mul_zero] at h1
  rw [CutGraph.sum_crossing hH P' z, Finset.sum_filter, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hw : (0 : ℝ) ≤ H.w e := Nat.cast_nonneg _
  have hlow : ∀ v, 0 ≤ if f.low {v} then z v else 0 := fun v => by
    split_ifs
    · exact hz v
    · exact le_rfl
  have h0 : 0 ≤ if ¬P i (H.graph.src e) (H.graph.tgt e) then (H.w e : ℝ) *
      ((if f.low {H.graph.src e} then z (H.graph.src e) else 0) +
        if f.low {H.graph.tgt e} then z (H.graph.tgt e) else 0) else 0 := by
    split_ifs
    all_goals first
      | exact le_rfl
      | exact mul_nonneg hw (by linarith [hz (H.graph.src e), hz (H.graph.tgt e)])
  by_cases h : P' (H.graph.src e) (H.graph.tgt e)
  · have hc : ¬(¬P' (H.graph.src e) (H.graph.tgt e) ∧
        (¬f.low {H.graph.src e} ∨ ¬f.low {H.graph.tgt e})) := fun h' => h'.1 h
    rw [ite_eq_right (not_not.2 h), ite_eq_right hc, add_zero]
    exact h0
  · rw [ite_eq_left h]
    by_cases hhigh : ¬f.low {H.graph.src e} ∨ ¬f.low {H.graph.tgt e}
    · have hc : ¬P' (H.graph.src e) (H.graph.tgt e) ∧
          (¬f.low {H.graph.src e} ∨ ¬f.low {H.graph.tgt e}) := ⟨h, hhigh⟩
      rw [ite_eq_left hc]
      exact le_add_of_nonneg_left h0
    · have hc : ¬(¬P' (H.graph.src e) (H.graph.tgt e) ∧
          (¬f.low {H.graph.src e} ∨ ¬f.low {H.graph.tgt e})) := fun h' => hhigh h'.2
      have hl := not_or.1 hhigh
      rw [not_not, not_not] at hl
      have hcross : ¬P i (H.graph.src e) (H.graph.tgt e) := fun h' =>
        h ((hP' _ _).2 (.inr ⟨hl.1, hl.2, h'⟩))
      rw [ite_eq_right hc, ite_eq_left hcross, ite_eq_left hl.1, ite_eq_left hl.2, add_zero]

omit hP hc in
open scoped Classical in
/-- `(d^new_i + d_{i+1} - d_i)ᵀ z ≤ 4 d_{i+1}ᵀ z_hi + 2 |z|_H - d_iᵀ z_hi`: add the bounds for `d^new_i` and
`d_{i+1}`, and subtract `d_iᵀ z`. -/
theorem Lemma8_21.growth_edges {f : SplitFlow V E} {P' : Setoid V} (hP' : IsNextPartition P i cand f P')
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∑ v, ((newDegree H (P i) P' v : ℝ) + H.crossing P' v - H.crossing (P i) v) * z v ≤
      4 * ∑ v with ¬f.low {v}, (H.crossing P' v : ℝ) * z v + 2 * H.variation z -
        ∑ v with ¬f.low {v}, (H.crossing (P i) v : ℝ) * z v := by
  have h1 := newDegree_le hH hP' z hz
  have h2 := nextDegree_le hH hP' z hz
  have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => f.low {v})
    fun v => (H.crossing (P i) v : ℝ) * z v
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- **Lemma 8.21.** `(d^new_i + d_{i+1} - d_i)ᵀ z ≤ 14 p_Λ(ẑ)` for prices `ẑ ≥ 0` on the nodes of `ℱ_i`. -/
theorem lemma_8_21 {f : SplitFlow V E} (hf : (lastData H P i cand).IsSplit H f) {P' : Setoid V}
    (hP' : IsNextPartition P i cand f P') (z : ℕ → Finset V → ℝ) (hz : ∀ j C, 0 ≤ z j C) :
    ∑ v, ((newDegree H (P i) P' v : ℝ) + H.crossing P' v - H.crossing (P i) v) * atVertices P i z v ≤
      14 * priceSizeΛ H P i z := by
  classical
  have h1 := Lemma8_21.growth_edges hH hP' (atVertices P i z) fun v => hz _ _
  have h2 := (lemma_8_19 hH hP hc hf hP').1 ((lastData H P i cand).copyPrice z)
    (SplitData.copyPrice_nonneg hz)
  have h3 := lemma_8_18 hH hP hc z
  have h4 : ∀ v, (lastData H P i cand).copyPrice z {v} = atVertices P i z v :=
    SplitData.copyPrice_singleton (S := lastData H P i cand) hP.bot hP.i_range.1 z
  simp only [h4] at h2
  have h5 : H.variation (atVertices P i z) ≤ priceSizeΛ H P i z :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (forestVariation_nonneg z))
      (Nat.cast_nonneg _))
  have h6 : 0 ≤ ∑ v with ¬f.low {v}, (H.crossing (P i) v : ℝ) * atVertices P i z v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hz _ _)
  linarith

end LastSplit

end MinCostFlowRandomizedNearLinear
