module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_9
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_13

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

section LastSplit

variable {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ} (hP : IsSequence H P i)
  {cand : Setoid V} (hc : IsAfterRounds H P i H.m cand)

include hH hP hc

omit [Fintype V] hH hP hc in
/-- An edge at a high vertex that crosses `𝒫_{i+1}` is counted in `t`, or it is separated by the last
split. -/
theorem crossing_next_le {f : SplitFlow V E} {P' : Setoid V} (hP' : IsNextPartition P i cand f P')
    {v : V} (hv : ¬f.low {v}) : H.crossing P' v ≤ H.crossing cand v + splitDegree H cand f v := by
  refine H.weightOf_le_add fun e he => ?_
  by_cases h : cand (H.graph.src e) (H.graph.tgt e)
  · refine .inr ⟨he.1, h, fun h' => he.2 ((hP' _ _).2 (.inl ?_))⟩
    rcases he.1 with rfl | rfl
    · exact ⟨hv, fun h2 => hv (h'.2 h2), h⟩
    · exact ⟨fun h2 => hv (h'.1 h2), hv, h⟩
  · exact .inl ⟨he.1, h⟩

omit hc in
open scoped Classical in
/-- Part (a) of Lemma 8.19. -/
theorem laststep_high {f : SplitFlow V E} (hf : (lastData H P i cand).IsSplit H f) {P' : Setoid V}
    (hP' : IsNextPartition P i cand f P') (ζ : Finset V → ℝ) (hζ : ∀ C, 0 ≤ ζ C) :
    ∑ v with ¬f.low {v}, (H.crossing P' v : ℝ) * ζ {v} ≤
      1 / 8 * ∑ v with ¬f.low {v}, (H.crossing (P i) v : ℝ) * ζ {v} +
        3 / 16 * (lastData H P i cand).networkVariation H (fun _ => True) ζ := by
  have h1 := (lemma_8_9 hH (lastData_isValid hH hP cand) hf ζ hζ).1
  change 3 / 4 * (∑ v with ¬f.low {v}, ((16 * H.crossing cand v : ℕ) : ℝ) * ζ {v} +
    ∑ v with ¬f.low {v}, ((16 : ℕ) : ℝ) * (splitDegree H cand f v : ℝ) * ζ {v}) ≤
    5 / 4 * (∑ v with ¬f.low {v}, (H.crossing (P i) v : ℝ) * ζ {v} + _) at h1
  have h2 : 16 * ∑ v with ¬f.low {v}, (H.crossing P' v : ℝ) * ζ {v} ≤
      ∑ v with ¬f.low {v}, ((16 * H.crossing cand v : ℕ) : ℝ) * ζ {v} +
        ∑ v with ¬f.low {v}, ((16 : ℕ) : ℝ) * (splitDegree H cand f v : ℝ) * ζ {v} := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have h3 : (H.crossing P' v : ℝ) ≤ H.crossing cand v + splitDegree H cand f v := by
      exact_mod_cast crossing_next_le hP' (Finset.mem_filter.1 hv).2
    have h4 := mul_le_mul_of_nonneg_right h3 (hζ {v})
    push_cast
    linarith
  have h5 := SplitData.networkVariation_add_le (H := H) (S := lastData H P i cand) f.low ζ
  have h6 := SplitData.networkVariation_nonneg (H := H) (S := lastData H P i cand) f.low ζ
  have h7 := SplitData.networkVariation_nonneg (H := H) (S := lastData H P i cand) (fun _ => True) ζ
  have h8 : 0 ≤ ∑ v with ¬f.low {v}, (H.crossing (P i) v : ℝ) * ζ {v} :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hζ _)
  have h9 := (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans h1
  linarith

omit hP hc in
open scoped Classical in
/-- `d_{i+1}(V) ≤ d_i(V_lo) + 2 d_{i+1}(V_hi)`. -/
theorem sum_crossing_next_le {f : SplitFlow V E} {P' : Setoid V}
    (hP' : IsNextPartition P i cand f P') :
    ∑ v, (H.crossing P' v : ℝ) ≤ ∑ v with f.low {v}, (H.crossing (P i) v : ℝ) +
      2 * ∑ v with ¬f.low {v}, (H.crossing P' v : ℝ) := by
  have h1 := CutGraph.sum_crossing hH P' fun _ => 1
  have h2 := CutGraph.sum_crossing hH (P i) fun v => if f.low {v} then 1 else 0
  have h3 := CutGraph.sum_crossing hH P' fun v => if ¬f.low {v} then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h1 h2 h3
  rw [Finset.sum_filter, Finset.sum_filter, h1, h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hw : (0 : ℝ) ≤ H.w e := Nat.cast_nonneg _
  have hn := hP' (H.graph.src e) (H.graph.tgt e)
  by_cases c1 : P' (H.graph.src e) (H.graph.tgt e) <;>
    by_cases c2 : P i (H.graph.src e) (H.graph.tgt e) <;>
    by_cases c3 : f.low {H.graph.src e} <;> by_cases c4 : f.low {H.graph.tgt e} <;>
    simp only [c1, c2, c3, c4, ite_true, ite_false, not_true, not_false_iff, add_zero, zero_add,
      mul_zero, mul_one, true_and, and_true, false_and, and_false, or_false, false_or,
      iff_true, false_iff] at hn ⊢ <;> linarith

open scoped Classical in
/-- **Lemma 8.19.** (a) `∑_{V_hi} d_{i+1}(v) ζ_v ≤ (1/8) ∑_{V_hi} d_i(v) ζ_v + (3/16) 𝒢(ζ)` for prices `ζ ≥ 0`
on the nodes of the network. (b) `d_{i+1}(V) ≤ d_i(V) / 2`. The number of transitions is in
`lemma_8_19_transitions`. -/
theorem lemma_8_19 {f : SplitFlow V E} (hf : (lastData H P i cand).IsSplit H f) {P' : Setoid V}
    (hP' : IsNextPartition P i cand f P') :
    (∀ ζ : Finset V → ℝ, (∀ C, 0 ≤ ζ C) →
      ∑ v with ¬f.low {v}, (H.crossing P' v : ℝ) * ζ {v} ≤
        1 / 8 * ∑ v with ¬f.low {v}, (H.crossing (P i) v : ℝ) * ζ {v} +
          3 / 16 * (lastData H P i cand).networkVariation H (fun _ => True) ζ) ∧
    2 * ∑ v, H.crossing P' v ≤ ∑ v, H.crossing (P i) v := by
  refine ⟨laststep_high hH hP hf hP', ?_⟩
  -- Part (b): all prices are one.
  have ha := laststep_high hH hP hf hP' (fun _ => 1) fun _ => zero_le_one
  have hb := (lemma_8_9 hH (lastData_isValid hH hP cand) hf (fun _ => 1) fun _ => zero_le_one).2
  change 3 / 4 * (∑ v with f.low {v}, (H.crossing (P i) v : ℝ) * 1 +
    ∑ v with f.low {v}, ((16 : ℕ) : ℝ) * (splitDegree H cand f v : ℝ) * 1) ≤
    5 / 4 * (∑ v with f.low {v}, ((16 * H.crossing cand v : ℕ) : ℝ) * 1 + _) at hb
  simp only [mul_one, SplitData.networkVariation_const, mul_zero, add_zero] at ha hb
  have h0 : 0 ≤ ∑ v with f.low {v}, ((16 : ℕ) : ℝ) * (splitDegree H cand f v : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h1 : ∑ v with f.low {v}, ((16 * H.crossing cand v : ℕ) : ℝ) ≤
      16 * ∑ v, (H.crossing cand v : ℝ) := by
    rw [Finset.mul_sum]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity
  have h2 : ∑ v with ¬f.low {v}, (H.crossing (P i) v : ℝ) ≤ ∑ v, (H.crossing (P i) v : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hd : (0 : ℝ) ≤ ∑ v, (H.crossing (P i) v : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  -- `t(V) ≤ d_i(V) / 128`.
  have h3 : ∑ v, (H.crossing cand v : ℝ) ≤ (∑ v, (H.crossing (P i) v : ℝ)) / 128 := by
    refine (lemma_8_13 hH hP hc).1.trans ?_
    have hm : (0 : ℝ) < H.m := by exact_mod_cast hH.m_pos
    have : 2 * (H.m : ℝ) * (∑ v, (H.crossing (P i) v : ℝ)) / H.Λ =
        (∑ v, (H.crossing (P i) v : ℝ)) / 256 := by
      unfold CutGraph.Λ
      push_cast
      field_simp
      ring
    rw [this]
    linarith
  have h4 := sum_crossing_next_le hH hP'
  have h6 : 3 / 4 * ∑ v with f.low {v}, (H.crossing (P i) v : ℝ) ≤
      5 / 4 * (16 * ∑ v, (H.crossing cand v : ℝ)) := by
    refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0) (by norm_num)
  have h7 : ∑ v, (H.crossing P' v : ℝ) ≤ ∑ v with f.low {v}, (H.crossing (P i) v : ℝ) +
      2 * (1 / 8 * ∑ v, (H.crossing (P i) v : ℝ)) := by
    refine h4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact ha.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have h5 : 2 * ∑ v, (H.crossing P' v : ℝ) ≤ ∑ v, (H.crossing (P i) v : ℝ) := by linarith
  exact_mod_cast h5

end LastSplit

end MinCostFlowRandomizedNearLinear
