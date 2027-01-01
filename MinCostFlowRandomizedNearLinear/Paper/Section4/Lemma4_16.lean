module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_16.Bounds

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

section Rounding

variable [Nonempty V] (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) {y : SplitEdge J → ℝ}
  {Pstar : SplitVertex J → ℝ} (hy : J.IsOptimalPair y Pstar) {P : SplitVertex J → ℝ}
  (hE : J.error y Pstar ((J.bigN : ℝ) ^ 8) (J.scaledCost ((J.bigN : ℝ) ^ 8) P) ≤ J.bigD / 32)
  {f : J.groups ⊕ V × Bool → ℝ} (hf : J.IsTrialAmount P f)

include hJ hy hE hf

/-- **Lemma 4.16.** If the error at the scale `N^8` is at most `D/32`, then the trial amounts have
`0 ≤ f ≤ u`, and (a) `‖B f - b‖₁ < 1`, (b) `f_i < u_i` gives `y_{i,-} ≥ N^-3 / 4`, and `f_i > 0` gives
`y_{i,+} ≥ N^-3 / 4`. -/
theorem lemma_4_16 :
    (∀ i, 0 ≤ f i ∧ f i ≤ J.augmented.capacity i) ∧
    ∑ v, |(incidence J.augmented.graph *ᵥ f) v - J.augmented.inflow v| < 1 ∧
    ∀ i, (f i < J.augmented.capacity i → ((J.bigN : ℝ) ^ 3)⁻¹ / 4 ≤ y (i, false)) ∧
      (0 < f i → ((J.bigN : ℝ) ^ 3)⁻¹ / 4 ≤ y (i, true)) := by
  have hN := Lemma4_16.two_pow_le_bigN J
  have hN0 : (0 : ℝ) < J.bigN := lt_of_lt_of_le (by norm_num) hN
  have hN3 : (0 : ℝ) < ((J.bigN : ℝ) ^ 3)⁻¹ := by positivity
  have hN7 : ((J.bigN : ℝ) ^ 7)⁻¹ ≤ ((J.bigN : ℝ) ^ 3)⁻¹ / 4 := by
    have h4 : (4 : ℝ) ≤ (J.bigN : ℝ) ^ 4 :=
      le_trans (le_trans (by norm_num) hN) (le_self_pow₀ (le_trans (by norm_num) hN) (by norm_num))
    rw [show (J.bigN : ℝ) ^ 7 = (J.bigN : ℝ) ^ 3 * (J.bigN : ℝ) ^ 4 by ring, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h4) hN3.le
  have hclose := Lemma4_16.abs_trial_sub_le J hJ hy hE hf
  obtain ⟨g, hg, hgy⟩ := (lemma_4_8 J hJ y).1 hy.solution
  -- Zero and `u_i` are multiples of `N^-3`.
  have hgrid0 : OnGrid ((J.bigN : ℝ) ^ 3)⁻¹ 0 := ⟨0, by simp⟩
  have hgridu : ∀ i, OnGrid ((J.bigN : ℝ) ^ 3)⁻¹ (J.augmented.capacity i : ℝ) := fun i =>
    ⟨J.augmented.capacity i * J.bigN ^ 3, by push_cast; field_simp⟩
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Lemma4_16.le_of_isNearestMultiple (hf i) hgrid0
      (le_min (Nat.cast_nonneg _) (div_nonneg (negPart_nonneg _) (by positivity)))
  · exact Lemma4_16.ge_of_isNearestMultiple (hf i) (hgridu i) (min_le_left _ _)
  · -- Part (a): the amounts `y_{i,+}` are a feasible flow.
    have h1 : ∀ v, (incidence J.augmented.graph *ᵥ f) v - J.augmented.inflow v =
        (incidence J.augmented.graph *ᵥ (f - g)) v := fun v => by
      rw [mulVec_sub, hg.netInflow, Pi.sub_apply]
    simp only [h1]
    have h2 : ∑ i, |(f - g) i| ≤ J.numArcs * ((J.bigN : ℝ) ^ 3)⁻¹ := by
      rw [← Lemma4_16.card_arcs J, ← nsmul_eq_mul, Fintype.card]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
      have := hclose i
      rw [(hgy i).1] at this
      rw [Pi.sub_apply]
      linarith
    have h3 : 2 * (J.numArcs : ℝ) < (J.bigN : ℝ) ^ 3 := by
      have h4 := Lemma4_16.le_bigN J
      have h5 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      have h6 : (0 : ℝ) ≤ J.numArcs := Nat.cast_nonneg _
      have h7 : (J.bigN : ℝ) ≤ (J.bigN : ℝ) ^ 3 :=
        le_self_pow₀ (le_trans (by norm_num) hN) (by norm_num)
      linarith
    calc _ ≤ 2 * ∑ i, |(f - g) i| := Lemma4_16.sum_abs_incidence_le _ _
      _ ≤ 2 * (J.numArcs * ((J.bigN : ℝ) ^ 3)⁻¹) := by linarith
      _ = 2 * J.numArcs / (J.bigN : ℝ) ^ 3 := by rw [div_eq_mul_inv, mul_assoc]
      _ < 1 := (div_lt_one (by positivity)).2 h3
  · -- Part (b), an arc with room.
    have h1 := Lemma4_16.add_le_of_onGrid hN3 (hf i).1 (hgridu i) h
    have h2 := (abs_le.1 (hclose i)).1
    rw [(hgy i).2, ← (hgy i).1]
    linarith
  · -- Part (b), an arc that is not empty.
    have h1 := Lemma4_16.add_le_of_onGrid hN3 hgrid0 (hf i).1 h
    have h2 := (abs_le.1 (hclose i)).2
    linarith

end Rounding

end MinCostFlowRandomizedNearLinear
