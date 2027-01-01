module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_16
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_17.Bounds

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

/-- **Lemma 4.17.** With `q = P / N^5`, every arc `i = vw` with `f_i < u_i` has
`c_i - q_w + q_v > -1/(n+2)`, and every arc with `f_i > 0` has `c_i - q_w + q_v < 1/(n+2)`. -/
theorem lemma_4_17 (i : J.groups ⊕ V × Bool) :
    let q := fun v => P (.inl v) / (J.bigN : ℝ) ^ 5
    let κ := (J.augmented.cost i : ℝ) - q (J.augmented.graph.tgt i) + q (J.augmented.graph.src i)
    (f i < J.augmented.capacity i → -(1 / ((Fintype.card V : ℝ) + 2)) < κ) ∧
      (0 < f i → κ < 1 / ((Fintype.card V : ℝ) + 2)) := by
  intro q κ
  have hN := Lemma4_16.two_pow_le_bigN J
  have hN1 : (1 : ℝ) ≤ J.bigN := le_trans (by norm_num) hN
  have hN0 : (0 : ℝ) < J.bigN := by linarith
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) + 2 := by positivity
  set s := J.scaledCost ((J.bigN : ℝ) ^ 8) P
  have hκ : s (i, true) - s (i, false) = (J.bigN : ℝ) ^ 8 * (J.bigN : ℝ) ^ 5 * κ := by
    rw [Lemma4_17.scaledCost_sub]
    simp only [κ, q]
    field_simp
  -- `γ N + √D + 1 ≤ 2 γ N`, and `2 N / N^5 < 1 / (n + 2)`.
  have hsmall : (J.bigN : ℝ) ^ 8 * J.bigN + J.bigN + 1 <
      (J.bigN : ℝ) ^ 8 * (J.bigN : ℝ) ^ 5 * (1 / ((Fintype.card V : ℝ) + 2)) := by
    have h1 : (J.bigN : ℝ) + 1 ≤ (J.bigN : ℝ) ^ 8 * J.bigN := by
      have h2 : (2 : ℝ) ≤ (J.bigN : ℝ) ^ 8 :=
        le_trans (le_trans (by norm_num) hN) (le_self_pow₀ hN1 (by norm_num))
      have := mul_le_mul_of_nonneg_right h2 hN0.le
      linarith
    have h3 : 2 * ((Fintype.card V : ℝ) + 2) < (J.bigN : ℝ) ^ 4 := by
      have h4 := Lemma4_16.le_bigN J
      have h5 : (0 : ℝ) ≤ J.numArcs := Nat.cast_nonneg _
      have h6 : (J.bigN : ℝ) ≤ (J.bigN : ℝ) ^ 4 := le_self_pow₀ hN1 (by norm_num)
      linarith
    rw [mul_one_div, lt_div_iff₀ hn]
    calc _ ≤ 2 * ((J.bigN : ℝ) ^ 8 * J.bigN) * ((Fintype.card V : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hn.le
      _ = (J.bigN : ℝ) ^ 9 * (2 * ((Fintype.card V : ℝ) + 2)) := by ring
      _ < (J.bigN : ℝ) ^ 9 * (J.bigN : ℝ) ^ 4 := mul_lt_mul_of_pos_left h3 (by positivity)
      _ = _ := by ring
  have hγ : (0 : ℝ) < (J.bigN : ℝ) ^ 8 * (J.bigN : ℝ) ^ 5 := by positivity
  have h416 := (lemma_4_16 J hJ hy hE hf).2.2 i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : s (i, false) ≤ 1 := Lemma4_17.scaledCost_le_one J hy hE (h416.1 h)
    have h2 := Lemma4_17.neg_le_scaledCost J hJ hy hE (i, true)
    refine lt_of_mul_lt_mul_left ?_ hγ.le
    rw [← hκ, mul_neg]
    linarith
  · have h1 : s (i, true) ≤ 1 := Lemma4_17.scaledCost_le_one J hy hE (h416.2 h)
    have h2 := Lemma4_17.neg_le_scaledCost J hJ hy hE (i, false)
    refine lt_of_mul_lt_mul_left ?_ hγ.le
    rw [← hκ]
    linarith

end Rounding

end MinCostFlowRandomizedNearLinear
