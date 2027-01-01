module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_16.Bounds
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9

/-!
# Bounds for the scaled reduced costs (Lemma 4.17)

The reduced cost of an arc as a difference of two scaled reduced costs, and bounds for these.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma4_17

/-- The entry of `Bᵀ P` at an arc is the price of its head minus the price of its tail. -/
theorem transpose_incidence_mulVec {W A : Type*} [Fintype W] [DecidableEq W]
    (G : DirectedMultigraph W A) (P : W → ℝ) (i : A) :
    ((incidence G)ᵀ *ᵥ P) i = P (G.tgt i) - P (G.src i) := by
  simp [mulVec, dotProduct, incidence, sub_mul, Finset.sum_sub_distrib]

/-- The price of the private vertex cancels: `s_{i,+} - s_{i,-} = γ (N^5 c_i - P_w + P_v)`. -/
theorem scaledCost_sub (J : FlowInstance V E) (γ : ℝ) (P : SplitVertex J → ℝ)
    (i : J.groups ⊕ V × Bool) :
    J.scaledCost γ P (i, true) - J.scaledCost γ P (i, false) =
      γ * ((J.bigN : ℝ) ^ 5 * J.augmented.cost i - P (.inl (J.augmented.graph.tgt i)) +
        P (.inl (J.augmented.graph.src i))) := by
  simp only [FlowInstance.scaledCost, FlowInstance.splitIncidence, Pi.smul_apply, Pi.sub_apply,
    transpose_incidence_mulVec, FlowInstance.offset, FlowInstance.splitGraph, smul_eq_mul, ite_true,
    Bool.false_eq_true, ite_false]
  ring

end Lemma4_17

section Trial

variable (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) {y : SplitEdge J → ℝ}
  {Pstar : SplitVertex J → ℝ} (hy : J.IsOptimalPair y Pstar) {P : SplitVertex J → ℝ}
  (hE : J.error y Pstar ((J.bigN : ℝ) ^ 8) (J.scaledCost ((J.bigN : ℝ) ^ 8) P) ≤ J.bigD / 32)

include hy hE

/-- An edge with `y_e ≥ N^-3 / 4` has `s_e ≤ 1`. -/
theorem Lemma4_17.scaledCost_le_one {e : SplitEdge J} (h : ((J.bigN : ℝ) ^ 3)⁻¹ / 4 ≤ y e) :
    J.scaledCost ((J.bigN : ℝ) ^ 8) P e ≤ 1 := by
  have hN := Lemma4_16.two_pow_le_bigN J
  have hN1 : (1 : ℝ) ≤ J.bigN := le_trans (by norm_num) hN
  have hN0 : (0 : ℝ) < J.bigN := by linarith
  have h1 := Lemma4_16.mul_posPart_le J hy hE e
  have h2 := Lemma4_16.bigD_le_bigN J
  refine (le_posPart _).trans ?_
  set t := (J.scaledCost ((J.bigN : ℝ) ^ 8) P e)⁺
  have ht : 0 ≤ t := posPart_nonneg _
  have h3 : (J.bigN : ℝ) ^ 5 / 2 ≤ 2 * ((J.bigN : ℝ) ^ 8 * y e) := by
    have h4 := mul_le_mul_of_nonneg_left h (pow_pos hN0 8).le
    have h5 : (J.bigN : ℝ) ^ 8 * (((J.bigN : ℝ) ^ 3)⁻¹ / 4) = (J.bigN : ℝ) ^ 5 / 4 := by
      field_simp
    linarith
  have h6 : (J.bigN : ℝ) ≤ (J.bigN : ℝ) ^ 5 / 2 := by
    have h7 : (J.bigN : ℝ) * 2 ≤ J.bigN * (J.bigN : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left
        (le_trans (le_trans (by norm_num) hN) (le_self_pow₀ hN1 (by norm_num))) hN0.le
    have h8 : (J.bigN : ℝ) * (J.bigN : ℝ) ^ 4 = (J.bigN : ℝ) ^ 5 := by ring
    linarith
  have h9 : (J.bigN : ℝ) * t ≤ J.bigN * 1 := by
    have := mul_le_mul_of_nonneg_right (h6.trans h3) ht
    linarith
  exact le_of_mul_le_mul_left h9 hN0

include hJ in
/-- Every edge has `s_e ≥ -γ N - √D`, where we bound `√D` by `N`. -/
theorem Lemma4_17.neg_le_scaledCost [Nonempty V] (e : SplitEdge J) :
    -((J.bigN : ℝ) ^ 8 * J.bigN) - J.bigN ≤ J.scaledCost ((J.bigN : ℝ) ^ 8) P e := by
  have h1 := (abs_le.1 (Lemma4_16.abs_negPart_sub_le J hy hE e)).2
  have h2 := ((lemma_4_9 J hJ).2.2 y Pstar hy e).1.2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (J.bigN : ℝ) ^ 8)
  have h4 : -(J.scaledCost ((J.bigN : ℝ) ^ 8) P e)⁻ ≤ J.scaledCost ((J.bigN : ℝ) ^ 8) P e := by
    have := neg_le_negPart (J.scaledCost ((J.bigN : ℝ) ^ 8) P e)
    linarith
  linarith

end Trial

end MinCostFlowRandomizedNearLinear
