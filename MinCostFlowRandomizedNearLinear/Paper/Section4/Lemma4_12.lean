module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_12.Range

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

section Error

variable (J : FlowInstance V E) {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}
  (hy : J.IsOptimalPair y Pstar)

include hy

/-- **Lemma 4.12** (Range). At a scale `N^-10 ≤ γ ≤ N^8`, if grounded prices `P` have error at most
`D`, then `|s_e| ≤ N^18` for every edge and `|P_v| ≤ N^31` for every vertex. -/
theorem lemma_4_12 [Nonempty V] (hJ : ∑ v, J.inflow v = 0) {γ : ℝ}
    (hγ : ((J.bigN : ℝ) ^ 10)⁻¹ ≤ γ) (hγ' : γ ≤ (J.bigN : ℝ) ^ 8) {P : SplitVertex J → ℝ}
    (hP : J.IsGrounded P) (hE : J.error y Pstar γ (J.scaledCost γ P) ≤ J.bigD) :
    (∀ e, |J.scaledCost γ P e| ≤ (J.bigN : ℝ) ^ 18) ∧ ∀ v, |P v| ≤ (J.bigN : ℝ) ^ 31 := by
  have hN : (2 : ℝ) ^ 128 ≤ J.bigN := Lemma4_9.two_pow_le_bigN J
  have hN3 : (3 : ℝ) ≤ J.bigN := le_trans (by norm_num) hN
  have hN1 : (1 : ℝ) ≤ J.bigN := by linarith
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hs : ∀ e, |J.scaledCost γ P e| ≤ (J.bigN : ℝ) ^ 18 := fun e => by
    have h1 := Lemma4_12.negPart_le hJ hy hγ0 hγ' hE e
    have h2 := Lemma4_12.posPart_le hJ hy hγ0 hγ hγ' hE e
    have h3 : (J.bigN : ℝ) ^ 10 ≤ (J.bigN : ℝ) ^ 18 := pow_le_pow_right₀ hN1 (by norm_num)
    have h4 := posPart_sub_negPart (J.scaledCost γ P e)
    have h5 := posPart_nonneg (J.scaledCost γ P e)
    have h6 := negPart_nonneg (J.scaledCost γ P e)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨hs, fun v => ?_⟩
  have hdiff : ∀ e, |(J.splitIncidenceᵀ *ᵥ P) e| ≤ (J.bigN : ℝ) ^ 29 := fun e => by
    have h1 : (J.splitIncidenceᵀ *ᵥ P) e = J.offset e - J.scaledCost γ P e * γ⁻¹ := by
      rw [Lemma4_12.scaledCost_apply]
      field_simp
      ring
    have h2 : γ⁻¹ ≤ (J.bigN : ℝ) ^ 10 := inv_le_of_inv_le₀ (by positivity) hγ
    have h3 : (J.bigN : ℝ) ^ 6 ≤ (J.bigN : ℝ) ^ 28 := pow_le_pow_right₀ hN1 (by norm_num)
    calc |(J.splitIncidenceᵀ *ᵥ P) e| ≤ |J.offset e| + |J.scaledCost γ P e * γ⁻¹| := by
          rw [h1]
          exact abs_sub _ _
      _ = |J.offset e| + |J.scaledCost γ P e| * γ⁻¹ := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hγ0)]
      _ ≤ (J.bigN : ℝ) ^ 6 + (J.bigN : ℝ) ^ 18 * (J.bigN : ℝ) ^ 10 :=
          add_le_add (Lemma4_9.abs_offset_le J e)
            (mul_le_mul (hs e) h2 (by positivity) (by positivity))
      _ = (J.bigN : ℝ) ^ 6 + (J.bigN : ℝ) ^ 28 := by ring
      _ ≤ 3 * (J.bigN : ℝ) ^ 28 := by linarith [pow_nonneg (zero_le_one.trans hN1) 28]
      _ ≤ J.bigN * (J.bigN : ℝ) ^ 28 := mul_le_mul_of_nonneg_right hN3 (by positivity)
      _ = (J.bigN : ℝ) ^ 29 := by ring
  calc |P v| ≤ J.bigN * (J.bigN : ℝ) ^ 29 := Lemma4_12.abs_price_le hP (by positivity) hdiff v
    _ = (J.bigN : ℝ) ^ 30 := by ring
    _ ≤ (J.bigN : ℝ) ^ 31 := pow_le_pow_right₀ hN1 (by norm_num)

end Error

end MinCostFlowRandomizedNearLinear
