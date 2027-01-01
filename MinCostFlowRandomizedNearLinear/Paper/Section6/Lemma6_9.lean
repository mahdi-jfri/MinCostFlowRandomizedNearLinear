module

public import Mathlib.Analysis.Normed.Group.Constructions
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_9.Key

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

variable {X : CalcData R C} (hX : X.IsValid)

include hX

/-- **Lemma 6.9.** Let `(u_*, π)` be a witness and `ζ = (û_*, π̂)`. Then `‖ζ‖₁ ≤ 18 H² D`, and
`(ζ - ν)ᵀ F ≥ H² J(z) + ‖F‖₂² / 2` for every `ν`. -/
theorem lemma_6_9 {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) :
    let ζ : X.Pos → ℝ := Sum.elim (X.extRow ustar) (X.extCol π)
    ∑ x, |ζ x| ≤ 18 * X.H ^ 2 * X.D ∧
      ∀ ν : X.Pos → ℝ, X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg ν i) +
        (∑ x, X.F ν x ^ 2) / 2 ≤ (ζ - ν) ⬝ᵥ X.F ν := by
  intro ζ
  constructor
  · obtain ⟨h1, h2⟩ := (lemma_6_6 hX).2.2.2 ustar π
    have h3 := mul_le_mul_of_nonneg_left hw.sum_ustar (by positivity : 0 ≤ 8 * X.H ^ 2)
    have h4 := mul_le_mul_of_nonneg_left hw.sum_π (by positivity : 0 ≤ 17 / 16 * X.H ^ 2)
    have h5 : 0 ≤ X.H ^ 2 * (X.D : ℝ) := by positivity
    rw [Fintype.sum_sum_type]
    simp only [ζ, Sum.elim_inl, Sum.elim_inr]
    linarith
  · intro ν
    have h1 : (ζ - ν) ⬝ᵥ X.F ν = (ζ - X.U ν) ⬝ᵥ X.F ν + (X.U ν - ν) ⬝ᵥ X.F ν := by
      rw [← add_dotProduct, sub_add_sub_cancel]
    rw [h1, Lemma6_9.zeta_dot hX hw.transpose_mul ν]
    exact add_le_add_right (Lemma6_9.delta_dot hX ν) _

end CalcData

end MinCostFlowRandomizedNearLinear
