module

public import Mathlib.Analysis.Normed.Group.Constructions
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_6.Extend
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_6.Norm

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

variable {X : CalcData R C} (hX : X.IsValid)

include hX

open Classical in
/-- **Lemma 6.6.** (a) There are at most `6 H² D` positions, and `A` has at most three nonzero entries
in a column, at most `L` in the row of an input and at most two in every other row. (b) The Euclidean
operator norm of `A` is at most `1/4`. (c) `Aᵀ ŷ` is `Mᵀ y` on the outputs and zero elsewhere, and `A π̂`
is `H M π` on the inputs and zero elsewhere. (d) `‖ŷ‖₁ ≤ 8 H² ‖y‖₁` and `‖π̂‖₁ ≤ (17/16) H² ‖π‖₁`. -/
theorem lemma_6_6 :
    ((Fintype.card X.Pos : ℝ) ≤ 6 * X.H ^ 2 * X.D ∧
      (∀ c, (Finset.univ.filter fun x => X.A x c ≠ 0).card ≤ 3) ∧
      (∀ i, (Finset.univ.filter fun c => X.A (.inl i) c ≠ 0).card ≤ X.L) ∧
      ∀ x, (Finset.univ.filter fun c => X.A (.inr x) c ≠ 0).card ≤ 2) ∧
    (∀ v : X.Cols → ℝ, ∑ x, (X.A *ᵥ v) x ^ 2 ≤ (1 / 4) ^ 2 * ∑ c, v c ^ 2) ∧
    (∀ (y : R → ℝ) (π : C → ℝ), X.Aᵀ *ᵥ X.extRow y = Sum.elim (X.Mᵀ *ᵥ y) 0 ∧
      X.A *ᵥ X.extCol π = Sum.elim (X.H • (X.M *ᵥ π)) 0) ∧
    ∀ (y : R → ℝ) (π : C → ℝ), ∑ x, |X.extRow y x| ≤ 8 * X.H ^ 2 * ∑ i, |y i| ∧
      ∑ x, |X.extCol π x| ≤ 17 / 16 * X.H ^ 2 * ∑ j, |π j| :=
  ⟨⟨Lemma6_6.card_pos hX, Lemma6_6.card_col hX, Lemma6_6.card_row_input hX,
      Lemma6_6.card_row_node hX⟩,
    Lemma6_6.norm_le hX,
    fun y π => ⟨Lemma6_6.transpose_ext hX y, Lemma6_6.mul_ext hX π⟩,
    fun y π => ⟨Lemma6_6.ext_row_norm hX y, Lemma6_6.ext_col_norm hX π⟩⟩

end CalcData

end MinCostFlowRandomizedNearLinear
