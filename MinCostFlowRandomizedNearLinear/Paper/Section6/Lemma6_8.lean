module

public import Mathlib.Analysis.Normed.Group.Constructions
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_8.Skew

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

variable {X : CalcData R C} (hX : X.IsValid)

include hX

/-- **Lemma 6.8.** With `u = u(z)`, `w = w(z)` and `v*_j = U_j / H²`: `π̂ᵀ F^C = H² πᵀ (r - Mᵀ u)` and
`ŷᵀ F^R = H² yᵀ (M v* - w)`. -/
theorem lemma_6_8 (ν : X.Pos → ℝ) (y : R → ℝ) (π : C → ℝ) :
    let u := fun i => (X.rule i (X.arg ν i)).1
    let w := fun i => (X.rule i (X.arg ν i)).2
    let vstar := fun j => X.U ν (.inr (.inl j)) / X.H ^ 2
    X.extCol π ⬝ᵥ (fun c => X.F ν (.inr c)) = X.H ^ 2 * (π ⬝ᵥ (X.r - X.Mᵀ *ᵥ u)) ∧
      X.extRow y ⬝ᵥ (fun x => X.F ν (.inl x)) = X.H ^ 2 * (y ⬝ᵥ (X.M *ᵥ vstar - w)) := by
  intro u w vstar
  have hH : X.H ≠ 0 := (Lemma6_6.H_pos hX).ne'
  obtain ⟨-, -, hc, -⟩ := lemma_6_6 hX
  constructor
  · -- Move `Aᵀ` to the other side and use `A π̂ = H M π`.
    rw [Lemma6_8.F_col, dotProduct_add, dotProduct_neg, dotProduct_mulVec, vecMul_transpose,
      (hc y π).2]
    have h1 : (Sum.elim (X.H • (X.M *ᵥ π)) 0 : X.Rows → ℝ) ⬝ᵥ (fun a => X.U ν (.inl a)) =
        X.H ^ 2 * (π ⬝ᵥ (X.Mᵀ *ᵥ u)) := by
      rw [dotProduct_mulVec, vecMul_transpose]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, U, u]
      ring
    have h2 : X.extCol π ⬝ᵥ (fun c => X.rhat (.inr c)) = X.H ^ 2 * (π ⬝ᵥ X.r) := by
      simp only [dotProduct, Fintype.sum_sum_type, rhat, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [extCol]
      ring
    rw [h1, h2, dotProduct_sub]
    ring
  · -- Move `A` to the other side and use `Aᵀ ŷ = Mᵀ y`.
    rw [Lemma6_8.F_row, dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, (hc y π).1]
    have h1 : (Sum.elim (X.Mᵀ *ᵥ y) 0 : X.Cols → ℝ) ⬝ᵥ (fun c => X.U ν (.inr c)) =
        X.H ^ 2 * (y ⬝ᵥ (X.M *ᵥ vstar)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [vstar]
      field_simp
    have h2 : X.extRow y ⬝ᵥ (fun a => X.W ν (.inl a)) = X.H ^ 2 * (y ⬝ᵥ w) := by
      simp only [dotProduct, Fintype.sum_sum_type, W, mul_zero, Finset.sum_const_zero, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [extRow, w]
      ring
    rw [h1, h2, dotProduct_sub]
    ring

end CalcData

end MinCostFlowRandomizedNearLinear
