module

public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_6

/-!
# Lemma 6.8: helpers on `𝒮` and `F` on the rows and on the columns
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace Lemma6_8

variable (X : CalcData R C)

/-- `𝒮 x` on the rows of `A`. -/
theorem skew_row (x : X.Pos → ℝ) (a : X.Rows) :
    (X.skew *ᵥ x) (.inl a) = (X.A *ᵥ fun c => x (.inr c)) a := by
  have h := congrFun (fromBlocks_mulVec (0 : Matrix X.Rows X.Rows ℝ) X.A (-X.Aᵀ) 0 x) (.inl a)
  simpa [Function.comp_def, CalcData.skew] using h

/-- `𝒮 x` on the columns of `A`. -/
theorem skew_col (x : X.Pos → ℝ) (c : X.Cols) :
    (X.skew *ᵥ x) (.inr c) = -(X.Aᵀ *ᵥ fun a => x (.inl a)) c := by
  have h := congrFun (fromBlocks_mulVec (0 : Matrix X.Rows X.Rows ℝ) X.A (-X.Aᵀ) 0 x) (.inr c)
  simpa [Function.comp_def, CalcData.skew, neg_mulVec] using h

/-- On the columns `W = 0`, so `F` is `-Aᵀ U + r̂` there. -/
theorem F_col (ν : X.Pos → ℝ) : (fun c => X.F ν (.inr c)) =
    -(X.Aᵀ *ᵥ fun a => X.U ν (.inl a)) + fun c => X.rhat (.inr c) := by
  funext c
  simp only [CalcData.F, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, skew_col, CalcData.W, sub_zero]

/-- On the rows `r̂ = 0`, so `F` is `A U - W` there. -/
theorem F_row (ν : X.Pos → ℝ) : (fun a => X.F ν (.inl a)) =
    (X.A *ᵥ fun c => X.U ν (.inr c)) - fun a => X.W ν (.inl a) := by
  funext a
  simp only [CalcData.F, Pi.sub_apply, Pi.add_apply, skew_row, CalcData.rhat, Sum.elim_inl,
    Pi.zero_apply, add_zero]

end Lemma6_8

end MinCostFlowRandomizedNearLinear
