module

public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_8

/-!
# Lemma 6.9: helpers on the norm of `𝒮` and the two parts of `(ζ - ν)ᵀ F`
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace Lemma6_9

open Lemma6_8

variable {X : CalcData R C}

/-- `𝒮` is skew-symmetric, so `xᵀ 𝒮 x = 0`. -/
theorem dot_skew_self (x : X.Pos → ℝ) : x ⬝ᵥ (X.skew *ᵥ x) = 0 := by
  have h : (fun a => x (.inl a)) ⬝ᵥ (X.A *ᵥ fun c => x (.inr c)) =
      (fun c => x (.inr c)) ⬝ᵥ (X.Aᵀ *ᵥ fun a => x (.inl a)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have h1 : x ⬝ᵥ (X.skew *ᵥ x) = (fun a => x (.inl a)) ⬝ᵥ (X.A *ᵥ fun c => x (.inr c)) -
      (fun c => x (.inr c)) ⬝ᵥ (X.Aᵀ *ᵥ fun a => x (.inl a)) := by
    rw [dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
    simp only [skew_row, skew_col, mul_neg, Finset.sum_neg_distrib]
    rfl
  rw [h1, h, sub_self]

variable (hX : X.IsValid)
include hX

/-- The transpose of `A` has the same norm bound as `A`: with `t = ‖Aᵀ u‖²`, the Cauchy–Schwarz
inequality gives `t² = (uᵀ A Aᵀ u)² ≤ ‖u‖² t / 16`. -/
theorem transpose_norm (u : X.Rows → ℝ) :
    ∑ c, (X.Aᵀ *ᵥ u) c ^ 2 ≤ (1 / 4) ^ 2 * ∑ a, u a ^ 2 := by
  have h1 := (CalcData.lemma_6_6 hX).2.1 (X.Aᵀ *ᵥ u)
  set t := ∑ c, (X.Aᵀ *ᵥ u) c ^ 2 with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ ∑ a, u a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : t = ∑ a, u a * (X.A *ᵥ (X.Aᵀ *ᵥ u)) a := by
    have h3 : u ⬝ᵥ (X.A *ᵥ (X.Aᵀ *ᵥ u)) = (X.Aᵀ *ᵥ u) ⬝ᵥ (X.Aᵀ *ᵥ u) := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [ht]
    refine Eq.trans ?_ h3.symm
    exact Finset.sum_congr rfl fun c _ => sq _
  have h4 : t ^ 2 ≤ (∑ a, u a ^ 2) * ((1 / 4) ^ 2 * t) := by
    calc t ^ 2 = (∑ a, u a * (X.A *ᵥ (X.Aᵀ *ᵥ u)) a) ^ 2 := by rw [← h2]
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hu
  rcases ht0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · refine le_of_mul_le_mul_right ?_ h
    calc t * t = t ^ 2 := (sq t).symm
      _ ≤ _ := h4
      _ = _ := by ring

/-- The norm of `𝒮` is at most `1/4`. -/
theorem skew_norm (x : X.Pos → ℝ) :
    ∑ a, (X.skew *ᵥ x) a ^ 2 ≤ (1 / 4) ^ 2 * ∑ a, x a ^ 2 := by
  have h1 := (CalcData.lemma_6_6 hX).2.1 fun c => x (.inr c)
  have h2 := transpose_norm hX fun a => x (.inl a)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun a => x a ^ 2)]
  simp only [skew_row, skew_col, neg_sq]
  linarith

/-- `U + W = ν + ℒ(ν)`. -/
theorem U_add_W (ν : X.Pos → ℝ) : X.U ν + X.W ν = X.firstSum ν := by
  have hH := (Lemma6_6.H_pos hX).ne'
  funext x
  rcases x with (i | x) | c
  · simp only [Pi.add_apply, CalcData.U, CalcData.W]
    rw [← mul_add, (hX.isRowRule i).add_eq, CalcData.arg, mul_div_cancel₀ _ hH]
  · simp only [Pi.add_apply, CalcData.U, CalcData.W, add_zero]
  · simp only [Pi.add_apply, CalcData.U, CalcData.W, add_zero]

/-- `F = Δ + 𝒮 Δ` for `Δ = U - ν`. -/
theorem F_eq (ν : X.Pos → ℝ) : X.F ν = (X.U ν - ν) + X.skew *ᵥ (X.U ν - ν) := by
  have h := U_add_W hX ν
  rw [CalcData.firstSum] at h
  have h1 : X.W ν = ν + X.skew *ᵥ ν + X.rhat - X.U ν := by rw [← h, add_sub_cancel_left]
  rw [CalcData.F, h1, mulVec_sub]
  abel

/-- `Δᵀ F = ‖Δ‖²` and `‖F‖² ≤ 2 ‖Δ‖²`. -/
theorem delta_dot (ν : X.Pos → ℝ) : (∑ x, X.F ν x ^ 2) / 2 ≤ (X.U ν - ν) ⬝ᵥ X.F ν := by
  set Δ := X.U ν - ν with hΔ
  have h0 := dot_skew_self Δ
  have h1 := skew_norm hX Δ
  have h2 : Δ ⬝ᵥ X.F ν = ∑ x, Δ x ^ 2 := by
    rw [F_eq hX, ← hΔ, dotProduct_add, h0, add_zero]
    exact Finset.sum_congr rfl fun x _ => (sq _).symm
  have h3 : ∑ x, X.F ν x ^ 2 = ∑ x, Δ x ^ 2 + ∑ x, (X.skew *ᵥ Δ) x ^ 2 := by
    have h4 : ∑ x, X.F ν x ^ 2 =
        ∑ x, Δ x ^ 2 + 2 * (Δ ⬝ᵥ (X.skew *ᵥ Δ)) + ∑ x, (X.skew *ᵥ Δ) x ^ 2 := by
      rw [F_eq hX, ← hΔ, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.add_apply]
      ring
    rw [h4, h0, mul_zero, add_zero]
  have h5 : 0 ≤ ∑ x, Δ x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h2, h3]
  linarith

/-- `ℒ(ζ)` is `H M π` on the inputs and zero elsewhere. -/
theorem L_zeta {ustar : R → ℝ} {π : C → ℝ} (hr : X.Mᵀ *ᵥ ustar = X.r) :
    X.skew *ᵥ (Sum.elim (X.extRow ustar) (X.extCol π)) + X.rhat =
      Sum.elim (Sum.elim (X.H • (X.M *ᵥ π)) 0) 0 := by
  obtain ⟨h1, h2⟩ := (CalcData.lemma_6_6 hX).2.2.1 ustar π
  funext x
  rcases x with a | c
  · rw [Pi.add_apply, skew_row]
    simp only [Sum.elim_inr, Sum.elim_inl, CalcData.rhat, Pi.zero_apply, add_zero]
    exact congrFun h2 a
  · rw [Pi.add_apply, skew_col]
    simp only [Sum.elim_inr, Sum.elim_inl, CalcData.rhat, Pi.zero_apply]
    have h3 : (X.Aᵀ *ᵥ fun a => X.extRow ustar a) c = Sum.elim (X.Mᵀ *ᵥ ustar) 0 c := congrFun h1 c
    rw [h3, hr, neg_add_cancel]

/-- `(ζ - U)ᵀ F = H² J(z)`. -/
theorem zeta_dot {ustar : R → ℝ} {π : C → ℝ} (hr : X.Mᵀ *ᵥ ustar = X.r) (ν : X.Pos → ℝ) :
    ((Sum.elim (X.extRow ustar) (X.extCol π) : X.Pos → ℝ) - X.U ν) ⬝ᵥ X.F ν =
      X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg ν i) := by
  set ζ : X.Pos → ℝ := Sum.elim (X.extRow ustar) (X.extCol π) with hζ
  -- `ℒ(U)` may be replaced by `ℒ(ζ)`, because `𝒮 (ζ - U)` is orthogonal to `ζ - U`.
  have h1 : X.F ν = (X.skew *ᵥ ζ + X.rhat - X.W ν) - X.skew *ᵥ (ζ - X.U ν) := by
    rw [CalcData.F, mulVec_sub]
    abel
  rw [h1, dotProduct_sub, dot_skew_self, sub_zero, hζ, L_zeta hX hr, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, CalcData.W, Pi.zero_apply, sub_zero,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [CalcData.extRow, CalcData.U, rowProduct, Pi.smul_apply, smul_eq_mul]
  ring

end Lemma6_9

end MinCostFlowRandomizedNearLinear
