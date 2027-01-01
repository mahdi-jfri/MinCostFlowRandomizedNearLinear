module

public import Mathlib.Analysis.Normed.Group.Constructions
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Prop6_16

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

namespace Estimates

/-- `ε T ≤ 2^11 ℓ`. -/
theorem eps_T_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : X.ε * X.T ≤ 2 ^ 11 * X.ell := by
  have hε := eps_pos hX
  have h : X.T ≤ 2 * (1024 * (X.ell : ℝ) / X.ε) := (up_lt (T_arg_pos hX)).le
  have h1 := mul_le_mul_of_nonneg_left h hε.le
  have h2 : X.ε * (2 * (1024 * (X.ell : ℝ) / X.ε)) = 2 ^ 11 * X.ell := by
    field_simp
    norm_num
  linarith

/-- If `f ≤ g + c` in every tick, then the integrals differ by at most `T c`. -/
theorem integral_le_add {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) {n₀ : ℕ} (hn : n₀ ≤ X.ticks) {f g : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ n, f n ≤ g n + c) : X.integral n₀ f ≤ X.integral n₀ g + X.T * c := by
  have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.range n₀) => h n
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (tick_pos X).le
  have h3 := mul_le_mul_of_nonneg_right (tick_mul_le hX hn) hc
  unfold integral
  linarith

/-- The right side in the bound on the memories is less than `R / 2`. -/
theorem memory_const_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) :
    2 ^ 15 * (X.ε * X.T * (X.H ^ 2 * X.D)) ≤ X.bigR / 2 := by
  have hN : (0 : ℝ) < 2 ^ X.h := by positivity
  have h1 : (X.ell : ℝ) ≤ 256 * 2 ^ X.h := by
    have h2 : (X.h : ℝ) ≤ 2 ^ X.h := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (X.ell : ℝ) = 256 * X.h := by
      unfold ell
      push_cast
      ring
    linarith
  have h4 : X.ε * X.T ≤ 2 ^ 11 * (256 * 2 ^ X.h) := by linarith [eps_T_le hX]
  have h5 : X.H ^ 2 * X.D ≤ 4 * 2 ^ X.h * 2 ^ X.h :=
    mul_le_mul (H_sq_le hX) (D_le hX) (Nat.cast_nonneg _) (by positivity)
  have h6 := mul_le_mul h4 h5 (by positivity) (by positivity)
  have h7 := pow_le_bigR hX
  have h8 : 0 < (2 : ℝ) ^ X.h * (2 ^ X.h * 2 ^ X.h) := by positivity
  linarith

end Estimates

open Estimates

variable {X : CalcData R C} (hX : X.IsValid)

include hX

variable (Y : Rounding X)

section Potential

variable {ustar : R → ℝ} {π : C → ℝ} (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π)

include hw

/-- **Corollary 6.17.** If there is a witness, then `‖m(t₀)‖_∞ ≤ ℓ + 1` at every tick in `[0, T]`. For
every witness, `∫_0^T (H² J + ε ‖ν‖₁) ≤ 21 ε H² D T` and `∫_0^T (ε ‖ν‖₁ + ‖F‖₂² / 4) ≤ 2^15 ε H² D T`. -/
theorem cor_6_17 :
    (∀ n₀ ≤ X.ticks, ‖(X.traj Y n₀).mem‖ ≤ X.ell + 1) ∧
    X.integral X.ticks (fun n =>
        X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) +
          X.ε * ∑ x, |X.ν Y n x|) ≤ 21 * X.ε * X.H ^ 2 * X.D * X.T ∧
    X.integral X.ticks (fun n =>
        X.ε * ∑ x, |X.ν Y n x| + (∑ x, X.F (X.ν Y n) x ^ 2) / 4) ≤
      2 ^ 15 * X.ε * X.H ^ 2 * X.D * X.T := by
  have hε := eps_pos hX
  have hT := T_pos hX
  have hR := two_pow_le_bigR hX
  have hK : 0 ≤ X.ε * X.T * (X.H ^ 2 * X.D) := by positivity
  -- the right side of Proposition 6.16
  have hright : 20 * (X.ell + X.ε * X.T) * X.H ^ 2 * X.D ≤ 21 * (X.ε * X.T * (X.H ^ 2 * X.D)) := by
    have h1 := mul_le_mul_of_nonneg_right (ell_le hX) (by positivity : 0 ≤ X.H ^ 2 * (X.D : ℝ))
    linarith
  have area := fun {n₀ : ℕ} (hn : n₀ ≤ X.ticks) => (prop_6_16 hX Y hw hn).trans hright
  have hJ : ∀ n, -(2 ^ 14 * X.ε * X.D * X.H ^ 2) ≤
      X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) := fun n => by
    have h1 := mul_le_mul_of_nonneg_left (hw.product_ge fun i => X.arg (X.ν Y n) i) (sq_nonneg X.H)
    linarith
  have hV : ∀ n, 0 ≤ X.ε * ∑ x, |X.ν Y n x| := fun n =>
    mul_nonneg hε.le (Finset.sum_nonneg fun x _ => abs_nonneg _)
  have hF : ∀ n, 0 ≤ (∑ x, X.F (X.ν Y n) x ^ 2) / 4 := fun n =>
    div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (by norm_num)
  have hc : 0 ≤ 2 ^ 14 * X.ε * X.D * X.H ^ 2 := by positivity
  have hpos : ∀ n₀, 0 ≤ X.bigR / 2 * (‖(X.traj Y n₀).mem‖ - (X.ell : ℝ))⁺ := fun n₀ =>
    mul_nonneg (by linarith) (posPart_nonneg _)
  refine ⟨fun n₀ hn => ?_, ?_, ?_⟩
  · have h1 := area hn
    have h2 := integral_le_add hX hn (f := fun _ => 0) (g := fun n =>
      X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) +
        X.ε * ∑ x, |X.ν Y n x| + (∑ x, X.F (X.ν Y n) x ^ 2) / 4) hc
      (fun n => by linarith [hJ n, hV n, hF n])
    have h3 : X.integral n₀ (fun _ => 0) = 0 := by simp [integral]
    rw [h3] at h2
    have h4 := memory_const_le hX
    have h5 : X.bigR / 2 * (‖(X.traj Y n₀).mem‖ - (X.ell : ℝ))⁺ ≤ X.bigR / 2 * 1 := by linarith
    have h6 := le_of_mul_le_mul_left h5 (by linarith)
    linarith [le_posPart (‖(X.traj Y n₀).mem‖ - (X.ell : ℝ))]
  · have h1 := area (le_refl X.ticks)
    have h2 := integral_le_add hX (le_refl X.ticks) (f := fun n =>
      X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) +
        X.ε * ∑ x, |X.ν Y n x|) (g := fun n =>
      X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) +
        X.ε * ∑ x, |X.ν Y n x| + (∑ x, X.F (X.ν Y n) x ^ 2) / 4) le_rfl
      (fun n => by linarith [hF n])
    linarith [hpos X.ticks]
  · have h1 := area (le_refl X.ticks)
    have h2 := integral_le_add hX (le_refl X.ticks) (f := fun n =>
      X.ε * ∑ x, |X.ν Y n x| + (∑ x, X.F (X.ν Y n) x ^ 2) / 4) (g := fun n =>
      X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) +
        X.ε * ∑ x, |X.ν Y n x| + (∑ x, X.F (X.ν Y n) x ^ 2) / 4) hc
      (fun n => by linarith [hJ n])
    linarith [hpos X.ticks]

end Potential

end CalcData

end MinCostFlowRandomizedNearLinear
