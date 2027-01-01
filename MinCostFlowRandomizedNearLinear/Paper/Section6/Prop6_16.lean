module

public import Mathlib.Analysis.Normed.Group.Constructions
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_9
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_15

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

namespace Estimates

/-! ### The time and the witness -/

/-- The argument of `up` in the definition of `T` is positive. -/
theorem T_arg_pos {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : 0 < 1024 * (X.ell : ℝ) / X.ε := by
  have hε := eps_pos hX
  have h1 : 0 < X.ell := by
    have := hX.h_ge
    unfold ell
    omega
  have h2 : (0 : ℝ) < X.ell := by exact_mod_cast h1
  positivity

/-- `1024 ℓ ≤ ε T`. -/
theorem ell_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : 1024 * (X.ell : ℝ) ≤ X.ε * X.T := by
  have h : 1024 * (X.ell : ℝ) / X.ε ≤ X.T := le_up _
  rw [div_le_iff₀ (eps_pos hX)] at h
  linarith

theorem T_pos {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : 0 < X.T :=
  (T_arg_pos hX).trans_le (le_up _)

/-- A tick `n₀` in `[0, T]` is a time of at most `T`. -/
theorem tick_mul_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) {n₀ : ℕ} (hn : n₀ ≤ X.ticks) : X.tick * n₀ ≤ X.T := by
  have h1 : (n₀ : ℝ) ≤ X.T / X.tick :=
    (Nat.cast_le.2 hn).trans (Nat.floor_le (div_nonneg (T_pos hX).le (tick_pos X).le))
  rw [le_div_iff₀ (tick_pos X)] at h1
  linarith

theorem abs_M_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) (i : R) (j : C) : |X.M i j| ≤ (2 ^ 16)⁻¹ :=
  (Finset.single_le_sum (f := fun i => |X.M i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans (hX.col_sum j)

/-- A witness implies `‖r‖_∞ ≤ 2 D`. -/
theorem abs_r_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) (j : C) : |X.r j| ≤ 2 * X.D := by
  have h1 : X.r j = ∑ i, ustar i * X.M i j := by
    rw [← hw.transpose_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1]
  refine (abs_sum_mul_le _ _ (by norm_num) hw.sum_ustar fun i => abs_M_le hX i j).trans ?_
  have := one_le_D hX
  linarith

/-! ### The function `Φ` -/

theorem beta_neg {R C : Type*} (X : CalcData R C) (x : ℝ) : X.β (-x) = -X.β x := by
  rcases le_total 0 x with h | h
  · rw [beta_of_nonneg X h, beta_of_nonpos X (neg_nonpos.2 h), neg_neg]
  · rw [beta_of_nonpos X h, beta_of_nonneg X (neg_nonneg.2 h), neg_neg]

theorem Phi_zero {R C : Type*} (X : CalcData R C) : X.Φ 0 = 0 :=
  intervalIntegral.integral_same

theorem Phi_neg {R C : Type*} (X : CalcData R C) (x : ℝ) : X.Φ (-x) = X.Φ x := by
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x) X.β
  simp only [beta_neg, intervalIntegral.integral_neg, neg_zero] at h1
  unfold Φ
  rw [intervalIntegral.integral_symm, ← h1, neg_neg]

theorem beta_nonneg {R C : Type*} (X : CalcData R C) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ X.β x := by
  rw [beta_of_nonneg X hx]
  exact cap_nonneg X hx

theorem Phi_ge_of_nonneg {R C : Type*} (X : CalcData R C) {x : ℝ} (hx : 0 ≤ x) :
    (X.bigR - 1) * (x - X.ell)⁺ ≤ X.Φ x := by
  have hc := beta_continuous X
  rcases le_total x X.ell with h | h
  · rw [posPart_eq_zero.2 (sub_nonpos.2 h), mul_zero]
    exact intervalIntegral.integral_nonneg hx fun ξ hξ => beta_nonneg X hξ.1
  · rw [posPart_eq_self.2 (sub_nonneg.2 h)]
    have hl : (0 : ℝ) ≤ X.ell := Nat.cast_nonneg _
    have h1 : X.Φ x = (∫ ξ in (0 : ℝ)..X.ell, X.β ξ) + ∫ ξ in (X.ell : ℝ)..x, X.β ξ :=
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    have h2 : 0 ≤ ∫ ξ in (0 : ℝ)..X.ell, X.β ξ :=
      intervalIntegral.integral_nonneg hl fun ξ hξ => beta_nonneg X hξ.1
    have h3 : ∫ _ in (X.ell : ℝ)..x, (X.bigR - 1) ≤ ∫ ξ in (X.ell : ℝ)..x, X.β ξ := by
      refine intervalIntegral.integral_mono_on h (by simp) (hc.intervalIntegrable _ _) fun ξ hξ => ?_
      have h4 := hl.trans hξ.1
      have h5 := le_abs_beta X (x := ξ) (hξ.1.trans (le_abs_self ξ))
      rwa [abs_of_nonneg (beta_nonneg X h4)] at h5
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    rw [h1]
    linarith

/-- `Φ` is nonnegative and its slope has magnitude at least `R - 1` outside `[-ℓ, ℓ]`. -/
theorem Phi_ge {R C : Type*} (X : CalcData R C) (x : ℝ) :
    (X.bigR - 1) * (|x| - X.ell)⁺ ≤ X.Φ x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact Phi_ge_of_nonneg X h
  · rw [abs_of_nonpos h, ← Phi_neg]
    exact Phi_ge_of_nonneg X (neg_nonneg.2 h)

/-! ### The sum over the save intervals of one position -/

/-- From the last save before tick `n` up to tick `n` the last save stays the same. -/
theorem last_eq (X : CalcData R C) (Y : Rounding X) (x : X.Pos) (n : ℕ) :
    ∀ m, (X.traj Y n).last x ≤ m → m ≤ n → (X.traj Y m).last x = (X.traj Y n).last x := by
  induction n with
  | zero =>
    intro m _ hm
    rw [Nat.le_zero.1 hm]
  | succ n ih =>
    intro m h1 h2
    rcases h2.eq_or_lt with rfl | h2
    · rfl
    rcases save_cases X Y n x with ⟨h, -⟩ | ⟨-, h, -⟩
    · omega
    · rw [h] at h1 ⊢
      exact ih m h1 (by omega)

/-- Lemma 6.15, summed over the save intervals of position `x` in `[0, t₀]`. The proof goes by
induction over the intervals. -/
theorem Phi_mem_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X)
    (hr : ∀ j, |X.r j| ≤ 2 * X.D) (x : X.Pos) (n : ℕ) (hn : n ≤ X.ticks) :
    X.Φ ((X.traj Y n).mem x) ≤ X.tick * ∑ k ∈ Finset.range n,
      (X.ν Y k x * X.rate Y (X.ν Y k) x + X.rate Y (X.ν Y k) x ^ 2 / 32) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Finset.range_zero, Finset.sum_empty, mul_zero]
      exact (Phi_zero X).le
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a, a = (X.traj Y c).last x := ⟨_, rfl⟩
    have hac : a ≤ c := ha ▸ last_le X Y c x
    have hlast : ∀ m, a ≤ m → m < c + 1 → (X.traj Y m).last x = a := fun m h1 h2 => by
      rw [ha]
      exact last_eq X Y x c m (ha ▸ h1) (by omega)
    have h1 := ih a (by omega) (by omega)
    have h2 := lemma_6_15 hX Y hr x (by omega : a ≤ c + 1) hn (hlast a le_rfl (by omega)) hlast
    dsimp only at h2
    have h3 := mem_eq_saved X Y a x (hlast a le_rfl (by omega))
    rw [← h3, ← mem_eq_add_sum X Y x (by omega : a ≤ c + 1)] at h2
    have h4 : ∑ k ∈ Finset.Ico a (c + 1), (X.β ((X.traj Y a).mem x) * X.rate Y (X.ν Y k) x +
          X.rate Y (X.ν Y k) x ^ 2 / 32) =
        ∑ k ∈ Finset.Ico a (c + 1), (X.ν Y k x * X.rate Y (X.ν Y k) x +
          X.rate Y (X.ν Y k) x ^ 2 / 32) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have h5 : X.ν Y k x = X.β ((X.traj Y a).mem x) := by
        rw [h3, ← saved_eq X Y x hlast k hk.1 hk.2]
        rfl
      rw [h5]
    rw [h4] at h2
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : a ≤ c + 1), mul_add]
    linarith

/-! ### The two bounds on the potential -/

/-- The lower bound on `∑_i Φ(m_i) - ζᵀ m`. -/
theorem potential_ge {X : CalcData R C} (hX : X.IsValid) (ζ m : X.Pos → ℝ)
    (hζ : ∑ x, |ζ x| ≤ 18 * X.H ^ 2 * X.D) :
    X.bigR / 2 * (‖m‖ - X.ell)⁺ - X.ell * ∑ x, |ζ x| ≤ ∑ x, X.Φ (m x) - ∑ x, ζ x * m x := by
  have hR := pow_le_bigR hX
  have hR1 := two_pow_le_bigR hX
  have hN : (1 : ℝ) ≤ 2 ^ X.h := one_le_pow₀ one_le_two
  have hζR : ∑ x, |ζ x| ≤ X.bigR / 4 := by
    have h1 : X.H ^ 2 * X.D ≤ 4 * 2 ^ X.h * 2 ^ X.h :=
      mul_le_mul (H_sq_le hX) (D_le hX) (Nat.cast_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ X.h * 2 ^ X.h ≤ 2 ^ X.h * (2 ^ X.h * 2 ^ X.h) :=
      le_mul_of_one_le_left (by positivity) hN
    linarith
  have h1 : ∀ x, X.bigR / 2 * (|m x| - X.ell)⁺ - X.ell * |ζ x| ≤ X.Φ (m x) - ζ x * m x := fun x => by
    have hp : 0 ≤ (|m x| - (X.ell : ℝ))⁺ := posPart_nonneg _
    have a1 : |ζ x| ≤ X.bigR / 4 :=
      (Finset.single_le_sum (f := fun x => |ζ x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ x)).trans hζR
    have a2 : |m x| ≤ X.ell + (|m x| - (X.ell : ℝ))⁺ := by linarith [le_posPart (|m x| - (X.ell : ℝ))]
    have a3 : ζ x * m x ≤ |ζ x| * (X.ell + (|m x| - (X.ell : ℝ))⁺) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
    have a4 := Phi_ge X (m x)
    have a5 : 0 ≤ (X.bigR - 1 - |ζ x| - X.bigR / 2) * (|m x| - (X.ell : ℝ))⁺ :=
      mul_nonneg (by linarith) hp
    linarith
  have h2 : (‖m‖ - (X.ell : ℝ))⁺ ≤ ∑ x, (|m x| - (X.ell : ℝ))⁺ := by
    have h0 : 0 ≤ ∑ x, (|m x| - (X.ell : ℝ))⁺ := Finset.sum_nonneg fun x _ => posPart_nonneg _
    refine sup_le ?_ h0
    rw [sub_le_iff_le_add, pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    have h3 := Finset.single_le_sum (f := fun x => (|m x| - (X.ell : ℝ))⁺)
      (fun _ _ => posPart_nonneg _) (Finset.mem_univ x)
    rw [Real.norm_eq_abs]
    linarith [le_posPart (|m x| - (X.ell : ℝ))]
  have h3 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ X.bigR / 2)
  linarith

/-- The bound on the integrand in the upper bound, for the displays `ν`. -/
theorem integrand_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) (ν ζ : X.Pos → ℝ)
    (hζ : ζ = Sum.elim (X.extRow ustar) (X.extCol π)) :
    ∑ x, (ν x * X.rate Y ν x + X.rate Y ν x ^ 2 / 32) - ∑ x, ζ x * X.rate Y ν x ≤
      33 / 32 * X.ε * ∑ x, |ζ x| + X.ε ^ 2 * X.H ^ 2 * X.D -
        (X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg ν i) + X.ε * ∑ x, |ν x| +
          (∑ x, X.F ν x ^ 2) / 4) := by
  have h1 := (lemma_6_9 hX hw).2 ν
  rw [← hζ] at h1
  obtain ⟨h2, h3, h4, -⟩ := lemma_6_13 hX Y ν
  have h5 : -∑ x, ζ x * (X.rate Y ν x - X.F ν x) ≤ 33 / 32 * X.ε * ∑ x, |ζ x| := by
    have h6 := abs_sum_mul_le ζ (fun x => X.rate Y ν x - X.F ν x)
      (by linarith [eps_pos hX] : 0 ≤ 33 / 32 * X.ε) le_rfl h3
    linarith [neg_abs_le (∑ x, ζ x * (X.rate Y ν x - X.F ν x))]
  have h7 : ∑ x, (ν x * X.rate Y ν x + X.rate Y ν x ^ 2 / 32) - ∑ x, ζ x * X.rate Y ν x =
      -((ζ - ν) ⬝ᵥ X.F ν) + ν ⬝ᵥ (X.rate Y ν - X.F ν) - ∑ x, ζ x * (X.rate Y ν x - X.F ν x) +
        (∑ x, X.rate Y ν x ^ 2) / 32 := by
    simp only [dotProduct, Pi.sub_apply, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h8 : 0 ≤ ∑ x, X.F ν x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  rw [h7]
  linarith

end Estimates

open Estimates

variable {X : CalcData R C} (hX : X.IsValid)

include hX

variable (Y : Rounding X)

section Potential

variable {ustar : R → ℝ} {π : C → ℝ} (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π)

include hw

/-- **Proposition 6.16.** For a witness and every tick `n₀` in `[0, T]`, at time `t₀`:
`(R/2) [‖m(t₀)‖_∞ - ℓ]₊ + ∫_0^{t₀} (H² J + ε ‖ν‖₁ + ‖F‖₂² / 4) ≤ 20 (ℓ + ε T) H² D`. -/
theorem prop_6_16 {n₀ : ℕ} (hn : n₀ ≤ X.ticks) :
    X.bigR / 2 * (‖(X.traj Y n₀).mem‖ - X.ell)⁺ +
      X.integral n₀ (fun n =>
        X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) +
          X.ε * ∑ x, |X.ν Y n x| + (∑ x, X.F (X.ν Y n) x ^ 2) / 4) ≤
      20 * (X.ell + X.ε * X.T) * X.H ^ 2 * X.D := by
  have hr := abs_r_le hX hw
  have hε := eps_pos hX
  have hτ := tick_pos X
  obtain ⟨ζ, hζ⟩ : ∃ ζ : X.Pos → ℝ, ζ = Sum.elim (X.extRow ustar) (X.extCol π) := ⟨_, rfl⟩
  have hζ1 : ∑ x, |ζ x| ≤ 18 * X.H ^ 2 * X.D := by
    rw [hζ]
    exact (lemma_6_9 hX hw).1
  have hζ0 : 0 ≤ ∑ x, |ζ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have lower := potential_ge hX ζ (X.traj Y n₀).mem hζ1
  -- the upper bound
  have h1 : ∑ x, X.Φ ((X.traj Y n₀).mem x) ≤ X.tick * ∑ k ∈ Finset.range n₀,
      ∑ x, (X.ν Y k x * X.rate Y (X.ν Y k) x + X.rate Y (X.ν Y k) x ^ 2 / 32) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => Phi_mem_le hX Y hr x n₀ hn
  have h2 : ∑ x, ζ x * (X.traj Y n₀).mem x = X.tick * ∑ k ∈ Finset.range n₀,
      ∑ x, ζ x * X.rate Y (X.ν Y k) x := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 := mem_eq_add_sum X Y x (Nat.zero_le n₀)
    have h4 : (X.traj Y 0).mem x = 0 := rfl
    rw [h3, h4, zero_add, ← Finset.range_eq_Ico, ← Finset.mul_sum]
    ring
  have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n₀) =>
    integrand_le hX Y hw (X.ν Y k) ζ hζ
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hτ.le
  have hK : 0 ≤ 33 / 32 * X.ε * ∑ x, |ζ x| + X.ε ^ 2 * X.H ^ 2 * X.D := by positivity
  have h7 := mul_le_mul_of_nonneg_right (tick_mul_le hX hn) hK
  have upper : ∑ x, X.Φ ((X.traj Y n₀).mem x) - ∑ x, ζ x * (X.traj Y n₀).mem x ≤
      X.T * (33 / 32 * X.ε * ∑ x, |ζ x| + X.ε ^ 2 * X.H ^ 2 * X.D) -
        X.integral n₀ (fun n =>
          X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) +
            X.ε * ∑ x, |X.ν Y n x| + (∑ x, X.F (X.ν Y n) x ^ 2) / 4) := by
    unfold integral
    rw [h2]
    linarith
  -- both bounds together
  have hT := T_pos hX
  have hl : (0 : ℝ) ≤ X.ell := Nat.cast_nonneg _
  have h8 : (X.ell + 33 / 32 * (X.ε * X.T)) * ∑ x, |ζ x| ≤
      (X.ell + 33 / 32 * (X.ε * X.T)) * (18 * X.H ^ 2 * X.D) :=
    mul_le_mul_of_nonneg_left hζ1 (by positivity)
  have h9 : X.ε * (X.ε * X.T * (X.H ^ 2 * X.D)) ≤ 1 / 16 * (X.ε * X.T * (X.H ^ 2 * X.D)) :=
    mul_le_mul_of_nonneg_right hX.ε_range.2 (by positivity)
  have h10 : 0 ≤ X.ε * X.T * (X.H ^ 2 * X.D) := by positivity
  have h11 : 0 ≤ X.ell * (X.H ^ 2 * X.D) := by positivity
  linarith

end Potential

end CalcData

end MinCostFlowRandomizedNearLinear
