module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_11
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_13

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

namespace Estimates

/-! ### The integral of `β` -/

/-- `Φ(ω + d) - Φ(ω) ≤ β(ω) d + (1 + |β(ω)|) d²` for `|d| ≤ 1`, because the slopes of `β` near `ω` are
at most `2 (1 + |β(ω)|)`. -/
theorem Phi_sub_le {X : CalcData R C} (hX : X.IsValid) (ω d : ℝ) (hd : |d| ≤ 1) :
    X.Φ (ω + d) - X.Φ ω ≤ X.β ω * d + (1 + |X.β ω|) * d ^ 2 := by
  have hc : Continuous X.β := (lemma_6_11 hX).1.1
  have h1 : X.Φ (ω + d) - X.Φ ω = ∫ ξ in ω..(ω + d), X.β ξ :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have h2 : ∫ ξ in ω..(ω + d), X.β ξ = ∫ s in (0 : ℝ)..1, d * X.β (ω + d * s) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_add_mul]
    simp
  have hc2 : Continuous fun s : ℝ => d * X.β (ω + d * s) := by fun_prop
  have hc3 : Continuous fun s : ℝ => d * X.β ω + 2 * (1 + |X.β ω|) * d ^ 2 * s := by fun_prop
  have h3 : ∫ s in (0 : ℝ)..1, d * X.β (ω + d * s) ≤
      ∫ s in (0 : ℝ)..1, (d * X.β ω + 2 * (1 + |X.β ω|) * d ^ 2 * s) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hc2.intervalIntegrable _ _)
      (hc3.intervalIntegrable _ _) fun s hs => ?_
    have h4 : |ω + d * s - ω| ≤ 1 := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_right (abs_nonneg d) hs.2).trans hd
    have h5 := ((lemma_6_11 hX).2 (ω + d * s) ω h4).2 (ω + d * s) Set.right_mem_uIcc ω
      Set.left_mem_uIcc
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1] at h5
    have h6 : d * (X.β (ω + d * s) - X.β ω) ≤ |d| * (2 * (1 + |X.β ω|) * (|d| * s)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    have h7 : |d| * (2 * (1 + |X.β ω|) * (|d| * s)) = 2 * (1 + |X.β ω|) * |d| ^ 2 * s := by ring
    rw [h7, sq_abs] at h6
    linarith
  rw [h1, h2]
  refine h3.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (by simp) ((by fun_prop : Continuous fun s : ℝ =>
      2 * (1 + |X.β ω|) * d ^ 2 * s).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul (2 * (1 + |X.β ω|) * d ^ 2),
    integral_id, smul_eq_mul]
  ring

/-! ### One step of the trajectory -/

theorem tick_pos {R C : Type*} (X : CalcData R C) : 0 < X.tick := by
  have := one_le_bigR X
  unfold tick
  positivity

theorem mem_succ (X : CalcData R C) (Y : Rounding X) (n : ℕ) (x : X.Pos) :
    (X.traj Y (n + 1)).mem x = (X.traj Y n).mem x + X.tick * X.rate Y (X.ν Y n) x := rfl

theorem save_cases (X : CalcData R C) (Y : Rounding X) (n : ℕ) (x : X.Pos) :
    ((X.traj Y (n + 1)).last x = n + 1 ∧ (X.traj Y (n + 1)).saved x = (X.traj Y (n + 1)).mem x) ∨
    (¬X.MustSave (X.traj Y n) (n + 1) ((X.traj Y (n + 1)).mem x) x ∧
      (X.traj Y (n + 1)).last x = (X.traj Y n).last x ∧
      (X.traj Y (n + 1)).saved x = (X.traj Y n).saved x) := by
  classical
  by_cases h : X.MustSave (X.traj Y n) (n + 1) ((X.traj Y (n + 1)).mem x) x
  · exact .inl ⟨ite_eq_left h, ite_eq_left h⟩
  · exact .inr ⟨h, ite_eq_right h, ite_eq_right h⟩

theorem last_le (X : CalcData R C) (Y : Rounding X) (n : ℕ) (x : X.Pos) :
    (X.traj Y n).last x ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases save_cases X Y n x with ⟨h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    exact ih.trans (Nat.le_succ n)

/-- At time `0` and at a save the memory is the saved value. -/
theorem mem_eq_saved (X : CalcData R C) (Y : Rounding X) (n : ℕ) (x : X.Pos)
    (h : (X.traj Y n).last x = n) : (X.traj Y n).mem x = (X.traj Y n).saved x := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases save_cases X Y n x with ⟨-, h'⟩ | ⟨-, h', -⟩
    · exact h'.symm
    · have := last_le X Y n x
      omega

/-- The change of a memory is the integral of its rate. -/
theorem mem_eq_add_sum (X : CalcData R C) (Y : Rounding X) (x : X.Pos) {a b : ℕ} (hab : a ≤ b) :
    (X.traj Y b).mem x =
      (X.traj Y a).mem x + X.tick * ∑ n ∈ Finset.Ico a b, X.rate Y (X.ν Y n) x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [mem_succ, ih, Finset.sum_Ico_succ_top hab]
    ring

/-- The saved value does not change during a save interval. -/
theorem saved_eq (X : CalcData R C) (Y : Rounding X) (x : X.Pos) {a b : ℕ}
    (hlast : ∀ n, a ≤ n → n < b → (X.traj Y n).last x = a) :
    ∀ n, a ≤ n → n < b → (X.traj Y n).saved x = (X.traj Y a).saved x := by
  intro n han
  induction n, han using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ n han ih =>
    intro hn
    rcases save_cases X Y n x with ⟨h, -⟩ | ⟨-, -, h⟩
    · have := hlast (n + 1) (by omega) hn
      omega
    · rw [h]
      exact ih (by omega)

theorem abs_display_le (X : CalcData R C) (Y : Rounding X) (n : ℕ) (x : X.Pos) :
    |X.ν Y n x| ≤ X.bigR :=
  abs_beta_le X _

/-- During one tick a memory moves by at most `R^-2`. -/
theorem abs_tick_rate_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X)
    (hr : ∀ j, |X.r j| ≤ 2 * X.D) (n : ℕ) (x : X.Pos) :
    |X.tick * X.rate Y (X.ν Y n) x| ≤ (X.bigR ^ 2)⁻¹ := by
  have hR := one_le_bigR X
  have h := (lemma_6_13 hX Y (X.ν Y n)).2.2.2 (abs_display_le X Y n) hr x
  rw [abs_mul, abs_of_pos (tick_pos X)]
  refine (mul_le_mul_of_nonneg_left h.le (tick_pos X).le).trans (le_of_eq ?_)
  unfold tick
  field_simp

theorem two_pow_le_bigR {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : 2 ^ 64 ≤ X.bigR := by
  have hN : (1 : ℝ) ≤ 2 ^ X.h := one_le_pow₀ one_le_two
  have h1 := one_le_mul_of_one_le_of_one_le hN (one_le_mul_of_one_le_of_one_le hN hN)
  linarith [pow_le_bigR hX]

/-- In a save interval the memory moves by at most `1/128`, and the length of the interval times
`1 + |ν_x|` is at most `1/128`: neither condition for a save holds one tick before the end. -/
theorem interval_bounds {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X)
    (hr : ∀ j, |X.r j| ≤ 2 * X.D) (x : X.Pos) {a b : ℕ} (hab : a ≤ b)
    (ha : (X.traj Y a).last x = a)
    (hlast : ∀ n, a ≤ n → n < b + 1 → (X.traj Y n).last x = a) :
    |X.tick * ∑ n ∈ Finset.Ico a (b + 1), X.rate Y (X.ν Y n) x| ≤ 1 / 128 ∧
      ((b + 1 : ℕ) - a : ℝ) * X.tick * (1 + |X.β ((X.traj Y a).saved x)|) ≤ 1 / 128 := by
  have hR := two_pow_le_bigR hX
  have hR0 : 0 < X.bigR := by linarith
  have hR2 : (X.bigR ^ 2)⁻¹ ≤ 1 / 1024 := by
    rw [← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rw [sq]
    have := mul_le_mul hR hR (by norm_num) hR0.le
    linarith
  -- the state one tick before the end
  have h1 : |X.tick * ∑ n ∈ Finset.Ico a b, X.rate Y (X.ν Y n) x| ≤ 1 / 256 ∧
      ((b : ℝ) - a) * X.tick * (1 + |X.β ((X.traj Y a).saved x)|) ≤ 1 / 256 := by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hs := saved_eq X Y x hlast c (by omega) (by omega)
    have hl := hlast c (by omega) (by omega)
    rcases save_cases X Y c x with ⟨h, -⟩ | ⟨h, -, -⟩
    · have := hlast (c + 1) (by omega) (by omega)
      omega
    · unfold MustSave display at h
      rw [not_or, not_le, not_le, hs, hl, mem_eq_add_sum X Y x hab, mem_eq_saved X Y a x ha,
        add_sub_cancel_left] at h
      exact ⟨h.1.le, by exact_mod_cast h.2.le⟩
  constructor
  · rw [Finset.sum_Ico_succ_top hab, mul_add]
    have h2 := abs_tick_rate_le hX Y hr b x
    have h3 := abs_add_le (X.tick * ∑ n ∈ Finset.Ico a b, X.rate Y (X.ν Y n) x)
      (X.tick * X.rate Y (X.ν Y b) x)
    linarith [h1.1]
  · have h2 : X.tick * (1 + |X.β ((X.traj Y a).saved x)|) ≤ 1 / 256 := by
      have h3 : 1 + |X.β ((X.traj Y a).saved x)| ≤ X.bigR ^ 2 := by
        have h4 := abs_beta_le X ((X.traj Y a).saved x)
        have h5 : 2 * X.bigR ≤ X.bigR * X.bigR := mul_le_mul_of_nonneg_right (by linarith) hR0.le
        rw [sq]
        linarith
      refine (mul_le_mul_of_nonneg_left h3 (tick_pos X).le).trans ?_
      have h6 : X.tick * X.bigR ^ 2 = (X.bigR ^ 2)⁻¹ := by
        unfold tick
        field_simp
      rw [h6]
      linarith
    push_cast
    linarith [h1.2]

end Estimates

open Estimates

variable {X : CalcData R C} (hX : X.IsValid)

include hX

variable (Y : Rounding X)

/-- **Lemma 6.15.** Suppose `‖r‖_∞ ≤ 2 D`. Let the interval from tick `a` to tick `b` start at time `0` or
at a save of position `x`, and end no later than the next save of `x`. So `a` is the tick of the last
save throughout. With the saved value `ω`, the display `ν_x = β(ω)` and the change
`d = ∫ ϱ_x` of the memory, `Φ(ω + d) - Φ(ω) ≤ ∫ (ν_x ϱ_x + ϱ_x² / 32)`. -/
theorem lemma_6_15 (hr : ∀ j, |X.r j| ≤ 2 * X.D) (x : X.Pos) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ X.ticks) (ha : (X.traj Y a).last x = a)
    (hlast : ∀ n, a ≤ n → n < b → (X.traj Y n).last x = a) :
    let ω := (X.traj Y a).saved x
    let d := X.tick * ∑ n ∈ Finset.Ico a b, X.rate Y (X.ν Y n) x
    X.Φ (ω + d) - X.Φ ω ≤ X.tick * ∑ n ∈ Finset.Ico a b,
      (X.β ω * X.rate Y (X.ν Y n) x + X.rate Y (X.ν Y n) x ^ 2 / 32) := by
  intro ω d
  rcases hab.eq_or_lt with rfl | hlt
  · simp [d]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨h1, h2⟩ := interval_bounds hX Y hr x (by omega : a ≤ c) ha hlast
  have h3 := Phi_sub_le hX ω d (h1.trans (by norm_num))
  have hτ := tick_pos X
  set ϱ := fun n => X.rate Y (X.ν Y n) x with hϱ
  have hS : 0 ≤ X.tick * ∑ n ∈ Finset.Ico a (c + 1), ϱ n ^ 2 :=
    mul_nonneg hτ.le (Finset.sum_nonneg fun n _ => sq_nonneg _)
  -- the Cauchy-Schwarz inequality
  have h4 : d ^ 2 ≤ ((c + 1 : ℕ) - a : ℝ) * X.tick * (X.tick * ∑ n ∈ Finset.Ico a (c + 1), ϱ n ^ 2) := by
    have h5 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico a (c + 1)) (f := ϱ)
    rw [Nat.card_Ico, Nat.cast_sub hab] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg X.tick)
    have h7 : d ^ 2 = X.tick ^ 2 * (∑ n ∈ Finset.Ico a (c + 1), ϱ n) ^ 2 := mul_pow _ _ _
    rw [h7]
    linarith
  have h8 : (1 + |X.β ω|) * d ^ 2 ≤ 1 / 128 * (X.tick * ∑ n ∈ Finset.Ico a (c + 1), ϱ n ^ 2) := by
    have h9 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 + |X.β ω|)
    have h10 := mul_le_mul_of_nonneg_right h2 hS
    linarith
  have h11 : X.tick * ∑ n ∈ Finset.Ico a (c + 1), (X.β ω * ϱ n + ϱ n ^ 2 / 32) =
      X.β ω * d + 1 / 32 * (X.tick * ∑ n ∈ Finset.Ico a (c + 1), ϱ n ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  rw [h11]
  linarith

end CalcData

end MinCostFlowRandomizedNearLinear
