module

public import Mathlib.Algebra.Order.Floor.Semifield
public import MinCostFlowRandomizedNearLinear.Paper.Section6
public import MinCostFlowRandomizedNearLinear.Program.Section6.Clock

/-!
# Lemma 5.6(b): the integers of the algorithm as real numbers
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ : Type*} {E : Net S ρ} {R C : Type*}

/-- `rnd` rounds to a nearest integer. -/
theorem rnd_eq_round {e : ℕ} (he : 1 ≤ e) (z : ℤ) : rnd e z = round ((z : ℝ) / 2 ^ e) := by
  rw [round_eq]
  unfold rnd
  have h1 : (z : ℝ) / 2 ^ e + 1 / 2 = ((z + 2 ^ (e - 1) : ℤ) : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
    push_cast
    rw [pow_succ]
    field_simp
  rw [h1, Int.floor_div_natCast, Int.floor_intCast]
  push_cast
  rfl

/-- The display function in integers. -/
theorem betaI_cast (X : CalcData R C) {h g : ℕ} (hh : X.h = h) (w : ℤ) :
    (betaI h g w : ℝ) = 2 ^ g * X.β (w / 2 ^ g) := by
  have hg : (0 : ℝ) < 2 ^ g := by positivity
  -- the value for the absolute value
  have key : ∀ a : ℕ, ((min (2 ^ (256 * h + g)) ((2 ^ g + a - min (a / 2 ^ g) (256 * h + 1) * 2 ^ g) *
      2 ^ min (a / 2 ^ g) (256 * h + 1) - 2 ^ g) : ℕ) : ℝ) = 2 ^ g * min X.bigR
        (2 ^ ⌊(a : ℝ) / 2 ^ g⌋₊ * (1 + (a : ℝ) / 2 ^ g - ⌊(a : ℝ) / 2 ^ g⌋₊) - 1) := by
    intro a
    have hfl : ⌊(a : ℝ) / 2 ^ g⌋₊ = a / 2 ^ g := by
      have := Nat.floor_div_eq_div (K := ℝ) a (2 ^ g)
      push_cast at this
      exact this
    have hR : X.bigR = 2 ^ (256 * h) := by rw [CalcData.bigR, CalcData.ell, hh]
    rw [hfl, hR]
    set f := a / 2 ^ g with hf
    have h1 : f * 2 ^ g ≤ a := Nat.div_mul_le_self _ _
    have h2 : 2 ^ g * (2 ^ (256 * h) : ℝ) = 2 ^ (256 * h + g) := by rw [pow_add]; ring
    rcases le_total f (256 * h + 1) with h3 | h3
    · rw [min_eq_left h3, mul_min_of_nonneg _ _ hg.le, h2]
      have h4 : 2 ^ g ≤ (2 ^ g + a - f * 2 ^ g) * 2 ^ f :=
        (show 2 ^ g ≤ 2 ^ g + a - f * 2 ^ g by
          rw [Nat.add_sub_assoc h1]; exact Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      rw [Nat.cast_min, Nat.cast_sub h4, Nat.cast_mul, Nat.cast_sub (h1.trans (Nat.le_add_left _ _))]
      push_cast
      congr 1
      field_simp
    · rw [min_eq_right h3]
      have h5 : (256 * h + 1) * 2 ^ g ≤ f * 2 ^ g := Nat.mul_le_mul_right _ h3
      have h4 : 2 ^ (256 * h + g) ≤ (2 ^ g + a - (256 * h + 1) * 2 ^ g) * 2 ^ (256 * h + 1) - 2 ^ g := by
        have h6 : 2 ^ g * 2 ^ (256 * h + 1) ≤
            (2 ^ g + a - (256 * h + 1) * 2 ^ g) * 2 ^ (256 * h + 1) :=
          Nat.mul_le_mul_right _ (by
            rw [Nat.add_sub_assoc (h5.trans h1)]; exact Nat.le_add_right _ _)
        have h7 : 2 ^ g * 2 ^ (256 * h + 1) = 2 ^ (256 * h + g) + 2 ^ (256 * h + g) := by
          rw [← pow_add, ← two_mul, ← pow_succ']
          congr 1
          omega
        have h8 : 2 ^ g ≤ 2 ^ (256 * h + g) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [min_eq_left h4, min_eq_left]
      · push_cast
        exact h2.symm
      · have h6 : (2 : ℝ) ^ (256 * h + 1) ≤ 2 ^ f := pow_le_pow_right₀ (by norm_num) h3
        have h7 : (f : ℝ) ≤ a / 2 ^ g := by
          rw [le_div_iff₀ hg]
          exact_mod_cast h1
        have h8 : (1 : ℝ) ≤ 2 ^ (256 * h) := one_le_pow₀ (by norm_num)
        have h9 : (2 : ℝ) ^ f * 1 ≤ 2 ^ f * (1 + a / 2 ^ g - f) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [pow_succ] at h6
        linarith
  have habs : |(w : ℝ) / 2 ^ g| = (w.natAbs : ℝ) / 2 ^ g := by
    rw [abs_div, abs_of_pos hg, Nat.cast_natAbs, Int.cast_abs]
  unfold betaI CalcData.β
  dsimp only
  rw [habs, mul_left_comm, ← key]
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have : (w : ℝ) / 2 ^ g < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hw) hg
    rw [ite_eq_left hw, sign_neg this, Int.cast_neg, Int.cast_natCast, SignType.coe_neg_one, neg_one_mul]
  · subst hw
    simp
  · have : 0 < (w : ℝ) / 2 ^ g := div_pos (by exact_mod_cast hw) hg
    rw [ite_eq_right hw.not_gt, sign_pos this, Int.cast_natCast, SignType.coe_one, one_mul]

theorem sgn_cast (z : ℤ) : (sgn z : ℝ) = SignType.sign (z : ℝ) := by
  unfold sgn
  rcases lt_trichotomy z 0 with h | h | h
  · rw [ite_eq_left h, sign_neg (by exact_mod_cast h)]
    simp
  · subst h
    simp
  · rw [ite_eq_right h.not_gt, ite_eq_left h, sign_pos (by exact_mod_cast h)]
    simp

/-- The parameters of the paper in terms of the exponents of the algorithm. -/
structure Param (X : CalcData R C) (E : Net S ρ) : Prop where
  h_eq : X.h = E.h
  ε_eq : X.ε = (2 ^ E.q)⁻¹
  H_eq : X.H = 2 ^ E.lh
  ticks_eq : X.ticks = 2 ^ E.lT

namespace Param

variable {X : CalcData R C} (hp : Param X E)
include hp

theorem rho_eq : X.ρ = (2 ^ (E.q + 8))⁻¹ := by
  rw [CalcData.ρ, hp.ε_eq, pow_add, mul_inv]
  norm_num [div_eq_mul_inv]

theorem tick_eq : X.tick = (2 ^ (1024 * E.h))⁻¹ := by
  rw [CalcData.tick, CalcData.bigR, CalcData.ell, hp.h_eq, ← pow_mul]
  congr 2
  omega

/-- The unit of the memories is `ρ` times a tick. -/
theorem unit_eq : (2 : ℝ) ^ E.g * X.tick * X.ρ = 1 := by
  rw [hp.tick_eq, hp.rho_eq]
  have : E.g = 1024 * E.h + (E.q + 8) := by unfold Net.g gr; omega
  rw [this, pow_add]
  field_simp

theorem bigR_eq : X.bigR = 2 ^ (256 * E.h) := by
  rw [CalcData.bigR, CalcData.ell, hp.h_eq]

theorem beta_cast (w : ℤ) : (betaI E.h E.g w : ℝ) = 2 ^ E.g * X.β (w / 2 ^ E.g) :=
  betaI_cast X hp.h_eq w

/-- The condition for a save in integers is the condition of Definition 6.14. -/
theorem mustI_iff (hE : NetNum E) {m om : ℤ} {last n : ℕ} (hn : last ≤ n) {μ σ : ℝ}
    (hm : (m : ℝ) = 2 ^ E.g * μ) (hσ : (om : ℝ) = 2 ^ E.g * σ) : mustI E m om last n ↔
    1 / 256 ≤ |μ - σ| ∨ 1 / 256 ≤ ((n : ℝ) - last) * X.tick * (1 + |X.β σ|) := by
  have hg : (0 : ℝ) < 2 ^ E.g := by positivity
  have hh := hE.h_ge
  have h8 : ∀ k : ℕ, 8 ≤ k → (2 : ℝ) ^ (k - 8) = 2 ^ k * (1 / 256) := by
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_add]
    ring
  have hβ : (((betaI E.h E.g om).natAbs : ℕ) : ℝ) = 2 ^ E.g * |X.β σ| := by
    rw [Nat.cast_natAbs, Int.cast_abs, hp.beta_cast, hσ, mul_div_cancel_left₀ _ hg.ne', abs_mul,
      abs_of_pos hg]
  refine or_congr ?_ ?_
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rw [hm, hσ, ← mul_sub, abs_mul, abs_of_pos hg, h8 _ (by unfold Net.g gr; omega)]
    exact mul_le_mul_iff_right₀ hg
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_add, hβ, Nat.cast_sub hn]
    push_cast
    rw [pow_add, h8 _ (by omega : 8 ≤ 1024 * E.h), hp.tick_eq]
    have h1 : (0 : ℝ) < 2 ^ (1024 * E.h) := by positivity
    rw [show ((n : ℝ) - last) * (2 ^ E.g + 2 ^ E.g * |X.β σ|) = (2 ^ E.g * 2 ^ (1024 * E.h)) *
      (((n : ℝ) - last) * (2 ^ (1024 * E.h))⁻¹ * (1 + |X.β σ|)) by field_simp, ← mul_assoc]
    exact mul_le_mul_iff_right₀ (by positivity)

end Param

end CalcProgram

end MinCostFlowRandomizedNearLinear
