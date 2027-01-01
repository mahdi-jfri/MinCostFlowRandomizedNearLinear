module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import MinCostFlowRandomizedNearLinear.Paper.Section5Defs

/-!
# The edge scale

Helpers for Section 5: the bounds on `a = 1 / up (1 + [s]₊)` in Lemma 5.8(a) that need no
hypothesis, and `Q ≥ 1`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma5_8

/-- `x ≤ up x` for `x > 0`. -/
theorem le_up_of_pos {x : ℝ} (hx : 0 < x) : x ≤ up x := by
  rw [up, ite_eq_right (not_le.2 hx)]
  exact_mod_cast Int.self_le_zpow_clog (b := 2) (by norm_num) x

/-- `up x < 2 x` for `x > 0`. -/
theorem up_lt_two_mul {x : ℝ} (hx : 0 < x) : up x < 2 * x := by
  rw [up, ite_eq_right (not_le.2 hx)]
  have h : ((2 : ℕ) : ℝ) ^ (Int.clog 2 x - 1) < x :=
    Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) hx
  rw [zpow_sub_one₀ (by norm_num)] at h
  push_cast at h
  linarith

theorem one_add_posPart_pos (s : ℝ) : 0 < 1 + s⁺ := by
  have := posPart_nonneg s
  linarith

/-- One of `[s]₊` and `[-s]₊` is zero. -/
theorem posPart_mul_negPart_eq_zero (s : ℝ) : s⁺ * s⁻ = 0 := by
  rcases le_total s 0 with hs | hs
  · rw [posPart_of_nonpos hs, zero_mul]
  · rw [negPart_of_nonneg hs, mul_zero]

theorem edgeScale_pos (s : ℝ) : 0 < edgeScale s :=
  one_div_pos.2 ((one_add_posPart_pos s).trans_le (le_up_of_pos (one_add_posPart_pos s)))

/-- `a ≤ 1 / (1 + [s]₊)`. -/
theorem edgeScale_le (s : ℝ) : edgeScale s ≤ 1 / (1 + s⁺) :=
  one_div_le_one_div_of_le (one_add_posPart_pos s) (le_up_of_pos (one_add_posPart_pos s))

theorem edgeScale_le_one (s : ℝ) : edgeScale s ≤ 1 := by
  refine (edgeScale_le s).trans ?_
  rw [div_le_one (one_add_posPart_pos s)]
  linarith [posPart_nonneg s]

/-- `1 / a ≤ 2 (1 + [s]₊)`. -/
theorem one_div_edgeScale_le (s : ℝ) : 1 / edgeScale s ≤ 2 * (1 + s⁺) := by
  rw [edgeScale, one_div_one_div]
  exact (up_lt_two_mul (one_add_posPart_pos s)).le

/-- `1 / (1 + [s]₊) ≤ F(s)`. -/
theorem one_div_le_errorF (s : ℝ) : 1 / (1 + s⁺) ≤ errorF s := by
  rw [errorF]
  linarith [negPart_nonneg s]

theorem one_le_bigQ (h : ℕ) : (1 : ℝ) ≤ bigQ h := by
  have : 1 ≤ bigQ h := Nat.one_le_pow _ _ (by norm_num)
  exact_mod_cast this

end MinCostFlowRandomizedNearLinear.Lemma5_8
