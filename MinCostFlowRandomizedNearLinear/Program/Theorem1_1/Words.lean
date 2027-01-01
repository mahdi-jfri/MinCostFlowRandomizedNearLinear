module

public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Numbers

/-!
# Random bits and words of Algorithm 2

The bounds on the number of random bits and on the word size in the proof of Theorem 1.1.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Theorem1_1

open Cslib.WordRAM

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {U C D : ℕ}

/-- "`h = O(log (2 + n + m + U₀ + C₀ + D₀))`." -/
theorem logN_le_lg (hb : J.IsBoundedBy U C D) (hn : 1 ≤ n) :
    (J.logN : ℝ) ≤ 134 * lg (2 + n + m + U + C + D) := by
  have h1 : (J.logN : ℝ) ≤ 130 + Nat.size (2 + n + U + C + D) + Nat.size (n + m) := by
    exact_mod_cast logN_le hb hn
  have h2 : ∀ a : ℕ, 1 ≤ a → a ≤ 2 + n + m + U + C + D →
      (Nat.size a : ℝ) ≤ 1 + lg (2 + n + m + U + C + D) := fun a ha h => by
    refine (size_le_logb ha).trans (add_le_add le_rfl ?_)
    refine Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast ha) (le_max_of_le_right ?_)
    exact_mod_cast h
  have h3 := h2 (2 + n + U + C + D) (by omega) (by omega)
  have h4 := h2 (n + m) (by omega) (by omega)
  have h5 := one_le_lg (2 + n + m + U + C + D : ℝ)
  linarith

/-- The bound on the number of random bits. -/
theorem loopBits_le_lg (hb : J.IsBoundedBy U C D) (hn : 1 ≤ n) {h : ℕ} (hh : h ≤ J.logN) :
    (loopBits h : ℝ) ≤ (18 * 8192 * 512 ^ 3 * 135 ^ 4 : ℕ) * lg (2 + n + m + U + C + D) ^ 4 := by
  have h1 := logN_le_lg hb hn
  have h2 := one_le_lg (2 + n + m + U + C + D : ℝ)
  set L := lg (2 + n + m + U + C + D : ℝ) with hL
  have h3 : ((h : ℝ) + 1) ≤ 135 * L := by
    have : (h : ℝ) ≤ J.logN := by exact_mod_cast hh
    linarith
  calc (loopBits h : ℝ) ≤ 18 * 8192 * 512 ^ 3 * ((h : ℝ) + 1) ^ 4 := by exact_mod_cast loopBits_le h
    _ ≤ 18 * 8192 * 512 ^ 3 * (135 * L) ^ 4 := by gcongr
    _ = _ := by push_cast; ring

/-! ## The word size -/

/-- The numbers of the algorithm have `O(log B₁)` bits. -/
theorem size_le_log (hb : J.IsBoundedBy U C D) (hn : 1 ≤ n) :
    J.logN + Nat.size m + 1 ≤ 134 * (Nat.log 2 (2 + n + m + U + C + D) + 1) := by
  have h1 := logN_le hb hn
  have h2 : ∀ a ≤ 2 + n + m + U + C + D, Nat.size a ≤ Nat.log 2 (2 + n + m + U + C + D) + 1 :=
    fun a ha => Nat.size_le.mpr (ha.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) _))
  have h3 := h2 (2 + n + U + C + D) (by omega)
  have h4 := h2 (n + m) (by omega)
  have h5 := h2 m (by omega)
  omega

/-- The bound of Theorem 1.1 on the time is polynomial in `B₁`. -/
theorem timeBound_le (n m U C D : ℕ) :
    ((n : ℝ) + m) * lg (n + U + C + D) ^ 10 ≤
      ((2 ^ 10 * (2 + n + m + U + C + D) ^ 11 : ℕ) : ℝ) := by
  set B : ℝ := ((2 + n + m + U + C + D : ℕ) : ℝ) with hB
  have e : B = 2 + n + m + U + C + D := by rw [hB]; push_cast; ring
  have hn : (0 : ℝ) ≤ n := by positivity
  have hm : (0 : ℝ) ≤ m := by positivity
  have hU : (0 : ℝ) ≤ U := by positivity
  have hC : (0 : ℝ) ≤ C := by positivity
  have hD : (0 : ℝ) ≤ D := by positivity
  have h1 : lg (n + U + C + D) ≤ 2 * B := by
    have h2 : max 2 ((n : ℝ) + U + C + D) ≤ B := max_le (by linarith) (by linarith)
    have h3 : (0 : ℝ) < max 2 ((n : ℝ) + U + C + D) := by positivity
    have h4 := Real.log_le_sub_one_of_pos h3
    have h5 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [lg, Real.logb, div_le_iff₀ (by linarith)]
    have h6 : 2 * B * (1 / 2) ≤ 2 * B * Real.log 2 :=
      mul_le_mul_of_nonneg_left h5.le (by linarith)
    linarith
  have h0 : 0 ≤ lg (n + U + C + D) := zero_le_one.trans (one_le_lg _)
  calc ((n : ℝ) + m) * lg (n + U + C + D) ^ 10 ≤ B * (2 * B) ^ 10 := by
        gcongr
        linarith
    _ = 2 ^ 10 * B ^ 11 := by ring
    _ = _ := by rw [hB, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- A polynomial in `B` fits in a word of `O(log B)` bits. -/
theorem mul_pow_lt {a d B w : ℕ} (hB : 1 ≤ B) (hw : logWidth (a + d) B ≤ w) : a * B ^ d < 2 ^ w := by
  have h1 : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
  have h2 : a < 2 ^ (a * (Nat.log 2 B + 1)) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega)))
  calc a * B ^ d < 2 ^ (a * (Nat.log 2 B + 1)) * B ^ d :=
        Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ ≤ 2 ^ (a * (Nat.log 2 B + 1)) * (2 ^ (Nat.log 2 B + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1.le d)
    _ = 2 ^ logWidth (a + d) B := by rw [← pow_mul, ← pow_add, logWidth]; ring_nf
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw

end Theorem1_1

end MinCostFlowRandomizedNearLinear
