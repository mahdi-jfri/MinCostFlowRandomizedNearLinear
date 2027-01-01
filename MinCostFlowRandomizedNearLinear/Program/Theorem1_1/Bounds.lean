module

public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Numbers

/-!
# The bound on the time of Algorithm 2

The paragraph "It remains to bound `k h^10`" in the proof of Theorem 1.1.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Theorem1_1

open Cslib.WordRAM

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {U C D : ℕ}

/-- "`log^10 ρ = O(ρ)`." -/
theorem logb_pow_le {ρ : ℝ} (hρ : 1 ≤ ρ) : Real.logb 2 ρ ^ 10 ≤ 2 ^ 10 * 3628800 * ρ := by
  have h0 : 0 ≤ Real.log ρ := Real.log_nonneg hρ
  have h1 := Real.pow_div_factorial_le_exp (Real.log ρ) h0 10
  rw [Real.exp_log (by linarith)] at h1
  have h2 : Real.log ρ ^ 10 ≤ 3628800 * ρ := by
    have h3 : ((Nat.factorial 10 : ℕ) : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [h3, div_le_iff₀ (by norm_num)] at h1
    linarith
  have h4 : Real.logb 2 ρ ≤ 2 * Real.log ρ := by
    have h5 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h5.le h0
    linarith
  calc Real.logb 2 ρ ^ 10 ≤ (2 * Real.log ρ) ^ 10 :=
        pow_le_pow_left₀ (Real.logb_nonneg (by norm_num) hρ) h4 10
    _ = 2 ^ 10 * Real.log ρ ^ 10 := by ring
    _ ≤ 2 ^ 10 * (3628800 * ρ) := by gcongr
    _ = _ := by ring

/-- "It remains to bound `k h^10`." With `ρ = max(1, m₀ / k)`, we have `h = O(log B₀ + log ρ)`, and hence
`k h^10 = O(k log^10 B₀ + k log^10 ρ) = O(m₀ log^10 B₀)`. -/
theorem exists_mul_pow_le : ∃ K : ℕ, ∀ (n m U C D : ℕ) (J : FlowInstance (Fin n) (Fin m)), 1 ≤ n →
    J.IsBoundedBy U C D →
    ((J.numArcs * J.logN ^ 10 : ℕ) : ℝ) ≤ K * ((n + m) * lg (n + U + C + D) ^ 10) := by
  refine ⟨2 ^ 9 * (142 ^ 10 * 2 + 2 ^ 10 * 3628800 * 2), fun n m U C D J hn hb => ?_⟩
  set L := lg (n + U + C + D) with hL
  have hL1 : 1 ≤ L := one_le_lg _
  have hk := numArcs_eq J
  have hkm : (J.numArcs : ℝ) ≤ 2 * (n + m) := by
    have := card_groups_le J
    exact_mod_cast (by omega : J.numArcs ≤ 2 * (n + m))
  have hk1 : (1 : ℝ) ≤ J.numArcs := by exact_mod_cast (by omega : 1 ≤ J.numArcs)
  have hk0 : (0 : ℝ) < J.numArcs := by linarith
  have hm1 : (1 : ℝ) ≤ n + m := by exact_mod_cast (by omega : 1 ≤ n + m)
  set ρ : ℝ := max 1 ((n + m) / J.numArcs) with hρ
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ2 : (n + m : ℝ) ≤ ρ * J.numArcs := by
    rw [← div_le_iff₀ hk0]
    exact le_max_right _ _
  have hkρ : J.numArcs * ρ ≤ 2 * (n + m) := by
    rw [hρ, mul_max_of_nonneg _ _ hk0.le, mul_div_cancel₀ _ hk0.ne', mul_one]
    exact max_le hkm (by linarith)
  have hB := logb_le_lg n U C D
  rw [← hL] at hB
  -- `log k = O(log B₀)`
  have hlk : Real.logb 2 J.numArcs ≤ 8 * L := by
    have h1 : (J.numArcs : ℝ) ≤ ((2 + n + U + C + D : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast numArcs_le_pow hb hn
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hk0 h1
    rw [Real.logb_pow] at h2
    push_cast at h2 hB
    linarith
  -- `log m₀ ≤ log ρ + log k`
  have hlm : Real.logb 2 (n + m : ℝ) ≤ Real.logb 2 ρ + Real.logb 2 J.numArcs := by
    rw [← Real.logb_mul (by linarith) hk0.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hρ2
  have hh : (J.logN : ℝ) ≤ 142 * L + Real.logb 2 ρ := by
    have h1 : (J.logN : ℝ) ≤ 130 + Nat.size (2 + n + U + C + D) + Nat.size (n + m) := by
      exact_mod_cast logN_le hb hn
    have h2 := size_le_logb (a := 2 + n + U + C + D) (by omega)
    have h3 := size_le_logb (a := n + m) (by omega)
    have h4 : ((n + m : ℕ) : ℝ) = n + m := by push_cast; rfl
    rw [h4] at h3
    linarith
  have hlρ : 0 ≤ Real.logb 2 ρ := Real.logb_nonneg (by norm_num) hρ1
  have h10 : (J.logN : ℝ) ^ 10 ≤ 2 ^ 9 * ((142 * L) ^ 10 + Real.logb 2 ρ ^ 10) :=
    (pow_le_pow_left₀ (by positivity) hh 10).trans (add_pow_le (by positivity) hlρ 10)
  have hLp : 1 ≤ L ^ 10 := one_le_pow₀ hL1
  have h11 := logb_pow_le hρ1
  push_cast
  calc (J.numArcs : ℝ) * (J.logN : ℝ) ^ 10
      ≤ J.numArcs * (2 ^ 9 * ((142 * L) ^ 10 + 2 ^ 10 * 3628800 * ρ)) := by gcongr; linarith
    _ = 2 ^ 9 * (142 ^ 10 * (J.numArcs * L ^ 10) + 2 ^ 10 * 3628800 * (J.numArcs * ρ)) := by ring
    _ ≤ 2 ^ 9 * (142 ^ 10 * (2 * (n + m) * L ^ 10) +
          2 ^ 10 * 3628800 * (2 * (n + m) * L ^ 10)) := by
        have h12 : (J.numArcs : ℝ) * ρ ≤ 2 * (n + m) * L ^ 10 :=
          hkρ.trans (le_mul_of_one_le_right (by positivity) hLp)
        gcongr
    _ = _ := by ring

/-- The bound on the expected time. -/
theorem exists_time_le : ∃ K : ℕ, ∀ (n m U C D : ℕ) (J : FlowInstance (Fin n) (Fin m)), 1 ≤ n →
    J.IsBoundedBy U C D →
    (((n + m) * Nat.size J.numArcs + J.logN + (J.numArcs * J.logN ^ 10 + m + J.numArcs + J.logN) +
      loopBits J.logN + (2 + 4 * m + n) + 1 : ℕ) : ℝ) ≤
      K * ((n + m) * lg (n + U + C + D) ^ 10) := by
  obtain ⟨K, hK⟩ := exists_mul_pow_le
  refine ⟨(4 + 18 * 8192 * 512 ^ 3 * 16) * K + 17, fun n m U C D J hn hb => ?_⟩
  have h1 := hK n m U C D J hn hb
  set L := lg (n + U + C + D) with hL
  have hL1 : 1 ≤ L := one_le_lg _
  have hLp : 1 ≤ L ^ 10 := one_le_pow₀ hL1
  have hk : 1 ≤ J.numArcs := by rw [numArcs_eq]; omega
  have hh := logN_pos J
  set Q := J.numArcs * J.logN ^ 10 with hQ
  have hpow : J.logN ^ 10 ≤ Q := Nat.le_mul_of_pos_left _ hk
  have h2 : J.logN ≤ Q := (Nat.le_self_pow (by norm_num) _).trans hpow
  have h3 : J.numArcs ≤ Q := Nat.le_mul_of_pos_right _ (by positivity)
  -- "Each attempt uses `O(h⁴)` random bits."
  have h4 : loopBits J.logN ≤ 18 * 8192 * 512 ^ 3 * 16 * Q := by
    refine (loopBits_le _).trans ?_
    have h5 : (J.logN + 1) ^ 4 ≤ 16 * J.logN ^ 4 := by
      calc (J.logN + 1) ^ 4 ≤ (2 * J.logN) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = _ := by ring
    have h6 : J.logN ^ 4 ≤ J.logN ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
    have h7 : (J.logN + 1) ^ 4 ≤ 16 * Q := by omega
    calc _ ≤ 18 * 8192 * 512 ^ 3 * (16 * Q) := Nat.mul_le_mul_left _ h7
      _ = _ := by ring
  -- "Each search takes `O(log B₀)` comparisons."
  have h5 : (Nat.size J.numArcs : ℝ) ≤ 9 * L := by
    have h6 := size_le_logb hk
    have h7 : (J.numArcs : ℝ) ≤ ((2 + n + U + C + D : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast numArcs_le_pow hb hn
    have h8 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hk) h7
    rw [Real.logb_pow] at h8
    have h9 := logb_le_lg n U C D
    rw [← hL] at h9
    push_cast at h8 h9
    linarith
  have h6 : L ≤ L ^ 10 := le_self_pow₀ hL1 (by norm_num)
  have hm : (1 : ℝ) ≤ n + m := by exact_mod_cast (by omega : 1 ≤ n + m)
  set S : ℝ := (n + m) * L ^ 10 with hS
  have h7 : (n + m : ℝ) * Nat.size J.numArcs ≤ 9 * S := by
    calc (n + m : ℝ) * Nat.size J.numArcs ≤ (n + m) * (9 * L ^ 10) := by gcongr; linarith
      _ = _ := by ring
  have h8 : (n + m : ℝ) ≤ S := le_mul_of_one_le_right (by linarith) hLp
  have h9 : (((n + m) * Nat.size J.numArcs + J.logN + (Q + m + J.numArcs + J.logN) +
      loopBits J.logN + (2 + 4 * m + n) + 1 : ℕ) : ℝ) ≤
      (n + m) * Nat.size J.numArcs + (4 + 18 * 8192 * 512 ^ 3 * 16) * Q + 8 * (n + m) := by
    have : (n + m) * Nat.size J.numArcs + J.logN + (Q + m + J.numArcs + J.logN) +
      loopBits J.logN + (2 + 4 * m + n) + 1 ≤
      (n + m) * Nat.size J.numArcs + (4 + 18 * 8192 * 512 ^ 3 * 16) * Q + 8 * (n + m) := by
      rw [Nat.add_mul 4]
      omega
    exact_mod_cast this
  refine h9.trans ?_
  have h10 : (4 + 18 * 8192 * 512 ^ 3 * 16 : ℝ) * Q ≤ (4 + 18 * 8192 * 512 ^ 3 * 16) * (K * S) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  push_cast
  linarith

end Theorem1_1

end MinCostFlowRandomizedNearLinear
