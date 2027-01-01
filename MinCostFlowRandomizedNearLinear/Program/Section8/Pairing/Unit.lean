module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Start

/-!
# The unit of the amounts

The number `2^(64 κ) 2 R` for the program of Lemma 8.15.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

/-- The number of units `2^(-64 κ) / (2 R)` in `1`, where `R = 2^33 κ³ m` for `m` rounds. -/
def Raw.unit (R : Raw) : ℕ := R.κ * R.κ * R.κ * R.rounds * 2 ^ (R.κ * 64 + 34)

theorem unit_lt {R : Raw} (h : Good R) : R.unit < 2 ^ (92 * (R.κ + 1)) := by
  have h1 : R.κ ≤ 2 ^ R.κ := Nat.lt_two_pow_self.le
  calc R.unit ≤ 2 ^ R.κ * 2 ^ R.κ * 2 ^ R.κ * 2 ^ (3 * R.κ) * 2 ^ (R.κ * 64 + 34) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1) h.rounds_le)
    _ = 2 ^ (R.κ + R.κ + R.κ + 3 * R.κ + (R.κ * 64 + 34)) := by simp only [pow_add]
    _ < 2 ^ (92 * (R.κ + 1)) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The program for the unit. -/
theorem unit_log : TreeLog rawL .nat Raw.unit Good Raw.κ := by
  have hκ : TreeLog rawL .nat Raw.κ Good Raw.κ := rκ self
  have h1 : ∀ R : Raw, R.κ < 2 ^ R.κ := fun _ => Nat.lt_two_pow_self
  have s1 : ∀ R : Raw, Small 10 R.κ R.κ := fun R => small_of_lt
    ((h1 R).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have b2 : ∀ R : Raw, R.κ * R.κ ≤ 2 ^ (2 * R.κ) := fun R => by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul (h1 R).le (h1 R).le
  have b3 : ∀ R : Raw, R.κ * R.κ * R.κ ≤ 2 ^ (3 * R.κ) := fun R => by
    rw [show 3 * R.κ = 2 * R.κ + R.κ by ring, pow_add]; exact Nat.mul_le_mul (b2 R) (h1 R).le
  have b4 : ∀ R : Raw, Good R → R.κ * R.κ * R.κ * R.rounds ≤ 2 ^ (6 * R.κ) := fun R hR => by
    rw [show 6 * R.κ = 3 * R.κ + 3 * R.κ by ring, pow_add]; exact Nat.mul_le_mul (b3 R) hR.rounds_le
  have sm : ∀ {a k s : ℕ}, k < 10 → a ≤ 2 ^ (k * s) → Small 10 s a := fun hk h => small_of_lt
    (h.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by
      have := Nat.mul_le_mul_right (n := _) (m := 10) ‹ℕ› hk.le; omega)))
  have c : ∀ {k : ℕ} (s : ℕ), k < 2 ^ 10 → Small 10 s k := fun s h => small_of_lt
    (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have m4 := mul 10 (mul 10 (mul 10 hκ hκ (fun R _ => s1 R) fun R _ => s1 R) hκ
    (fun R _ => sm (by norm_num) (b2 R)) fun R _ => s1 R) (rRounds self)
    (fun R _ => sm (by norm_num) (b3 R)) fun R hR => sm (by norm_num) hR.rounds_le
  have e : TreeLog rawL .nat (fun R => R.κ * 64 + 34) Good Raw.κ :=
    add 20 (mul 10 hκ (const 64) (fun R _ => s1 R) fun R _ => c _ (by norm_num)) (const 34)
      (fun R _ => small_of_lt (by
        calc R.κ * 64 < 2 ^ R.κ * 2 ^ 6 := Nat.mul_lt_mul_of_pos_right (h1 R) (by norm_num)
          _ = 2 ^ (R.κ + 6) := (pow_add _ _ _).symm
          _ ≤ 2 ^ (20 * (R.κ + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)))
      fun R _ => small_of_lt ((by norm_num : 34 < 2 ^ 6).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  change TreeLog rawL .nat (fun R : Raw => R.κ * R.κ * R.κ * R.rounds * 2 ^ (R.κ * 64 + 34)) Good Raw.κ
  exact shift 70 m4 e (fun R hR => small_of_lt ((b4 R hR).trans_lt
    (Nat.pow_lt_pow_right (by norm_num) (by omega)))) fun R _ => by omega

end PairProgram

end MinCostFlowRandomizedNearLinear
