module

public import Mathlib.Data.Nat.Size
public import MinCostFlowRandomizedNearLinear.Program.Arithmetic.Integers
public import MinCostFlowRandomizedNearLinear.Program.Arithmetic.Loops
public import MinCostFlowRandomizedNearLinear.Program.Rules

/-!
# Arithmetic

Section 3.3 of the paper: a sum, a comparison or a shift of numbers with `O(h)` bits takes `O(1)` word
operations. "Multiplication and long division by the schoolbook method use `O(h)` shifts and additions, so
they take `O(h)` word operations." The number of binary digits of `a` is `Nat.size a`. Words are taken
long enough for every number that occurs, so every number is one word.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib.WordRAM

/-- The number of bits of two natural numbers. -/
def bits₂ (x : ℕ × ℕ) : ℕ := Nat.size x.1 + Nat.size x.2

/-- The number of bits of two integers. -/
def intBits₂ (x : ℤ × ℤ) : ℕ := Nat.size x.1.natAbs + Nat.size x.2.natAbs

/-! ## Natural numbers -/

theorem computes_add : Computes (.prod .nat .nat) .nat (fun x : ℕ × ℕ => x.1 + x.2) (fun _ => True)
    bits₂ (fun _ => 0) :=
  Arith.computes_add'

theorem computes_sub : Computes (.prod .nat .nat) .nat (fun x : ℕ × ℕ => x.1 - x.2) (fun _ => True)
    bits₂ (fun _ => 0) :=
  Arith.computes_sub'

theorem computes_shiftLeft : Computes (.prod .nat .nat) .nat (fun x : ℕ × ℕ => x.1 * 2 ^ x.2)
    (fun _ => True) (fun x => Nat.size x.1 + x.2) (fun _ => 0) :=
  Arith.computes_shiftLeft'

theorem computes_shiftRight : Computes (.prod .nat .nat) .nat (fun x : ℕ × ℕ => x.1 / 2 ^ x.2)
    (fun _ => True) bits₂ (fun _ => 0) :=
  Arith.computes_shiftRight'

theorem computes_lt : Computes (.prod .nat .nat) .bool (fun x : ℕ × ℕ => decide (x.1 < x.2))
    (fun _ => True) bits₂ (fun _ => 0) :=
  Arith.computes_lt'

theorem computes_eq : Computes (.prod .nat .nat) .bool (fun x : ℕ × ℕ => decide (x.1 = x.2))
    (fun _ => True) bits₂ (fun _ => 0) :=
  Arith.computes_eq'

/-- Multiplication by the schoolbook method. -/
theorem computes_mul : Computes (.prod .nat .nat) .nat (fun x : ℕ × ℕ => x.1 * x.2) (fun _ => True)
    bits₂ (fun x => Nat.size x.2) :=
  Arith.computes_mul'

/-- Long division by the schoolbook method: quotient and remainder. -/
theorem computes_divMod : Computes (.prod .nat .nat) (.prod .nat .nat)
    (fun x : ℕ × ℕ => (x.1 / x.2, x.1 % x.2)) (fun x => 0 < x.2) bits₂ (fun x => Nat.size x.1) :=
  Arith.computes_divMod'

/-- The number of binary digits. -/
theorem computes_size : Computes .nat .nat Nat.size (fun _ => True) Nat.size Nat.size :=
  Arith.computes_size'

/-! ## Integers -/

theorem computes_ofNat : Computes .nat .int (fun a => (a : ℤ)) (fun _ => True) Nat.size
    (fun _ => 0) :=
  Arith.computes_ofNat'

theorem computes_natAbs : Computes .int .nat Int.natAbs (fun _ => True)
    (fun z => Nat.size z.natAbs) (fun _ => 0) :=
  Arith.computes_natAbs'

theorem computes_isNeg : Computes .int .bool (fun z => decide (z < 0)) (fun _ => True)
    (fun z => Nat.size z.natAbs) (fun _ => 0) :=
  Arith.computes_isNeg'

theorem computes_neg : Computes .int .int (fun z => -z) (fun _ => True)
    (fun z => Nat.size z.natAbs) (fun _ => 0) :=
  Arith.computes_neg'

theorem computes_int_add : Computes (.prod .int .int) .int (fun x : ℤ × ℤ => x.1 + x.2) (fun _ => True)
    intBits₂ (fun _ => 0) :=
  Arith.computes_int_add'

theorem computes_int_sub : Computes (.prod .int .int) .int (fun x : ℤ × ℤ => x.1 - x.2) (fun _ => True)
    intBits₂ (fun _ => 0) :=
  Arith.computes_int_sub'

theorem computes_int_lt : Computes (.prod .int .int) .bool (fun x : ℤ × ℤ => decide (x.1 < x.2))
    (fun _ => True) intBits₂ (fun _ => 0) :=
  Arith.computes_int_lt'

theorem computes_int_mul : Computes (.prod .int .int) .int (fun x : ℤ × ℤ => x.1 * x.2) (fun _ => True)
    intBits₂ (fun x => Nat.size x.2.natAbs) :=
  Arith.computes_int_mul'

/-- Multiplication by a power of two is a shift. -/
theorem computes_int_shiftLeft : Computes (.prod .int .nat) .int (fun x : ℤ × ℕ => x.1 * 2 ^ x.2)
    (fun _ => True) (fun x => Nat.size x.1.natAbs + x.2) (fun _ => 0) :=
  Arith.computes_int_shiftLeft'

/-- Division by a power of two, rounded down. -/
theorem computes_int_shiftRight : Computes (.prod .int .nat) .int (fun x : ℤ × ℕ => x.1 / 2 ^ x.2)
    (fun _ => True) (fun x => Nat.size x.1.natAbs + x.2) (fun _ => 0) :=
  Arith.computes_int_shiftRight'

/-- Division by a positive number, rounded down. -/
theorem computes_int_div : Computes (.prod .int .nat) .int (fun x : ℤ × ℕ => x.1 / (x.2 : ℤ))
    (fun x => 0 < x.2) (fun x => Nat.size x.1.natAbs + Nat.size x.2)
    (fun x => Nat.size x.1.natAbs) :=
  Arith.computes_int_div'

end MinCostFlowRandomizedNearLinear
