module

public import MinCostFlowRandomizedNearLinear.Program.Attempts.Loop
public import MinCostFlowRandomizedNearLinear.Program.Basic

/-!
# What happens before the first attempt

The code that runs before the loop, the state at the start of every attempt, and the registers.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Attempts

open Cslib Cslib.WordRAM

variable {S : Type*}

/-- Write the frontier after the input, prepare the data, compute the number of bits, and write down where
the bits of an attempt start and end. -/
def setupCode {r : ℕ} (fr one ptr base lim nb : Fin r) (cp cb : Code wordOps r) : Code wordOps r :=
  .seq (.op (.const one 1)) (.seq (.op (.load fr ptr)) (.seq (.op (addOp fr fr one))
    (.seq cp (.seq cb (.seq (.op (.copy base fr)) (.op (addOp lim base nb)))))))

/-- What holds at the start of every attempt: the prepared data `s₀` is stored below the cell `c`, and `R`
bits fit above it. -/
structure Ready {r : ℕ} (D : Layout S) (s₀ : S) (R c w : ℕ) (flag one base lim nb : Fin r)
    (srcD : Fin D.words → Fin r) (z : Data r) : Prop where
  bounded : z.Bounded w
  one : z.regs one = 1
  base : z.regs base = c
  lim : z.regs lim = c + R
  flag : z.regs flag = 0
  nb : z.regs nb = R
  holds : D.Holds s₀ (z.regs ∘ srcD) ⟨z.mem, c⟩

/-- Four banks of registers without a common register. -/
theorem exists_registers (k₁ k₂ k₃ k₄ : ℕ) :
    ∃ (r : ℕ) (t₁ : Fin k₁ → Fin r) (t₂ : Fin k₂ → Fin r) (t₃ : Fin k₃ → Fin r) (q : Fin k₄ → Fin r),
      Function.Injective t₁ ∧ Function.Injective t₂ ∧ Function.Injective t₃ ∧ Function.Injective q ∧
      (∀ i j, t₁ i ≠ t₂ j) ∧ (∀ i j, t₁ i ≠ t₃ j) ∧ (∀ i j, t₁ i ≠ q j) ∧ (∀ i j, t₂ i ≠ t₃ j) ∧
      (∀ i j, t₂ i ≠ q j) ∧ ∀ i j, t₃ i ≠ q j := by
  let e := Fintype.equivFin (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄)
  have he : ∀ {x y}, e x = e y → x = y := fun h => e.injective h
  refine ⟨_, fun i => e (.inl i), fun i => e (.inr (.inl i)), fun i => e (.inr (.inr (.inl i))),
    fun i => e (.inr (.inr (.inr i))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h; cases he h; rfl
  · intro i j h; cases he h; rfl
  · intro i j h; cases he h; rfl
  · intro i j h; cases he h; rfl
  all_goals intro i j h; cases he h

end MinCostFlowRandomizedNearLinear.Attempts
