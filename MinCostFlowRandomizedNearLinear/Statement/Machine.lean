module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Randomized.Expected

/-!
# The machine

The machine is the randomized word RAM of cslib-frontier (`Cslib.WordRAM`). Section 3.3 of the
paper fixes its operations:

> We use a sequential word RAM. […] Additions, comparisons, shifts, and reads and writes of a word
> take constant time. Numbers that need several words are charged for every word. A random bit is
> uniform on `{0,1}` and costs one unit. […] Multiplication and long division by the schoolbook
> method use `O(h)` shifts and additions, so they take `O(h)` word operations.

This file adds the three things that the library does not have in this form:

* `wordOps`: the word operations of the paper. The standard basis of the library also has
  multiplication, division, remainder, bitwise operations and the word size as single
  instructions. The paper has none of them, so we leave them out. Comparisons, constants, copies,
  reads and writes belong to the machine and not to the basis. Every instruction costs one step.
* `DrawsOnlyBits`: the library's instruction `rand` draws a uniform number from `{0, …, a}` for a
  number `a` in a register. The paper's machine draws single bits. So we ask that `a = 1` whenever
  a program draws.
* `expectedBits`: the expected number of random bits. The library has the expected running time
  (`Cslib.WordRAM.expectedTime`), but it bounds random numbers only in the worst case.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM

open scoped ENNReal

/-- The word operations of Section 3.3: addition, subtraction and the two shifts, with their
meaning in the standard basis of cslib-frontier. The section does not name subtraction. It is the
addition of signed numbers, which the paper uses throughout. An operation whose result does not fit
in a word faults. Subtraction stops at zero. -/
def wordOps : Basis :=
  Basis.standard.restrict
    (· ∈ [StandardOp.bin .add, .bin .sub, .bin .shiftLeft, .bin .shiftRight])

variable {B : Basis} {r : ℕ}

/-- The configuration has halted with the output `out`, in the convention of
`Cslib.WordRAM.ExecutesList`: `halt` returned an address `v`, cell `v` holds the length of `out`,
the cells after it hold `out`, and the last of these addresses is a word. -/
def HaltedWith (w : ℕ) (out : List ℕ) : RandCfg r → Prop
  | .halted v d => outputList d.mem v = out ∧ Fits w (v + out.length)
  | _ => False

/-- The next instruction of `P` in the state `s` draws a random number from `{0, …, a}`. -/
def Draws (P : Program B r) (s : State r) (a : ℕ) : Prop :=
  ∃ dst src, P[s.pc]? = some (.rand dst src) ∧ s.data.regs src = a

/-- Every random number that `P` draws, in any run from the state `s` at word size `w`, is a bit:
it is uniform on `{0, 1}`. -/
def DrawsOnlyBits (w : ℕ) (P : Program B r) (s : State r) : Prop :=
  ∀ t s' a, .running s' ∈ (evalRand w P t s).support → Draws P s' a → a = 1

/-- The expected number of random numbers that `P` draws in a run from the state `s` at word size
`w`: the sum over all times `t` of the probability that step `t` draws one. Under `DrawsOnlyBits`
this is the expected number of random bits. It has the form of `Cslib.WordRAM.expectedTime`, which
is the sum over all times `t` of the probability that the run has not stopped before step `t`. -/
noncomputable def expectedBits (w : ℕ) (P : Program B r) (s : State r) : ℝ≥0∞ :=
  ∑' t : ℕ, (evalRand w P t s).toOuterMeasure {cfg | ∃ s' a, cfg = .running s' ∧ Draws P s' a}

end MinCostFlowRandomizedNearLinear
