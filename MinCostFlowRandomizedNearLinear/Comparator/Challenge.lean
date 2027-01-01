module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.PFunctor.Univariate.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Minimum-cost flow in near-linear time: the statement to be proved

This file states Theorem 1.1 of M. Hajiaghayi and M. JafariRaviz, *A Simpler Randomized Near-Linear
Time Algorithm for Minimum-Cost Flow*, with `sorry` for its proof. It imports only Mathlib and has
three parts:

1. The definitions of other libraries that the statement uses: directed multigraphs, probabilistic
   programs and the randomized word RAM. They are exact copies, with the same names but without
   their attributes, and each group names its source. All are released under the Apache 2.0 license.
2. The definitions of the statement, from `MinCostFlowRandomizedNearLinear/Statement/`: the
   minimum-cost flow problem with its certificates, the input and the output, the machine, and the
   statement. The comment before `lg` explains how the statement reads the words of the paper.
3. The theorem.

`tools/check_challenge.lean` checks that the copies are the definitions of the libraries.
-/

/-! ## Definitions of other libraries -/

@[expose] public section

-- From `PaperLib/Combinatorics/MatrixTree/Directed.lean` of google-deepmind/formal-papers.
-- Copyright (c) 2026 The PaperLib contributors. All rights reserved.
/-- A directed multigraph (quiver) on vertex type `V` and edge type `E`, specified by source and
target maps `src, tgt : E → V`. -/
structure DirectedMultigraph (V E : Type*) where
  /-- Source vertex of a directed edge. -/
  src : E → V
  /-- Target vertex of a directed edge. -/
  tgt : E → V

-- From `Cslib/Computability/Circuit/Signature.lean` of leanprover/cslib.
-- Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
-- Authors: Samuel Schlesinger
namespace Cslib.Circuits

universe v

/-- A collection of operation symbols, each with a fixed finite arity. -/
structure Signature where
  /-- The operation symbols of the signature. -/
  Op : Type v
  /-- The number of arguments taken by each operation symbol. -/
  Arity : Op → Nat

end Cslib.Circuits

-- From `Cslib/Probability/PMF.lean` of leanprover/cslib.
-- Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
-- Authors: Josha Dekker, Devon Tuma, Kexing Ying, Samuel Schlesinger
namespace Cslib.Probability.PMF

open ENNReal
universe u v
variable {α : Type u} {β : Type v}

/-- Uniform probability mass function on a nonempty finite set. -/
noncomputable def uniformOfFinset (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun a => if a ∈ s then s.card⁻¹ else 0) s ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ≥0∞) ≠ 0 := by
      simpa only [Ne, Nat.cast_eq_zero, Finset.card_eq_zero] using
        Finset.nonempty_iff_ne_empty.1 hs
    exact ENNReal.mul_inv_cancel this <| ENNReal.natCast_ne_top s.card
  · exact fun x hx => by simp only [hx, ite_false]

/-- Uniform probability mass function on a nonempty finite type. -/
noncomputable def uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformOfFinset Finset.univ Finset.univ_nonempty

end Cslib.Probability.PMF

-- From `Cslib/Foundations/Data/PFunctor/Free.lean` of leanprover/cslib.
-- Copyright (c) 2026 Quang Dao. All rights reserved.
-- Authors: Quang Dao
namespace PFunctor

universe u v uA uB

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The free monad on a polynomial functor.
This extends `WType` with an extra `pure` constructor. -/
inductive FreeM (P : PFunctor.{uA, uB}) : Type v → Type (max uA uB v)
  /-- A leaf node wrapping a pure value. -/
  | protected pure {α} (a : α) : P.FreeM α
  /-- Invoke the operation `a : P.A` with continuation `cont : P.B a → P.FreeM α`. -/
  | liftBind {α} (a : P.A) (cont : P.B a → P.FreeM α) : P.FreeM α
deriving Inhabited

end PFunctor

namespace PFunctor.FreeM

universe u v uA uB
variable {P : PFunctor.{uA, uB}} {α β γ : Type*}

instance : Pure (P.FreeM) where pure := .pure

/-- Lift a shape of the base polynomial functor into the free monad. -/
def lift (a : P.A) : P.FreeM (P.B a) := FreeM.liftBind a pure

/-- Bind operation for the `FreeM` monad.

The builtin `>>=` notation should be preferred when `α` and `β` are in the same universe. -/
protected def bind : P.FreeM α → (α → P.FreeM β) → P.FreeM β
  | FreeM.pure a, f => f a
  | FreeM.liftBind a cont, f => FreeM.liftBind a (fun u ↦ FreeM.bind (cont u) f)

instance : Bind (P.FreeM) where bind := .bind

end PFunctor.FreeM

-- From `Cslib/Foundations/Data/PFunctor/Free/Fold.lean` of leanprover/cslib.
-- Copyright (c) 2026 PolyFun Contributors. All rights reserved.
-- Authors: Devon Tuma, Quang Dao
namespace PFunctor.FreeM

universe v uA uB
variable {P : PFunctor.{uA, uB}} {α β γ : Type*}

/-- Fold a free polynomial tree into an algebra of its signature. -/
def foldFreeM (onValue : α → β) (onEffect : (a : P.A) → (P.B a → β) → β) : P.FreeM α → β
  | .pure a => onValue a
  | .liftBind a cont => onEffect a fun b => foldFreeM onValue onEffect (cont b)

end PFunctor.FreeM

-- From `CslibFrontier/Languages/Probabilistic/Basic.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
-- Authors: Samuel Schlesinger, Devon Tuma
namespace Cslib

open Probability
universe u u' v v' w w' x

/-- An oracle specification: the response type of each query in `ι`. -/
abbrev OracleSpec (ι : Type u) := ι → Type v

/-- Terminating programs with typed oracle calls described by `spec`.

The result universe is independent of the query and response universes. -/
abbrev OracleComp {ι : Type u} (spec : OracleSpec.{u, v} ι) (α : Type w) :=
  (PFunctor.mk ι spec).FreeM α

end Cslib

namespace Cslib.OracleComp

universe u u' v v' w w' x
variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-- Make one oracle call. Later queries may depend on the answer. -/
def query (q : ι) : OracleComp spec (spec q) := PFunctor.FreeM.lift (P := ⟨ι, spec⟩) q

/-- The output distribution of `program` when each call `q` is answered by an independent sample
of `oracle q`. Unlike generic monadic interpretation, PMF bind relates different carrier
universes, so the result universe is independent of the response universe. -/
noncomputable def evalWith {α : Type w} (oracle : (q : ι) → PMF (spec q))
    (program : OracleComp spec α) : PMF α :=
  PFunctor.FreeM.foldFreeM PMF.pure (fun q cont => (oracle q).bind cont) program

end Cslib.OracleComp

-- From `CslibFrontier/Languages/Probabilistic/Semantics.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
-- Authors: Samuel Schlesinger
namespace Cslib.OracleComp

universe u u' u₁ u₂ v v' w w' s
variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type w} {β : Type w'}

/-- The results of `program` when each call `q` may be answered by any element of `possible q`:
the results at the leaves of its tree of calls reached along such answers. -/
def supportWith (possible : (q : ι) → Set (spec q)) : OracleComp spec α → Set α
  | .pure a => {a}
  | .liftBind q cont => ⋃ a ∈ possible q, supportWith possible (cont a)

/-- The results of `program` for any replies to its calls: the results at the leaves of its tree
of calls. It is `supportWith` with every reply possible, and the rules of `supportWith` apply. -/
abbrev support (program : OracleComp spec α) : Set α :=
  supportWith (fun _ => Set.univ) program

end Cslib.OracleComp

-- From `CslibFrontier/Languages/Probabilistic/Basic.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
-- Authors: Samuel Schlesinger, Devon Tuma
namespace Cslib

open Probability
universe u u' v v' w w' x

/-- The uniform sampling interface: the query `n` is answered by a uniform element of
`Fin (n + 1)`. -/
abbrev unifSpec : OracleSpec ℕ := fun n => Fin (n + 1)

/-- Probabilistic programs whose only randomness is uniform choice from a finite range. -/
abbrev ProbComp (α : Type w) := OracleComp unifSpec α

end Cslib

namespace Cslib.ProbComp

open Probability
universe u u' v v' w w' x
variable {α : Type w} {β : Type w'}

/-- Draw a uniform element of `Fin (n + 1)`. -/
def unifFin (n : ℕ) : ProbComp (Fin (n + 1)) := OracleComp.query (spec := unifSpec) n

/-- The oracle answering each query uniformly. -/
noncomputable def unifOracle (n : ℕ) : PMF (Fin (n + 1)) := PMF.uniformOfFintype (Fin (n + 1))

/-- The distribution denoted by a closed probabilistic program. -/
noncomputable def eval (program : ProbComp α) : PMF α :=
  OracleComp.evalWith unifOracle program

end Cslib.ProbComp

-- From `CslibFrontier/Computability/WordRAM/Basis.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 lean-trominoes contributors, Samuel Schlesinger. All rights reserved.
-- Authors: Erik Demaine, Samuel Schlesinger
namespace Cslib.WordRAM

open Cslib.Circuits
-- The source file does not import this instance, so `2 ^ w` there is the power of core Lean.
attribute [-instance] Monoid.toNPow

/-- A basis of word operations: a signature of operation symbols, the value of each operation at
each word size, `none` where it is undefined, and the operations that may read the word size. An
operation that does not read the word size keeps each value that fits a word at every larger word
size. Whether a value fits a word is checked by the machine, not by the basis. -/
structure Basis extends Signature.{0} where
  /-- Operation symbols have decidable equality, so that programs do. -/
  [decEq : DecidableEq Op]
  /-- The operations exempt from word-size monotonicity (`interp_mono_of_not_readsWidth`), such as
  one that returns the word size. -/
  ReadsWidth : Op → Prop
  /-- Whether an operation reads the word size is decidable. -/
  [decReadsWidth : DecidablePred ReadsWidth]
  /-- The value of every operation at word size `w`, or `none` if it is undefined. -/
  interp : ℕ → (f : Op) → (Fin (Arity f) → ℕ) → Option ℕ
  /-- An operation that does not read the word size keeps each value that fits a word at every
  larger word size. -/
  interp_mono_of_not_readsWidth (f : Op) (hf : ¬ReadsWidth f) {w w' : ℕ} (hw : w ≤ w')
    {args : Fin (Arity f) → ℕ} {v : ℕ} (h : interp w f args = some v) (hv : v < 2 ^ w) :
    interp w' f args = some v

attribute [instance] Basis.decEq Basis.decReadsWidth

/-- The binary operations of the word RAM. -/
inductive BinOp where
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Division, rounding down. -/
  | div
  /-- Remainder. -/
  | mod
  /-- Bitwise and. -/
  | and
  /-- Bitwise or. -/
  | or
  /-- Bitwise exclusive or. -/
  | xor
  /-- Shift left: `x <<< y = x * 2 ^ y`. -/
  | shiftLeft
  /-- Shift right: `x >>> y = x / 2 ^ y`. -/
  | shiftRight
  deriving DecidableEq, Repr

/-- The value of a binary operation on natural numbers. Subtraction is truncated, and division
and remainder by zero follow Lean's conventions `x / 0 = 0` and `x % 0 = x`. Whether the value
fits a word is checked by the instruction that writes it. -/
def BinOp.eval : BinOp → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shiftLeft, x, y => x <<< y
  | .shiftRight, x, y => x >>> y

/-- The operations of the standard basis: the binary operations, and reading the word size. -/
inductive StandardOp where
  /-- A binary operation. -/
  | bin (f : BinOp)
  /-- The word size, an operation without arguments. -/
  | width
  deriving DecidableEq, Repr

/-- The number of arguments of a standard operation. -/
def StandardOp.arity : StandardOp → ℕ
  | .bin _ => 2
  | .width => 0

/-- The value of a standard operation at word size `w`. -/
def StandardOp.eval (w : ℕ) : (f : StandardOp) → (Fin f.arity → ℕ) → Option ℕ
  | .bin f, x => some (f.eval (x (0 : Fin 2)) (x (1 : Fin 2)))
  | .width, _ => some w

/-- The standard word-RAM basis: addition, subtraction, multiplication, bitwise operations and
shifts as in [Hagerup][Hagerup1998], together with division and remainder, and the word size, which
word-RAM algorithms may read [Fredman and Willard][FredmanWillard1993]. Only the word size reads
the word size. -/
abbrev Basis.standard : Basis where
  Op := StandardOp
  Arity := StandardOp.arity
  ReadsWidth f := f = .width
  interp := StandardOp.eval
  interp_mono_of_not_readsWidth f hf {_ _} _ {_ _} h _ := by
    cases f with
    | bin => exact h
    | width => exact absurd rfl hf

/-- The sub-basis of `B` consisting of the operations satisfying `P`. -/
def Basis.restrict (B : Basis) (P : B.Op → Prop) : Basis where
  Op := Subtype P
  Arity f := B.Arity f.1
  ReadsWidth f := B.ReadsWidth f.1
  interp w f := B.interp w f.1
  interp_mono_of_not_readsWidth f hf := B.interp_mono_of_not_readsWidth f.1 hf

end Cslib.WordRAM

-- From `CslibFrontier/Computability/WordRAM/Defs.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 lean-trominoes contributors, Samuel Schlesinger. All rights reserved.
-- Authors: Erik Demaine, Samuel Schlesinger
namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-- A number fits a `w`-bit word if it is below `2 ^ w`. -/
def Fits (w v : ℕ) : Prop := v < 2 ^ w

/-- Decidability of `Fits w v`. -/
instance (w v : ℕ) : Decidable (Fits w v) := inferInstanceAs (Decidable (v < 2 ^ w))

/-- The conditions on which a program branches: equality and unsigned comparison of two
registers. -/
inductive Cond (r : ℕ) where
  /-- Registers `i` and `j` hold equal words. -/
  | eq (i j : Fin r)
  /-- Register `i` holds a smaller word than register `j`. -/
  | lt (i j : Fin r)
  deriving DecidableEq, Repr

/-- The data instructions over the basis `B`. Registers are named in the instruction; memory is
addressed through the contents of a register. -/
inductive Op (B : Basis) (r : ℕ) where
  /-- `const d v` sets register `d` to the constant `v`. -/
  | const (d : Fin r) (v : ℕ)
  /-- `copy d s` sets register `d` to the contents of register `s`. -/
  | copy (d s : Fin r)
  /-- `alu f d args` sets register `d` to the operation `f` of the basis applied to the
  registers `args`. -/
  | alu (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r)
  /-- `load d a` sets register `d` to the memory cell whose address is in register `a`. -/
  | load (d a : Fin r)
  /-- `store a s` sets the memory cell whose address is in register `a` to register `s`. -/
  | store (a s : Fin r)
  deriving DecidableEq

/-- Instructions over the basis `B`: data instructions, jumps, conditional branches, halting, and
random sampling. Jump and branch targets are instruction indices. -/
inductive Instr (B : Basis) (r : ℕ) where
  /-- Execute a data instruction and proceed to the next instruction. -/
  | op (o : Op B r)
  /-- Proceed to instruction `t`. -/
  | jump (t : ℕ)
  /-- Proceed to instruction `t` if `c` holds, and to the next instruction otherwise. -/
  | branch (c : Cond r) (t : ℕ)
  /-- Halt with the contents of register `i` as output. -/
  | halt (i : Fin r)
  /-- Sample uniformly from `[0, regs src]` into register `dst` under randomized execution;
  faults under deterministic `step`. -/
  | rand (dst src : Fin r)
  deriving DecidableEq

/-- A program over the basis `B` and `r` registers is a list of instructions, indexed by the
program counter. -/
abbrev Program (B : Basis) (r : ℕ) := List (Instr B r)

/-- The data of a machine: register contents and memory. -/
structure Data (r : ℕ) where
  /-- The contents of the registers. -/
  regs : Fin r → ℕ
  /-- The contents of memory, by address. -/
  mem : ℕ → ℕ

end Cslib.WordRAM

namespace Cslib.WordRAM.Data

variable {B : Basis} {r : ℕ}

/-- Set register `i` to `v`. -/
def set (x : Data r) (i : Fin r) (v : ℕ) : Data r := ⟨Function.update x.regs i v, x.mem⟩

/-- Set the memory cell at address `a` to `v`. -/
def write (x : Data r) (a v : ℕ) : Data r := ⟨x.regs, Function.update x.mem a v⟩

/-- Set register `i` to `v` if `v` fits a `w`-bit word, and fault otherwise. -/
def put (w : ℕ) (x : Data r) (i : Fin r) (v : ℕ) : Option (Data r) :=
  if Fits w v then some (x.set i v) else none

end Cslib.WordRAM.Data

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-- A machine state: the index of the next instruction, and the data. -/
structure State (r : ℕ) where
  /-- The program counter: the index of the next instruction. -/
  pc : ℕ
  /-- Register contents and memory. -/
  data : Data r

/-- Whether a condition holds of the register contents. -/
def Cond.Holds : Cond r → Data r → Prop
  | .eq i j, x => x.regs i = x.regs j
  | .lt i j, x => x.regs i < x.regs j

/-- Decidability of `Cond.Holds`. -/
instance (c : Cond r) (x : Data r) : Decidable (c.Holds x) :=
  match c with
  | .eq i j => inferInstanceAs (Decidable (x.regs i = x.regs j))
  | .lt i j => inferInstanceAs (Decidable (x.regs i < x.regs j))

/-- The effect of a data instruction at word size `w`, or `none` if it faults. Only constants
and operations can produce a number that does not fit a word, and they fault when they do; an
operation also faults when its value is undefined.
Copying, loading and storing need no check: throughout a run from an input that fits, registers
and memory hold words (`Cslib.WordRAM.Runs.bounded_init`), so every address held in a register is
a word too. -/
def Op.eval (w : ℕ) : Op B r → Data r → Option (Data r)
  | .const d v, x => x.put w d v
  | .copy d s, x => some (x.set d (x.regs s))
  | .alu f d args, x => do
      let value ← B.interp w f (x.regs ∘ args)
      x.put w d value
  | .load d a, x => some (x.set d (x.mem (x.regs a)))
  | .store a s, x => some (x.write (x.regs a) (x.regs s))

/-- The outcome of a step: the next state, halting with an output, or a fault. -/
inductive Outcome (r : ℕ) where
  /-- The run continues in the given state. -/
  | next (s : State r)
  /-- The run halts with the given output. -/
  | halt (v : ℕ)
  /-- The run faults. -/
  | fault

/-- One step of program `p` at word size `w`: execute the instruction at the program counter.
Running off the end of the program faults. -/
def step (w : ℕ) (p : Program B r) (s : State r) : Outcome r :=
  match p[s.pc]? with
  | none => .fault
  | some (.op o) =>
    match o.eval w s.data with
    | some x => .next ⟨s.pc + 1, x⟩
    | none => .fault
  | some (.jump t) => .next ⟨t, s.data⟩
  | some (.branch c t) => .next ⟨if c.Holds s.data then t else s.pc + 1, s.data⟩
  | some (.halt i) => .halt (s.data.regs i)
  | some (.rand _ _) => .fault

/-- The initial data on an input: all registers `0`, the input length at address `0` and the
input words at addresses `1, …, n`, all other memory `0`. Placing the input is the calling
convention, not part of the program's cost. -/
def Data.init (input : List ℕ) : Data r where
  regs _ := 0
  mem a := if a = 0 then input.length else input.getD (a - 1) 0

/-- The initial state on an input: the program counter at `0`, and `Data.init input`. -/
def State.init (input : List ℕ) : State r := ⟨0, .init input⟩

end Cslib.WordRAM

-- From `CslibFrontier/Computability/WordRAM/Randomized/Defs.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 Renfei Zhou. All rights reserved.
-- Authors: Renfei Zhou
namespace Cslib.WordRAM

variable {B B' : Basis} {r : ℕ}

/-- Absorbing machine configuration for clocked randomized execution.
Retains the halting `Data r` alongside the scalar output `v` so flat-program specifications can
inspect final memory without changing deterministic `Outcome.halt`. -/
inductive RandCfg (r : ℕ) where
  /-- Active execution at machine state `s`. -/
  | running (s : State r)
  /-- Halted with output word `v` and final machine data `data`. -/
  | halted (v : ℕ) (data : Data r)
  /-- Faulted on an invalid operation, out-of-range constant/sample, or out-of-bounds `pc`. -/
  | faulted

end Cslib.WordRAM

namespace Cslib.WordRAM.RandCfg

variable {B B' : Basis} {r : ℕ}

/-- Lift a deterministic `Outcome` from pre-step data `x` (`halt i` does not mutate `x`). -/
def ofOutcome (x : Data r) : Outcome r → RandCfg r
  | .next s => .running s
  | .halt v => .halted v x
  | .fault => .faulted

end Cslib.WordRAM.RandCfg

namespace Cslib.WordRAM

variable {B B' : Basis} {r : ℕ}

/-- One step of randomized execution at word size `w`. Halted and faulted configurations are
absorbing (`pure`, issuing zero queries), and every non-`rand` instruction delegates to
deterministic `step`. Left unmarked by `@[simp]` because unfolding the program lookup and
instruction dispatch at symbolic program counters blows up step-level goals; rewrite via the
instruction-specific `stepRand_*` lemmas instead. -/
def stepRand (w : ℕ) (p : Program B r) : RandCfg r → ProbComp (RandCfg r)
  | .running s =>
    match p[s.pc]? with
    | some (.rand dst src) =>
      if Fits w (s.data.regs src) then do
        let k ← ProbComp.unifFin (s.data.regs src)
        pure (.running ⟨s.pc + 1, s.data.set dst k.val⟩)
      else pure .faulted
    | _ => pure (.ofOutcome s.data (step w p s))
  | cfg => pure cfg

/-- Clocked `T`-step randomized execution from configuration `cfg`. -/
def runRand (w : ℕ) (p : Program B r) : ℕ → RandCfg r → ProbComp (RandCfg r)
  | 0, cfg => pure cfg
  | T + 1, cfg => do
    let cfg' ← stepRand w p cfg
    runRand w p T cfg'

/-- `T`-step configuration distribution from initial machine state `s`. -/
noncomputable def evalRand (w : ℕ) (p : Program B r) (T : ℕ) (s : State r) : PMF (RandCfg r) :=
  (runRand w p T (.running s)).eval

/-- Starting from `s`, randomized runs of `p` never reach `.faulted` at any horizon `T`. -/
def RandFaultFree (w : ℕ) (p : Program B r) (s : State r) : Prop :=
  ∀ T, .faulted ∉ (runRand w p T (.running s)).support

end Cslib.WordRAM

-- From `CslibFrontier/Computability/WordRAM/ListOutput.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
-- Authors: Samuel Schlesinger
namespace Cslib.WordRAM

/-- The length-prefixed array at address `v`: `[mem (v + 1), …, mem (v + mem v)]`. -/
def outputList (mem : ℕ → ℕ) (v : ℕ) : List ℕ :=
  (List.range (mem v)).map fun i => mem (v + 1 + i)

end Cslib.WordRAM

-- From `CslibFrontier/Computability/WordRAM/Time.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 lean-trominoes contributors, Samuel Schlesinger. All rights reserved.
-- Authors: Erik Demaine, Samuel Schlesinger
namespace Cslib.WordRAM

/-- The word size `k (⌊log₂ n⌋ + 1)`, taking one digit at zero. -/
def logWidth (k n : ℕ) : ℕ := k * (Nat.log 2 n + 1)

end Cslib.WordRAM

-- From `CslibFrontier/Computability/WordRAM/Randomized/Expected.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 Renfei Zhou. All rights reserved.
-- Authors: Renfei Zhou
namespace Cslib.WordRAM

open scoped ENNReal
variable {B : Basis} {r : ℕ}

/-- Expected running time of `p` at word size `w` from initial state `s`, valued in `ℝ≥0∞`. -/
noncomputable def expectedTime (w : ℕ) (p : Program B r) (s : State r) : ℝ≥0∞ :=
  ∑' t : ℕ, (evalRand w p t s).toOuterMeasure {cfg | ∃ u, cfg = .running u}

end Cslib.WordRAM

-- From `CslibFrontier/Computability/WordRAM/Signed/Encoding.lean` of cslib-community/cslib-frontier.
-- Copyright (c) 2026 Erik Demaine. All rights reserved.
-- Authors: Erik Demaine
namespace Cslib.WordRAM.Signed

/-- Twice the magnitude, with the low bit set exactly for negative integers. -/
def encode (z : ℤ) : ℕ := 2 * z.natAbs + if z < 0 then 1 else 0

end Cslib.WordRAM.Signed

end

/-! ## Definitions of the statement -/

-- The body of `MinCostFlowRandomizedNearLinear/Statement/Problem.lean`.

/-!
# The minimum-cost flow problem

This file defines the problem of Theorem 1.1 of M. Hajiaghayi and M. JafariRaviz, *A Simpler
Randomized Near-Linear Time Algorithm for Minimum-Cost Flow*: flow instances, feasible flows,
certifying prices and infeasibility certificates (Section 3.2 and Definitions 4.1 and 4.2 of the
paper), and how instances and answers are written as lists of words.

* The graph is a `DirectedMultigraph V E` of PaperLib: vertices `V`, arcs `E`, and for each arc
  its tail (`src`) and its head (`tgt`). Parallel arcs and loops are allowed.
* A flow is a vector of real numbers on the arcs, as in Definition 4.1. An answer is integral, and
  its cost is compared with the cost of every feasible real flow.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*}

/-- The incidence matrix `B` of a directed multigraph (Section 3.2). It "has one row per vertex and
one column per arc. The column of an arc `vw` with `v ≠ w` has entry `+1` at the head `w`, entry
`-1` at the tail `v`, and zeros elsewhere. The column of a loop is zero." So `(B f)_v` is the net
inflow of `f` at `v`: the flow that enters `v` minus the flow that leaves `v`. -/
def incidence [DecidableEq V] (G : DirectedMultigraph V E) : Matrix V E ℝ :=
  fun v i => (if v = G.tgt i then 1 else 0) - (if v = G.src i then 1 else 0)

/-- The set `∂⁺A` of the arcs with tail in `A` and head outside `A` (Section 3.2). -/
def outBoundary [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (A : Finset V) :
    Finset E :=
  Finset.univ.filter fun i => G.src i ∈ A ∧ G.tgt i ∉ A

/-- A flow instance (Definition 4.1): "a directed multigraph […] and integral vectors of capacities
`u ≥ 0` and costs `c` on its arcs and of prescribed net inflows `b` on its vertices". -/
structure FlowInstance (V E : Type*) where
  /-- The directed multigraph. -/
  graph : DirectedMultigraph V E
  /-- The capacities `u`. -/
  capacity : E → ℕ
  /-- The costs `c`. -/
  cost : E → ℤ
  /-- The prescribed net inflows `b`. -/
  inflow : V → ℤ

namespace FlowInstance

/-- A feasible flow (Definition 4.1): "a vector `f` on the arcs with `B f = b` and
`0 ≤ f ≤ u`". -/
structure IsFeasible [Fintype E] [DecidableEq V] (I : FlowInstance V E) (f : E → ℝ) : Prop where
  /-- The net inflows are the prescribed ones: `B f = b`. -/
  netInflow : incidence I.graph *ᵥ f = fun v => (I.inflow v : ℝ)
  /-- `0 ≤ f`. -/
  nonneg : ∀ i, 0 ≤ f i
  /-- `f ≤ u`. -/
  le_capacity : ∀ i, f i ≤ I.capacity i

/-- The cost `cᵀ f` of a flow (Definition 4.1). -/
def flowCost [Fintype E] (I : FlowInstance V E) (f : E → ℝ) : ℝ :=
  (fun i => (I.cost i : ℝ)) ⬝ᵥ f

/-- `f` is a minimum-cost feasible flow: it is feasible, and no feasible flow costs less. -/
structure IsMinCost [Fintype E] [DecidableEq V] (I : FlowInstance V E) (f : E → ℝ) : Prop where
  /-- The flow is feasible. -/
  feasible : I.IsFeasible f
  /-- Its cost is at most the cost of every feasible flow. -/
  cost_le : ∀ g, I.IsFeasible g → I.flowCost f ≤ I.flowCost g

/-- `I.ResidualStep f x x' κ`: there is a residual step of `f` from `x` to `x'` of cost `κ`
(Definition 4.2). "For every arc `i = vw` with `f_i < u_i` there is a residual step from `v` to `w`
of cost `c_i`. For every arc `i = vw` with `f_i > 0` there is a residual step from `w` to `v` of
cost `-c_i`." -/
inductive ResidualStep (I : FlowInstance V E) (f : E → ℝ) : V → V → ℤ → Prop
  /-- The step along an arc that has room. -/
  | forward (i : E) (h : f i < I.capacity i) :
      ResidualStep I f (I.graph.src i) (I.graph.tgt i) (I.cost i)
  /-- The step against an arc that carries flow. -/
  | backward (i : E) (h : 0 < f i) :
      ResidualStep I f (I.graph.tgt i) (I.graph.src i) (-I.cost i)

/-- The prices `q` are certifying prices for `f` (Definition 4.2): "every residual step has
nonnegative reduced cost", where "the reduced cost of a residual step of cost `κ` from `x` to `x'`
is `κ - q_{x'} + q_x`". -/
def IsCertifying (I : FlowInstance V E) (f : E → ℝ) (q : V → ℝ) : Prop :=
  ∀ x x' κ, I.ResidualStep f x x' κ → 0 ≤ (κ : ℝ) - q x' + q x

/-- The first kind of infeasibility certificate (Definition 4.2): "the fact that `∑_v b_v ≠ 0`". -/
def IsUnbalanced [Fintype V] (I : FlowInstance V E) : Prop :=
  ∑ v, I.inflow v ≠ 0

/-- The second kind of infeasibility certificate (Definition 4.2): "a vertex set `A` with
`b(A) < -u(∂⁺A)`". The set must lose more flow than its leaving arcs can carry. -/
def IsBlockingSet [Fintype E] [DecidableEq V] (I : FlowInstance V E) (A : Finset V) : Prop :=
  ∑ v ∈ A, I.inflow v < -∑ i ∈ outBoundary I.graph A, (I.capacity i : ℤ)

/-- The bounds of Theorem 1.1 on the numbers of an instance: "integral capacities `0 ≤ u_i ≤ U₀`,
integral costs `|c_i| ≤ C₀`, and integral net inflows `|b_v| ≤ D₀`". -/
structure IsBoundedBy (I : FlowInstance V E) (U₀ C₀ D₀ : ℕ) : Prop where
  /-- `u_i ≤ U₀`. -/
  capacity_le : ∀ i, I.capacity i ≤ U₀
  /-- `|c_i| ≤ C₀`. -/
  cost_le : ∀ i, |I.cost i| ≤ C₀
  /-- `|b_v| ≤ D₀`. -/
  inflow_le : ∀ v, |I.inflow v| ≤ D₀

end FlowInstance

/-- An answer of the algorithm of Theorem 1.1: an integral flow with integral prices, or one of the
two kinds of infeasibility certificates. A feasible flow is nonnegative, so an integral flow is a
vector of natural numbers. -/
inductive Answer (V E : Type*)
  /-- The flow `f` and the prices `q`. -/
  | flow (f : E → ℕ) (q : V → ℤ)
  /-- The report that the prescribed net inflows do not sum to zero. -/
  | unbalanced
  /-- The vertex set `A`. -/
  | blocked (A : Finset V)

/-- The answer is correct for the instance `I` (Theorem 1.1): "an integral minimum-cost feasible
flow and integral certifying prices, or an infeasibility certificate". -/
def Answer.IsCorrect [Fintype V] [Fintype E] [DecidableEq V] (I : FlowInstance V E) :
    Answer V E → Prop
  | .flow f q => I.IsMinCost (fun i => (f i : ℝ)) ∧
      I.IsCertifying (fun i => (f i : ℝ)) (fun v => (q v : ℝ))
  | .unbalanced => I.IsUnbalanced
  | .blocked A => I.IsBlockingSet A

/-! ## Words

The vertices are `0, …, n - 1` and the arcs are `0, …, m - 1`. Natural numbers are written as they
are. An integer is written as one word in cslib-frontier's sign-and-magnitude encoding
(`Cslib.WordRAM.Signed.encode`): twice its absolute value, plus one if it is negative. -/

open Cslib.WordRAM

variable {n m : ℕ}

/-- The input: `n`, `m`, the list of the arcs, and the net inflows `b_0, …, b_{n-1}`. Each arc is
written as its tail, its head, its capacity and its cost. -/
def FlowInstance.encode (I : FlowInstance (Fin n) (Fin m)) : List ℕ :=
  n :: m :: ((List.finRange m).flatMap fun i =>
      [(I.graph.src i : ℕ), (I.graph.tgt i : ℕ), I.capacity i, Signed.encode (I.cost i)]) ++
    (List.finRange n).map fun v => Signed.encode (I.inflow v)

/-- The output. A flow with prices is `1`, then `f_0, …, f_{m-1}`, then `q_0, …, q_{n-1}`. The
report that the net inflows do not sum to zero is `[0]`. A vertex set `A` is `2`, and then for each
vertex a word that is `1` if the vertex is in `A` and `0` otherwise. -/
def Answer.encode : Answer (Fin n) (Fin m) → List ℕ
  | .flow f q => 1 :: (List.finRange m).map f ++
      (List.finRange n).map fun v => Signed.encode (q v)
  | .unbalanced => [0]
  | .blocked A => 2 :: (List.finRange n).map fun v => if v ∈ A then 1 else 0

end MinCostFlowRandomizedNearLinear

end

-- The body of `MinCostFlowRandomizedNearLinear/Statement/Machine.lean`.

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

end

-- The body of `MinCostFlowRandomizedNearLinear/Statement/Main.lean`.

/-!
# The main theorem: statement

This file states Theorem 1.1 of M. Hajiaghayi and M. JafariRaviz, *A Simpler Randomized Near-Linear
Time Algorithm for Minimum-Cost Flow* (Section 1.1).

> **Theorem 1.1** (Minimum-cost flow). Let `U₀, C₀, D₀ ≥ 0`. Given a directed multigraph with
> `n ≥ 1` vertices and `m` arcs, integral capacities `0 ≤ u_i ≤ U₀`, integral costs `|c_i| ≤ C₀`,
> and integral net inflows `|b_v| ≤ D₀`, there is a Las Vegas algorithm that finds an integral
> minimum-cost feasible flow and integral certifying prices, or an infeasibility certificate, in
> expected `O((n+m) log^10(n+U₀+C₀+D₀))` time. Let `B₁ = 2+n+m+U₀+C₀+D₀`. The algorithm runs on a
> word RAM with words of `Θ(log B₁)` bits, and it uses `O(log^4 B₁)` random bits in expectation.

How the statement reads the words of the paper:

* "There is a Las Vegas algorithm": there is one program `P` for all instances and all word sizes.
  The program, its number `r` of registers, and the constants `k` and `K` are fixed first.
* The machine is the randomized word RAM of cslib-frontier with the word operations of Section 3.3
  (`wordOps`): addition, subtraction and shifts, but no multiplication or division. Its random
  numbers are single uniform bits (`DrawsOnlyBits`).
* "Las Vegas": "every answer that it reports is correct and only its running time is random"
  (Section 1.1). So no run faults, and every run that halts, whatever its random bits, has written a
  correct answer (`IsSolvedBy.correct`). The expected time is finite, so a run halts with
  probability one.
* "Let `U₀, C₀, D₀ ≥ 0`": all natural numbers that bound the instance. They are not part of the
  input. Real bounds say nothing more, since the data are integers and all bounds of the theorem
  grow with `U₀`, `C₀` and `D₀`.
* "In running times `log x` means `log₂ max(2, x)`" (Section 1.1): this is `lg x`.
* "Words of `Θ(log B₁)` bits": there is a constant `k` such that the program works, with the same
  bounds, at every word size `w ≥ k * (⌊log₂ B₁⌋ + 1)` (`Cslib.WordRAM.logWidth k B₁`). The least of
  these word sizes is `Θ(log B₁)`. Nothing asks that the input fits in words, because we may take
  `k ≥ 3`: a larger `k` only asks for less, and then `2^w > B₁^3` is larger than every word and
  every address of the input.
* "Expected `O(…)` time" and "`O(…)` random bits in expectation": the expected number of steps
  (`Cslib.WordRAM.expectedTime`) is at most `K * ((n+m) * lg(n+U₀+C₀+D₀)^10)`, and the expected
  number of random bits (`expectedBits`) is at most `K * lg(B₁)^4`. Every instruction is one step,
  including `halt` and the drawing of a bit. Neither bound needs an additive constant, since
  `n ≥ 1` and `lg x ≥ 1`.
* The input is in memory when the run starts, and the output is read from memory when it halts.
  `FlowInstance.encode` and `Answer.encode` fix how they are written.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib.WordRAM

open scoped ENNReal

/-- The logarithm in running times (Section 1.1): "`log x` means `log₂ max(2, x)`". -/
noncomputable def lg (x : ℝ) : ℝ :=
  Real.logb 2 (max 2 x)

/-- What Theorem 1.1 says about the runs of the program `P` on the instance `I` at word size `w`,
for the bound `T` on the expected time and the bound `R` on the expected number of random bits. -/
structure IsSolvedBy {n m r : ℕ} (I : FlowInstance (Fin n) (Fin m)) (P : Program wordOps r)
    (w : ℕ) (T R : ℝ) : Prop where
  /-- No run faults. -/
  faultFree : RandFaultFree w P (.init I.encode)
  /-- Every random number that the program draws is a uniform bit. -/
  drawsOnlyBits : DrawsOnlyBits w P (.init I.encode)
  /-- Every run that has halted, at any time `t`, has written a correct answer. -/
  correct : ∀ t v d, .halted v d ∈ (evalRand w P t (.init I.encode)).support →
    ∃ a : Answer (Fin n) (Fin m), a.IsCorrect I ∧ HaltedWith w a.encode (.halted v d : RandCfg r)
  /-- The expected running time is at most `T`. -/
  time : expectedTime w P (.init I.encode) ≤ ENNReal.ofReal T
  /-- The expected number of random bits is at most `R`. -/
  randomBits : expectedBits w P (.init I.encode) ≤ ENNReal.ofReal R

/-- **Theorem 1.1** (Minimum-cost flow). There are a program `P` and constants `k` and `K` such that
for all `U₀`, `C₀`, `D₀` and every flow instance with `n ≥ 1` vertices, `m` arcs, capacities at most
`U₀`, and costs and net inflows of magnitude at most `C₀` and `D₀`, at every word size of at least
`k * (⌊log₂ B₁⌋ + 1)` bits, where `B₁ = 2+n+m+U₀+C₀+D₀`: every answer of `P` is correct, the
expected time is at most `K * ((n+m) * lg(n+U₀+C₀+D₀)^10)`, and the expected number of random bits
is at most `K * lg(B₁)^4`. -/
def MinCostFlowStatement : Prop :=
  ∃ (r : ℕ) (P : Program wordOps r) (k K : ℕ),
    ∀ (U₀ C₀ D₀ n m : ℕ) (I : FlowInstance (Fin n) (Fin m)), 1 ≤ n → I.IsBoundedBy U₀ C₀ D₀ →
      ∀ w, logWidth k (2 + n + m + U₀ + C₀ + D₀) ≤ w →
        IsSolvedBy I P w (K * ((n + m) * lg (n + U₀ + C₀ + D₀) ^ 10))
          (K * lg (2 + n + m + U₀ + C₀ + D₀) ^ 4)

end MinCostFlowRandomizedNearLinear

end

/-! ## The theorem -/

public section

namespace MinCostFlowRandomizedNearLinear

/-- **Theorem 1.1** (Minimum-cost flow). Let `U₀, C₀, D₀ ≥ 0`. Given a directed multigraph with
`n ≥ 1` vertices and `m` arcs, integral capacities `0 ≤ u_i ≤ U₀`, integral costs `|c_i| ≤ C₀`, and
integral net inflows `|b_v| ≤ D₀`, there is a Las Vegas algorithm that finds an integral minimum-cost
feasible flow and integral certifying prices, or an infeasibility certificate, in expected
`O((n+m) log^10(n+U₀+C₀+D₀))` time. Let `B₁ = 2+n+m+U₀+C₀+D₀`. The algorithm runs on a word RAM with
words of `Θ(log B₁)` bits, and it uses `O(log^4 B₁)` random bits in expectation. -/
theorem theorem_1_1 : MinCostFlowStatement := sorry

end MinCostFlowRandomizedNearLinear
