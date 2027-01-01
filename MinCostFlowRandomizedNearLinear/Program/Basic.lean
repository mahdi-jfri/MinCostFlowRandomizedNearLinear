module

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import MinCostFlowRandomizedNearLinear.Statement.Machine

/-!
# What it means that a program computes a function

The paper describes programs in words and in algorithm boxes. This file fixes, in one place, what a
claim "this can be computed in `O(T)` word operations on words of `Ω(h)` bits" says in Lean.

* A `Layout` says how an object is stored: in a fixed number of registers and in the memory below the
  frontier. The frontier is the first cell that is not in use.
* `Computes A B F dom size time` says that one program of the word RAM of cslib-frontier, with the
  word operations of the paper (`wordOps`), computes the function `F` on all inputs in `dom`. Its input
  is stored as `A` says and its output as `B` says.

The programs are deterministic. A randomized algorithm of the paper is a function of its input and of a
list of random bits that is already in memory. Its contract gives the function, the number of bits, and
the probability over uniform bits. Only the outermost loop of Algorithm 2 draws bits. It draws all bits
of an attempt before the attempt starts. This is possible because the paper bounds the number of random
bits of an attempt in the worst case.

A contract always names a function. A statement that the output is good, without a function, would be too
weak: the output of one step could then depend on random bits that belong to a later step.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

/-- The state `s'` keeps everything that is stored in `s`: the frontier did not go down, and the cells
below the old frontier are unchanged. -/
structure Extends (s s' : Memory.State) : Prop where
  /-- No cell is freed. -/
  frontier_le : s.frontier ≤ s'.frontier
  /-- The cells in use are unchanged. -/
  mem_eq : ∀ a < s.frontier, s'.mem a = s.mem a

/-- How the objects of type `X` are stored. -/
structure Layout (X : Type*) where
  /-- The number of registers. -/
  words : ℕ
  /-- The registers `v` and the memory below the frontier of `s` store `x`. -/
  Holds : X → (Fin words → ℕ) → Memory.State → Prop
  /-- Only cells below the frontier matter. -/
  mono : ∀ {x v s s'}, Holds x v s → Extends s s' → Holds x v s'

namespace Layout

variable {X Y : Type*}

/-- A natural number is one word. -/
def nat : Layout ℕ where
  words := 1
  Holds x v _ := v 0 = x
  mono h _ := h

/-- An integer is one word, as in the input and the output of Theorem 1.1. -/
def int : Layout ℤ where
  words := 1
  Holds x v _ := v 0 = Signed.encode x
  mono h _ := h

/-- A truth value is one word, `0` or `1`. -/
def bool : Layout Bool where
  words := 1
  Holds x v _ := v 0 = x.toNat
  mono h _ := h

/-- An object that is stored like its image under `f`. -/
def comap (f : Y → X) (A : Layout X) : Layout Y where
  words := A.words
  Holds y := A.Holds (f y)
  mono h := A.mono h

/-- A pair is stored in the registers of its two parts. -/
def prod (A : Layout X) (B : Layout Y) : Layout (X × Y) where
  words := A.words + B.words
  Holds x v s := A.Holds x.1 (fun i => v (Fin.castAdd B.words i)) s ∧
    B.Holds x.2 (fun i => v (Fin.natAdd A.words i)) s
  mono h hs := ⟨A.mono h.1 hs, B.mono h.2 hs⟩

/-- An optional object has one more register: `1` if there is an object, and `0` if not. -/
def option (A : Layout X) : Layout (Option X) where
  words := A.words + 1
  Holds x v s := v (Fin.last A.words) = (if x.isSome then 1 else 0) ∧
    ∀ y, x = some y → A.Holds y (fun i => v i.castSucc) s
  mono h hs := ⟨h.1, fun y hy => A.mono (h.2 y hy) hs⟩

/-- A list is stored as an array: one register for its first address and one for its length. Entry `i`
takes `A.words` cells. The entries can point to further arrays. -/
def list (A : Layout X) : Layout (List X) where
  words := 2
  Holds l v s := v 1 = l.length ∧ v 0 + l.length * A.words ≤ s.frontier ∧
    ∀ (i : ℕ) (hi : i < l.length), A.Holds l[i] (fun j => s.mem (v 0 + i * A.words + j)) s
  mono {l v s s'} h hs := by
    refine ⟨h.1, h.2.1.trans hs.frontier_le, fun i hi => ?_⟩
    have hcell : (fun j : Fin A.words => s'.mem (v 0 + i * A.words + j)) =
        fun j : Fin A.words => s.mem (v 0 + i * A.words + j) := by
      funext j
      refine hs.mem_eq _ (lt_of_lt_of_le ?_ h.2.1)
      have h1 : (i + 1) * A.words ≤ l.length * A.words := Nat.mul_le_mul_right _ hi
      have h2 := j.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    rw [hcell]
    exact A.mono (h.2.2 i hi) hs

/-- A vector with entries `0, …, n-1` is stored as the list of its entries. -/
def vec (n : ℕ) (A : Layout X) : Layout (Fin n → X) :=
  A.list.comap List.ofFn

/-- Random bits are a list of words `0` and `1`. -/
def bits : Layout (List Bool) :=
  bool.list

end Layout

variable {X Y Z : Type*}

/-- The assumptions on the word size `w` and the free memory under which a program with the constant `C`
runs: words have at least `C (h + 1)` bits, and `C (T + 1)` more cells have addresses that fit in a
word. -/
def Room (C h T w : ℕ) (s : Memory.State) : Prop :=
  C * (h + 1) ≤ w ∧ s.frontier + C * (T + 1) < 2 ^ w

/-- One program computes `F` on the inputs in `dom`, in `O(time)` word operations on words of
`Ω(size)` bits.

There are a program `p` and a constant `C`, both fixed before the input and the word size. Whenever the
registers and the memory store an input `x` in `dom`, and there is `Room`, the program does not fault,
stores `F x`, keeps everything that was stored before, uses at most `C (time x + 1)` new cells, and takes
at most `C (time x + 1)` steps. `Realizes` is the library's notion that `p` is code of the word RAM. Its
number of steps is, up to a constant factor, the number of memory operations plus `work`. -/
def Computes (A : Layout X) (B : Layout Y) (F : X → Y) (dom : X → Prop) (size time : X → ℕ) : Prop :=
  ∃ (p : (Fin A.words → ℕ) → Memory.Prog (Fin B.words → ℕ)) (C : ℕ)
    (work : (Fin A.words → ℕ) → Memory.State → ℕ),
    Realizes wordOps p (.refl _) (.refl _)
      (fun w v s => ∃ x, dom x ∧ A.Holds x v s ∧ Room C (size x) (time x) w s) work ∧
    ∀ x v s w, dom x → A.Holds x v s → Room C (size x) (time x) w s → (∀ i, Fits w (v i)) →
      Memory.WellFormed w s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p v)) ∧
      B.Holds (F x) ((Memory.spec w).clientResult s (p v)) ((Memory.spec w).clientState s (p v)) ∧
      Extends s ((Memory.spec w).clientState s (p v)) ∧
      ((Memory.spec w).clientState s (p v)).frontier ≤ s.frontier + C * (time x + 1) ∧
      memoryCost (p v) s + work v s ≤ C * (time x + 1)

end MinCostFlowRandomizedNearLinear
