module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Hoare
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Walk

/-!
# The program of Lemma 4.15

The original arcs have the numbers `0, …, m-1`, and the temporary arc of the vertex `v` has the number
`m+v`. The temporary vertex has the number `n`. Let `K = m+n`. The step that traverses the arc `a` forward
has the number `2a`, and the step backward has the number `2a+1`.

Arrays:
* `0`: the vertex where each step starts, so entry `2a` is the tail of `a` and entry `2a+1` is its head;
* `1`, `2`: adjacency lists as linked lists. Entry `v` of array `2` is one plus the first step that starts
  at `v`, and entry `d` of array `1` is one plus the next step after `d`. Zero is the end of a list;
* `3`: the part of each adjacency list that this round has not looked at;
* `4`: the amounts, `5`: one for each unused arc, `6`: the steps of the current closed walk;
* `7`, `8`: the inflows and the outflows of the vertices.

Registers: `0` counts rounds, `1` is the arc where a walk starts, `2` is a counter, `3` and `4` are the
first and the last vertex of the walk, `5` is its length, `6` and `7` count its temporary arcs that are
traversed forward and backward, and `8` is a step.

A round works with integers: before the round `j` the amounts are stored in units of `2^-j`. After the
closed walks all of them are even, and they are divided by two.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

/-- The numbers that the program reads: `n`, `m`, `l`, the tails, the heads, the negative and the positive
parts of the net inflows, and the amounts. -/
structure Inst where
  /-- The number of vertices. -/
  n : ℕ
  /-- The number of arcs. -/
  m : ℕ
  /-- The number of rounds. -/
  l : ℕ
  /-- The tails. -/
  tl : ℕ → ℕ
  /-- The heads. -/
  hd : ℕ → ℕ
  /-- The negative parts of the net inflows. -/
  bn : ℕ → ℕ
  /-- The positive parts of the net inflows. -/
  bp : ℕ → ℕ
  /-- The amounts. -/
  f : ℕ → ℕ

/-- The read-only inputs of the program. -/
def Inst.env (x : Inst) : Env 8 where
  val := ![fun _ => x.n, fun _ => x.m, fun _ => x.l, x.tl, x.hd, x.bn, x.bp, x.f]
  len := ![1, 1, 1, x.m, x.m, x.n, x.n, x.m]

section

variable (x : Inst) (i : ℕ)

theorem env_val0 : x.env.val 0 i = x.n := rfl
theorem env_val1 : x.env.val 1 i = x.m := rfl
theorem env_val2 : x.env.val 2 i = x.l := rfl
theorem env_val3 : x.env.val 3 i = x.tl i := rfl
theorem env_val4 : x.env.val 4 i = x.hd i := rfl
theorem env_val5 : x.env.val 5 i = x.bn i := rfl
theorem env_val6 : x.env.val 6 i = x.bp i := rfl
theorem env_val7 : x.env.val 7 i = x.f i := rfl
theorem env_len0 : x.env.len 0 = 1 := rfl
theorem env_len1 : x.env.len 1 = 1 := rfl
theorem env_len2 : x.env.len 2 = 1 := rfl
theorem env_len3 : x.env.len 3 = x.m := rfl
theorem env_len4 : x.env.len 4 = x.m := rfl
theorem env_len5 : x.env.len 5 = x.n := rfl
theorem env_len6 : x.env.len 6 = x.n := rfl
theorem env_len7 : x.env.len 7 = x.m := rfl

end

/-- Expressions with the registers, arrays and inputs of this program. -/
abbrev EX : Type := Ex 9 9 8
/-- Programs with the registers, arrays and inputs of this program. -/
abbrev CM : Type := Cmd 9 9 8
/-- States of this program. -/
abbrev ST : Type := St 9 9

/-- The number of vertices. -/
def nE : EX := .inp 0 (.num 0)
/-- The number of original arcs. -/
def mE : EX := .inp 1 (.num 0)
/-- The number of rounds. -/
def lE : EX := .inp 2 (.num 0)
/-- The number of all arcs. -/
def kE : EX := .add mE nE
/-- Twice a number. -/
def dbl (e : EX) : EX := .add e e

/-- Where the step ends whose number is in register `8`. -/
def finE : EX := .get 0 (.sub (.add (dbl (dbl (.half (.reg 8)))) (.num 1)) (.reg 8))

/-- One pass of the walk: take the next step from the list of the last vertex, and use it if its arc is
unused. -/
def stepC : CM :=
  .seq (.set 8 (.sub (.get 3 (.reg 4)) (.num 1))) <|
  .seq (.put 3 (.reg 4) (.get 1 (.reg 8))) <|
  .ite (.num 0) (.get 5 (.half (.reg 8)))
    (.seq (.put 5 (.half (.reg 8)) (.num 0)) <|
      .seq (.put 6 (.reg 5) (.reg 8)) <|
      .seq (.set 5 (.add (.reg 5) (.num 1))) (.set 4 finE))
    .skip

/-- Follow unused arcs, from the arc in register `1` until the walk is closed. -/
def walkC : CM :=
  .seq (.put 5 (.reg 1) (.num 0)) <|
  .seq (.put 6 (.num 0) (dbl (.reg 1))) <|
  .seq (.set 5 (.num 1)) <|
  .seq (.set 3 (.get 0 (dbl (.reg 1)))) <|
  .seq (.set 4 (.get 0 (.add (dbl (.reg 1)) (.num 1)))) <|
  .while (.num 0) (.add (.sub (.reg 3) (.reg 4)) (.sub (.reg 4) (.reg 3))) stepC

/-- Count the temporary arcs of the walk that are traversed forward and backward. -/
def countC : CM :=
  .seq (.set 6 (.num 0)) <| .seq (.set 7 (.num 0)) <|
  forC 2 (.reg 5) <| .seq (.set 8 (.get 6 (.reg 2))) <|
    .ite (.half (.reg 8)) mE .skip <|
      .ite (dbl (.half (.reg 8))) (.reg 8) (.set 7 (.add (.reg 7) (.num 1)))
        (.set 6 (.add (.reg 6) (.num 1)))

/-- Add one to the arc of the step in register `8`. -/
def incC : CM := .put 4 (.half (.reg 8)) (.add (.get 4 (.half (.reg 8))) (.num 1))
/-- Subtract one from the arc of the step in register `8`. -/
def decC : CM := .put 4 (.half (.reg 8)) (.sub (.get 4 (.half (.reg 8))) (.num 1))

/-- Change the amounts along the walk: one of `c` and `c'` for the steps forward and the other one for the
steps backward. -/
def pushC (c c' : CM) : CM :=
  forC 2 (.reg 5) <| .seq (.set 8 (.get 6 (.reg 2))) <|
    .ite (dbl (.half (.reg 8))) (.reg 8) c' c

/-- The closed walk that starts with the arc in register `1`, if this arc is unused. -/
def closedC : CM :=
  .ite (.num 0) (.get 5 (.reg 1))
    (.seq walkC <| .seq countC <| .ite (.reg 7) (.reg 6) (pushC decC incC) (pushC incC decC)) .skip

/-- One round. -/
def roundC : CM :=
  .seq (forC 2 (.add nE (.num 1)) (.put 3 (.reg 2) (.get 2 (.reg 2)))) <|
  .seq (forC 2 kE (.put 5 (.reg 2) (.sub (.get 4 (.reg 2)) (dbl (.half (.get 4 (.reg 2))))))) <|
  .seq (forC 1 kE closedC) <|
  forC 2 kE (.put 4 (.reg 2) (.half (.get 4 (.reg 2))))

/-- The inflows and the outflows, starting from the net inflows. -/
def excessC : CM :=
  .seq (forC 2 nE <| .seq (.put 7 (.reg 2) (.shl (.inp 5 (.reg 2)) lE))
    (.put 8 (.reg 2) (.shl (.inp 6 (.reg 2)) lE))) <|
  forC 2 mE <|
    .seq (.put 0 (dbl (.reg 2)) (.inp 3 (.reg 2))) <|
    .seq (.put 0 (.add (dbl (.reg 2)) (.num 1)) (.inp 4 (.reg 2))) <|
    .seq (.put 4 (.reg 2) (.inp 7 (.reg 2))) <|
    .seq (.put 7 (.inp 4 (.reg 2)) (.add (.get 7 (.inp 4 (.reg 2))) (.inp 7 (.reg 2))))
      (.put 8 (.inp 3 (.reg 2)) (.add (.get 8 (.inp 3 (.reg 2))) (.inp 7 (.reg 2))))

/-- The temporary arcs. The paper adds no arc if the excess is zero. As in `Lemma4_15.tempGraph`, such a
vertex gets an arc with amount zero here, and no round changes it. -/
def tempC : CM :=
  forC 2 nE <|
    .seq (.put 4 (.add mE (.reg 2)) (.add (.sub (.get 7 (.reg 2)) (.get 8 (.reg 2)))
      (.sub (.get 8 (.reg 2)) (.get 7 (.reg 2))))) <|
    .ite (.get 8 (.reg 2)) (.get 7 (.reg 2))
      (.seq (.put 0 (dbl (.add mE (.reg 2))) (.reg 2))
        (.put 0 (.add (dbl (.add mE (.reg 2))) (.num 1)) nE))
      (.seq (.put 0 (dbl (.add mE (.reg 2))) nE)
        (.put 0 (.add (dbl (.add mE (.reg 2))) (.num 1)) (.reg 2)))

/-- The adjacency lists. -/
def adjC : CM :=
  forC 2 (dbl kE) <|
    .seq (.put 1 (.reg 2) (.get 2 (.get 0 (.reg 2)))) (.put 2 (.get 0 (.reg 2)) (.add (.reg 2) (.num 1)))

/-- The whole program. -/
def mainC : CM :=
  .ite (.num 0) kE (.seq excessC <| .seq tempC <| .seq adjC <| forC 0 lE roundC) .skip

/-- Run a program without loops on a state. -/
scoped syntax "exec" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| exec $[[$ls,*]]?) => do
    let ls := (ls.map fun l => l.getElems).getD #[]
    `(tactic| simp only [ok_seq, ok_set, ok_put, ok_ite, ok_skip, Ex.Ok, Ex.eval, setReg, setArr, nE,
      mE, lE, kE, dbl, finE, env_val0, env_val1, env_val2, env_val3, env_val4, env_val5, env_val6,
      env_val7, env_len0, env_len1, env_len2, env_len3, env_len4, env_len5, env_len6, env_len7,
      Function.update_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false, true_and, and_true,
      List.length_set, zero_add, Nat.zero_lt_one, Nat.add_zero, $ls,*])

theorem kE_ok {x : Inst} {h : ℕ} (hf : x.m + x.n < 2 ^ h) (s : ST) :
    kE.Ok h x.env s ∧ kE.eval x.env s = x.m + x.n := by
  exec
  exact hf

theorem nE_ok {x : Inst} {h : ℕ} (s : ST) : nE.Ok h x.env s ∧ nE.eval x.env s = x.n := by
  exec

theorem mE_ok {x : Inst} {h : ℕ} (s : ST) : mE.Ok h x.env s ∧ mE.eval x.env s = x.m := by
  exec

theorem lE_ok {x : Inst} {h : ℕ} (s : ST) : lE.Ok h x.env s ∧ lE.eval x.env s = x.l := by
  exec

theorem nE1_ok {x : Inst} {h : ℕ} (hf : x.n + 1 < 2 ^ h) (s : ST) :
    (Ex.add nE (.num 1)).Ok h x.env s ∧ (Ex.add nE (.num 1)).eval x.env s = x.n + 1 := by
  exec
  exact hf

theorem setReg_self (s : ST) (i : Fin 9) (v : ℕ) : (setReg s i v).1 i = v :=
  Function.update_self (β := fun _ => ℕ) i v s.1

end EulerProgram

end MinCostFlowRandomizedNearLinear
