module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree
public import MinCostFlowRandomizedNearLinear.Program.Section6.Rules

/-!
# Lemma 5.6(b): Algorithm 4 on lists

This file defines the simulation of Algorithm 4 as a function on integers and sorted lists. The positions are
numbers. Every number of the algorithm is an integer in a fixed unit:

* times are counted in ticks of length `R^-4`,
* memories, saved values and displays are multiples of `2^-g` with `g = 1024 h + q + 8`, that is, of
  `ρ R^-4`,
* the first sums `ν + 𝒮 ν + r̃` and the proposals `Ũ` are multiples of `2^-(g + 65 h)`,
* the second sums `𝒮 Ũ + r̃` are multiples of `2^-(g + 130 h)`,
* the rates are multiples of `ρ = 2^-(q + 8)`.

Every position has a record. The records are kept in a search tree, and the heap is a search tree with the
keys `t 2^(4h) + y` for the save time `t` of the position `y`. The only operation on records is `touch`: it
brings the memory of one position up to the current time with its old rate, changes the sums or saves the
position, and computes the new save time.

The lines of Algorithm 4 are in these definitions:

* line 1: `rTab` and `algorithm` in `Correct.lean`,
* line 2: `columnTrees_program`, `entryList` in `EntryList.lean`, and `adjOf` in `Graph.lean`,
* lines 3 and 4: `start`,
* lines 5 and 6: `step`,
* line 7: `touch`,
* line 8: `big`, `bigNear`, `bigNear2` and `visit`,
* lines 9 to 11: `save`, `prop` and `touch`,
* line 12: `close`, `total`, `entry` and `main`.

A number that comes from memory is cut off if it has more than `4000 h` digits, and the sums are kept modulo
`2^(3000 h)`. So the bound on the running time does not need any fact about the trajectory. Once line 1 has
passed, all numbers are small and nothing is cut off, whether or not a witness exists.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

/-- The data that do not change during the simulation. -/
structure Net (S ρ : Type*) where
  /-- The parameter `h`. -/
  h : ℕ
  /-- The exponent of `ε = 2^-q`. -/
  q : ℕ
  /-- The exponent of `H = 2^lh`. -/
  lh : ℕ
  /-- The exponent of the number `2^lT` of ticks. -/
  lT : ℕ
  /-- What all row rules share. -/
  par : S
  /-- The data of the row rules. Row `i` is the position `i`. -/
  row : List ρ
  /-- For every position `x` the list of the pairs `(y, 2^(65 h) 𝒮_{yx})` for its neighbors `y`. -/
  adj : List (ℕ × List (ℕ × ℤ))

/-- The record of a position. -/
structure Rec where
  /-- The memory at the time `tm`. -/
  mem : ℤ
  /-- The time at which the memory was brought up to date. -/
  tm : ℕ
  /-- The saved value. -/
  om : ℤ
  /-- The time of the last save. -/
  last : ℕ
  /-- The first sum. -/
  s1 : ℤ
  /-- The proposal. -/
  u : ℤ
  /-- The second sum. -/
  s2 : ℤ
  /-- The integral of the display up to the last save. -/
  acc : ℤ
  /-- The next save time. -/
  nxt : ℕ

/-- The record at the start. -/
def rec0 : Rec := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The records of all positions, the heap, and a mark for failure. -/
structure Sim where
  /-- The records. -/
  recs : List (ℕ × Rec)
  /-- The heap. -/
  heap : List (ℕ × Unit)
  /-- Line 8 of Algorithm 4 reported failure. -/
  bad : Bool

/-- The state of the main loop. -/
structure LoopState where
  /-- The records, the heap, and the mark for failure. -/
  sim : Sim
  /-- The number of saves that were made. -/
  cnt : ℕ
  /-- The time of the last save, and zero before the first save. -/
  now : ℕ

/-! ## Formulas -/

/-- A search in a list. -/
theorem foldl_or {α : Type*} (p : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun b a => if b then true else p a) b = (b || l.any p) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    cases b <;> simp


/-- The unit of the memories is `2^-g`. -/
def gr (h q : ℕ) : ℕ := 1024 * h + q + 8

/-- Division by `2^e`, rounded to a nearest integer. -/
def rnd (e : ℕ) (z : ℤ) : ℤ := (z + 2 ^ (e - 1)) / 2 ^ e

/-- The display function `β` in multiples of `2^-g`. -/
def betaI (h g : ℕ) (w : ℤ) : ℤ :=
  let k := min (w.natAbs / 2 ^ g) (256 * h + 1)
  let v := min (2 ^ (256 * h + g)) ((2 ^ g + w.natAbs - k * 2 ^ g) * 2 ^ k - 2 ^ g)
  if w < 0 then -(v : ℤ) else v

/-- The sign. -/
def sgn (z : ℤ) : ℤ := if z < 0 then -1 else if 0 < z then 1 else 0

/-- `a / b`, rounded up. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

namespace Net

variable {S ρ : Type*} (E : Net S ρ)

/-- The exponent of the unit of the memories. -/
def g : ℕ := gr E.h E.q

/-- The number of digits of a word that comes from memory. -/
def wd : ℕ := 4000 * E.h

/-- The sums are kept modulo `2^(md + 1)`. -/
def md : ℕ := 3000 * E.h

/-- The argument `z` of the row rule in multiples of `2^(-1100 h)`. -/
def arg (s1 : ℤ) : ℤ := cut (1400 * E.h) (s1 * 2 ^ (1100 * E.h - (E.g + 65 * E.h + E.lh)))

/-- The value that the program for the row rules returns at an input, and nothing at other positions. -/
def uRaw (approx : ℕ × S × ρ × ℤ → ℤ) (y : ℕ) (ζ : ℤ) : Option ℤ :=
  E.row[y]?.elim none fun a => some (approx (E.h, E.par, a, ζ))

/-- The proposal, from the first sum and the value of the row rule. -/
def uFin (s1 : ℤ) (o : Option ℤ) : ℤ :=
  o.elim s1 fun t =>
    rnd (8 * E.h - (E.q + 8) - E.lh) (cut (320 * E.h) t) * 2 ^ (E.g + 65 * E.h - (E.q + 8))

/-- The proposal `Ũ` at position `y`, from its first sum. -/
def uOf (approx : ℕ × S × ρ × ℤ → ℤ) (y : ℕ) (s1 : ℤ) : ℤ :=
  E.uFin s1 (E.uRaw approx y (E.arg s1))

/-- The memory rate `ϱ`. -/
def rate (r : Rec) : ℤ :=
  rnd (E.g + 130 * E.h - (E.q + 8)) (r.s2 - (r.s1 - r.u) * 2 ^ (65 * E.h)) - 260 * sgn (betaI E.h E.g r.om)

/-- The memory at the time `now`. -/
def cur (now : ℕ) (r : Rec) : ℤ := r.mem + E.rate r * ((now - r.tm : ℕ) : ℤ)

/-- The first time from which on `(t - t_x) (1 + |ν_x|) ≥ 1/256` holds. -/
def slowTime (r : Rec) : ℕ :=
  r.last + ceilDiv (2 ^ (E.g + (1024 * E.h - 8))) (2 ^ E.g + (betaI E.h E.g r.om).natAbs)

/-- The next save time of a position whose memory was brought up to the time `now`: the smaller of two
times. -/
def next (now : ℕ) (r : Rec) : ℕ :=
  if (r.mem - r.om).natAbs < 2 ^ (E.g - 8) then
    if (E.rate r).natAbs < 1 then max now (E.slowTime r)
    else min (max now (E.slowTime r)) (now + ceilDiv
      (if 0 < E.rate r then 2 ^ (E.g - 8) - (r.mem - r.om) else 2 ^ (E.g - 8) + (r.mem - r.om)).natAbs
      (E.rate r).natAbs)
  else now

/-! ## Operations on records -/

/-- A record with all numbers cut off. -/
def norm (r : Rec) : Rec where
  mem := cut E.wd r.mem
  tm := cutN E.wd r.tm
  om := cut E.wd r.om
  last := cutN E.wd r.last
  s1 := cut E.wd r.s1
  u := cut E.wd r.u
  s2 := cut E.wd r.s2
  acc := cut E.wd r.acc
  nxt := cutN E.wd r.nxt

/-- The change of a record, except for the save time. The number `u` is the new proposal, if `m1`
holds. If `sv` holds, then the position is saved. -/
def change (now : ℕ) (d1 d2 : ℤ) (m1 sv : Bool) (u : ℤ) (r : Rec) : Rec where
  mem := E.cur now r
  tm := now
  om := if sv then E.cur now r else r.om
  last := if sv then now else r.last
  s1 := (r.s1 + cut E.wd d1).bmod (2 ^ (E.md + 1))
  u := if m1 then cut E.wd u else r.u
  s2 := (r.s2 + cut E.wd d2).bmod (2 ^ (E.md + 1))
  acc := if sv then r.acc + betaI E.h E.g r.om * ((now - r.last : ℕ) : ℤ) else r.acc
  nxt := 0

/-- The changed record with its save time. -/
def timed (now : ℕ) (r : Rec) : Rec := { r with nxt := E.next now r }

/-- The new record of position `y`. -/
def upd (approx : ℕ × S × ρ × ℤ → ℤ) (now y : ℕ) (d1 d2 : ℤ) (m1 sv : Bool) (r : Rec) : Rec :=
  E.timed now (E.change now d1 d2 m1 sv
    (E.uOf approx y ((r.s1 + cut E.wd d1).bmod (2 ^ (E.md + 1)))) r)

/-! ## Operations on the state -/

/-- The number of a position. -/
def pos (y : ℕ) : ℕ := cutN (4 * E.h) y

/-- The record of position `y`. -/
def look (s : Sim) (y : ℕ) : Rec := E.norm ((keyedFind s.recs (E.pos y)).getD rec0)

/-- The key of position `y` in the heap. -/
def key (t y : ℕ) : ℕ := t * 2 ^ (4 * E.h) + E.pos y

/-- The neighbors of position `y`. -/
def nbrs (y : ℕ) : List (ℕ × ℤ) := (keyedFind E.adj y).getD []

/-- Replace the record `r` of position `y` by `r'`, and move its key in the heap. -/
def put (s : Sim) (y : ℕ) (r r' : Rec) : Sim where
  recs := keyedInsert s.recs (E.pos y) r'
  heap := keyedInsert (keyedErase s.heap (E.key r.nxt y)) (E.key (cutN E.wd r'.nxt) y) ()
  bad := s.bad

/-- Change the record of position `y`, and move its key in the heap. -/
def touch (approx : ℕ × S × ρ × ℤ → ℤ) (now : ℕ) (s : Sim) (y : ℕ) (d1 d2 : ℤ) (m1 sv : Bool) : Sim :=
  E.put s y (E.look s y) (E.upd approx now y d1 d2 m1 sv (E.look s y))

/-- Add `d1` and `d2` to the sums of position `y`, compute its proposal, and update the second sums of its
neighbors. -/
def prop (approx : ℕ × S × ρ × ℤ → ℤ) (now : ℕ) (s : Sim) (y : ℕ) (d1 d2 : ℤ) : Sim :=
  let s1 := E.touch approx now s y d1 d2 true false
  let δ := (E.look s1 y).u - (E.look s y).u
  (E.nbrs y).foldl (fun s a => E.touch approx now s a.1 0 (cut E.wd a.2 * δ) false false) s1

/-- Lines 9 to 11 of Algorithm 4 for one position: save position `i`, and update the sums within distance
two. Line 7 is part of `touch`, which brings a memory up to date before its rate changes. -/
def save (approx : ℕ × S × ρ × ℤ → ℤ) (now : ℕ) (s : Sim) (i : ℕ) : Sim :=
  let s1 := E.touch approx now s i 0 0 false true
  let δ := betaI E.h E.g (E.look s1 i).om - betaI E.h E.g (E.look s i).om
  (E.nbrs i).foldl (fun s a => E.prop approx now s a.1 (cut E.wd a.2 * δ) 0)
    (E.prop approx now s1 i (δ * 2 ^ (65 * E.h)) 0)

/-- Line 8 of Algorithm 4 for one position: whether the memory of `y` at the time `now` exceeds `ℓ + 1` in
magnitude. -/
def big (now : ℕ) (s : Sim) (y : ℕ) : Bool :=
  decide ((256 * E.h + 1) * 2 ^ E.g < (E.cur now (E.look s y)).natAbs)

/-- Whether the memory of `y` or of a neighbor of `y` is too large. -/
def bigNear (now : ℕ) (s : Sim) (y : ℕ) : Bool :=
  (E.nbrs y).foldl (fun b a => if b then true else E.big now s a.1) (E.big now s y)

/-- Whether the memory of some position within distance two of `i` is too large. -/
def bigNear2 (now : ℕ) (s : Sim) (i : ℕ) : Bool :=
  (E.nbrs i).foldl (fun b a => if b then true else E.bigNear now s a.1) (E.bigNear now s i)

/-- Lines 7 to 11 of Algorithm 4 for one position `i` with the save time `t`. The box treats the set `I` of
all positions with the save time `t` at once. Here they are treated one after the other, in several passes.
The result is the same:

* No time passes between these passes. So a save does not change the memories at the time `t`, and the
  memories within distance two of all positions of `I` are compared with `ℓ + 1`. If one of them is larger,
  then the program reports failure, and it does not matter that some positions of `I` were saved before.
* The number of saves is compared with `B = 2^24 H² D T` only if `t` is larger than the time of the last
  save, that is, once for every `t`, and before the first save at the time `t`.
* A position of `I` keeps the save time `t` until it is saved, and no other position gets the save time `t`.

`loop_spec` in `Passes.lean` proves that the program reports failure in the same cases as the box. -/
def visit (approx : ℕ × S × ρ × ℤ → ℤ) (B : ℕ) (c : LoopState) (t i : ℕ) : LoopState :=
  if E.bigNear2 t c.sim i || (decide (c.now < t) && decide (B < c.cnt)) then
    { c with sim := { c.sim with bad := true } }
  else ⟨E.save approx t c.sim i, cutN E.wd c.cnt + 1, t⟩

/-- One pass of the main loop: lines 5 and 6 of Algorithm 4. It takes the least key of the heap, which has the
least save time `t` and a position with this save time. Nothing happens if `t` is not less than `T`, or after
a failure. -/
def step (approx : ℕ × S × ρ × ℤ → ℤ) (B : ℕ) (c : LoopState) : LoopState :=
  c.sim.heap.head?.elim c fun a =>
    if decide (a.1 / 2 ^ (4 * E.h) < 2 ^ E.lT) && !c.sim.bad then
      E.visit approx B c (a.1 / 2 ^ (4 * E.h)) (a.1 % 2 ^ (4 * E.h))
    else c

/-- Lines 3 and 4 of Algorithm 4: the state at time zero. The positions get their entries of `r̃` one after the
other, and every sum, proposal, rate and save time is updated. In the end they are the ones for memories and
saved values zero. The list `z` has the pairs `(y, r̃_y / ρ)` for all positions `y`. -/
def start (approx : ℕ × S × ρ × ℤ → ℤ) (z : List (ℕ × ℤ)) : Sim :=
  z.foldl (fun s a => E.prop approx 0 s a.1 (cut E.wd a.2 * 2 ^ (E.g + 65 * E.h - (E.q + 8)))
    (cut E.wd a.2 * 2 ^ (E.g + 130 * E.h - (E.q + 8)))) ⟨[], [], false⟩

/-- Line 12 of Algorithm 4: the integral of the display of position `y`, closed at the time `T`. -/
def close (s : Sim) (y : ℕ) : ℤ :=
  (E.look s y).acc + betaI E.h E.g (E.look s y).om * ((2 ^ E.lT - (E.look s y).last : ℕ) : ℤ)

/-- The integral of `ν + 𝒮 ν` at position `y`. -/
def total (s : Sim) (y : ℕ) : ℤ :=
  (E.nbrs y).foldl (fun x a => (x - cut E.wd a.2 * E.close s a.1).bmod (2 ^ (E.md + 1)))
    ((E.close s y * 2 ^ (65 * E.h)).bmod (2 ^ (E.md + 1)))

/-- Line 12 of Algorithm 4: the entry of the output at the position `a.1` with `r̃ = a.2 ρ`. -/
def entry (s : Sim) (a : ℕ × ℤ) : ℤ :=
  cut (300 * E.h) (rnd (E.g + 65 * E.h + E.lT - (E.q + 8)) (E.total s a.1) + cut E.wd a.2)

/-- The condition of line 5 of Algorithm 4 is false, and there was no failure. -/
def finished (s : Sim) : Bool :=
  !s.bad && s.heap.head?.elim true fun a => !decide (a.1 / 2 ^ (4 * E.h) < 2 ^ E.lT)

/-- Lines 3 to 12 of Algorithm 4. The output is computed at the positions of the list `o`. The list `z` has all
positions. Every pass of the loop makes one save. So `B` passes, one pass for every position at the time of
the last saves, and one more pass are enough: `loop_spec` proves that the loop is then finished. -/
def main (approx : ℕ × S × ρ × ℤ → ℤ) (z o : List (ℕ × ℤ)) (B : ℕ) : Option (List ℤ) :=
  let c := (E.step approx B)^[B + z.length + 1] ⟨E.start approx z, 0, 0⟩
  if E.finished c.sim then some (o.map (E.entry c.sim)) else none

end Net

end CalcProgram

end MinCostFlowRandomizedNearLinear
