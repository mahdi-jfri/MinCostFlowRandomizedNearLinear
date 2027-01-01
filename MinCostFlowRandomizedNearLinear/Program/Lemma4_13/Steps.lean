module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Scatter
public import MinCostFlowRandomizedNearLinear.Program.Section4Data
public import MinCostFlowRandomizedNearLinear.Program.Section6

/-!
# Lemma 4.13: the steps of Algorithm 3 as functions

All numbers are integers in multiples of a power of two. The split graph has the vertices
`0, …, n + k`, and the private vertex of arc `i` is `n + 1 + i`. The edge `(i, +)` has the number `2 i`,
and `(i, -)` has the number `2 i + 1`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

/-! ## The edges -/

/-- The arc of the edge `e`. -/
def arcAt (A : StoredInstance) (e : ℕ) : ℕ × ℕ × ℕ × ℤ := A.arcs.getD (e / 2) (0, 0, 0, 0)

/-- Whether `e` is an edge `(i, +)`. -/
def isPlus (e : ℕ) : Bool := decide (e / 2 * 2 = e)

/-- The private vertex of the edge `e`, which is its tail. -/
def srcOf (A : StoredInstance) (e : ℕ) : ℕ := A.n + 1 + e / 2

/-- The head of the edge `e`. -/
def tgtOf (A : StoredInstance) (e : ℕ) : ℕ := if isPlus e then (arcAt A e).2.1 else (arcAt A e).1

/-- The scaled reduced cost `s_e` in multiples of `N^-22`. -/
def costOf (A : StoredInstance) (j : ℕ) (p : List ℤ) (e : ℕ) : ℤ :=
  ((if isPlus e then (arcAt A e).2.2.2 * 2 ^ (17 * A.h) else 0) -
    (p.getD (tgtOf A e) 0 - p.getD (srcOf A e) 0)) * 2 ^ j

/-- The number `γ y⁰_e - X_e` in multiples of `N^-22`. The sums of these numbers over the edges that cross a
test give `(γ d - B_s X)(S_j)`, since `d = B_s y⁰`. -/
def flowOf (A : StoredInstance) (j : ℕ) (s : ℤ) (e : ℕ) : ℤ :=
  ((arcAt A e).2.2.1 : ℤ) * 2 ^ (j + (12 * A.h - 1)) - ((-s).toNat : ℤ)

/-- The number `c` with `a_e = 2^-c`. -/
def expOf (A : StoredInstance) (s : ℤ) : ℕ :=
  Nat.size (1 * 2 ^ (22 * A.h) + s.toNat - 1) - 22 * A.h

/-- What is stored for an edge: tail, head, `s_e`, `γ y⁰_e - X_e` and the exponent of `a_e`. -/
abbrev EdgeData : Type := ℕ × ℕ × ℤ × ℤ × ℕ

/-- The data of the edge `e`. -/
def edgeData (A : StoredInstance) (j : ℕ) (p : List ℤ) (e : ℕ) : EdgeData :=
  (srcOf A e, tgtOf A e, costOf A j p e, flowOf A j (costOf A j p e) e, expOf A (costOf A j p e))

/-- The data of all edges. -/
def edgeList (A : StoredInstance) (j : ℕ) (p : List ℤ) : List EdgeData :=
  (List.range (2 * A.k)).map (edgeData A j p)

/-! ## The tests -/

/-- An edge between vertices less than `N`. -/
def toEdge (N : ℕ) (e : ℕ × ℕ) : Option (Fin N × Fin N) :=
  if h : e.1 < N ∧ e.2 < N then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none

/-- The input of Lemma 5.3. -/
def testInput (A : StoredInstance) (E : List EdgeData) : TestInput where
  h := A.h
  G := ⟨A.n + 1 + A.k, (E.map fun e => (e.1, e.2.1)).filterMap (toEdge (A.n + 1 + A.k))⟩
  a := E.map fun e => -(e.2.2.2.2 : ℤ)

/-- The second line of Algorithm 3: some `a_e` is less than `N^-20`. -/
def failed (A : StoredInstance) (E : List EdgeData) : Bool :=
  E.foldl (fun s e => if s then true else decide (20 * A.h < e.2.2.2.2)) false

/-- Whether `i` is in the list `l`. -/
def memList (i : ℕ) (l : List ℕ) : Bool :=
  l.foldl (fun s y => if s then true else decide (y = i)) false

/-- The tests that the edge `e` crosses, each with the sign of the entry of the incidence matrix: `true`
if the tail of `e` is in the test. -/
def signRow (E : List EdgeData) (T : TestOutput) (e : ℕ) : List (ℕ × Bool) :=
  (T.crossing.getD e []).map fun i =>
    (i, memList i (T.member.getD (E.getD e (0, 0, 0, 0, 0)).1 []))

/-- The signed tests of all edges. -/
def signRows (A : StoredInstance) (E : List EdgeData) (T : TestOutput) : List (List (ℕ × Bool)) :=
  (List.range (2 * A.k)).map (signRow E T)

/-! ## The numbers of the tests -/

/-- The scales `a_e` in multiples of `N^-20`, for the tests that `e` crosses. -/
def scalePairs (A : StoredInstance) (E : List EdgeData) (R : List (List (ℕ × Bool))) :
    List (ℕ × ℤ) :=
  ((List.range (2 * A.k)).map fun e => (R.getD e []).map fun a =>
    (a.1, ((1 * 2 ^ (20 * A.h - (E.getD e (0, 0, 0, 0, 0)).2.2.2.2) : ℕ) : ℤ))).flatten

/-- The numbers `± (γ y⁰_e - X_e)` for the tests that `e` crosses. -/
def flowPairs (A : StoredInstance) (E : List EdgeData) (R : List (List (ℕ × Bool))) : List (ℕ × ℤ) :=
  ((List.range (2 * A.k)).map fun e => (R.getD e []).map fun a =>
    (a.1, if a.2 then -(E.getD e (0, 0, 0, 0, 0)).2.2.2.1 else (E.getD e (0, 0, 0, 0, 0)).2.2.2.1)).flatten

/-- The numbers `b_j` with `V_j = 2^(16 + b_j) N^-20`, for `m` tests. -/
def scaleExps (A : StoredInstance) (E : List EdgeData) (R : List (List (ℕ × Bool))) (m : ℕ) : List ℕ :=
  (scatter m (scalePairs A E R)).map fun z => Nat.size (z.natAbs - 1)

/-! ## The price calculation -/

/-- The exponent of `κ`. -/
def kappaExp (h : ℕ) : ℕ := Nat.size (256 * h - 1)

/-- The exponent of `Q`. -/
def bigQExp (h : ℕ) : ℕ := (69 + 5 * kappaExp h) / 2 * 2

/-- The input of Lemma 5.6. -/
def calcInput (A : StoredInstance) (E : List EdgeData) (R : List (List (ℕ × Bool))) (b : List ℕ)
    (m : ℕ) : CalcInput ℕ ℤ where
  h := 256 * A.h
  D := A.k * 2 ^ 18
  L := 1 * 2 ^ (kappaExp A.h + 1)
  q := 28 + bigQExp A.h
  rows := (List.range (2 * A.k)).map fun e => (R.getD e []).map fun a =>
    (a.1, a.2, (E.getD e (0, 0, 0, 0, 0)).2.2.2.2 + 16 + b.getD a.1 0 - 20 * A.h)
  cols := m
  r := (List.range m).map fun i =>
    (scatter m (flowPairs A E R)).getD i 0 * 2 ^ (2046 * A.h - (16 + b.getD i 0))
  par := A.h
  row := E.map fun e => e.2.2.1

/-! ## The new prices -/

/-- `(1 - α) Q v_i / (γ V_i)` in multiples of `N^-12`, where `v` is the vector that `out` stores. -/
def priceStep (A : StoredInstance) (j : ℕ) (b : List ℕ) (out : List ℤ) (i : ℕ) : ℤ :=
  let z := out.getD i 0 *
    2 ^ (42 * A.h - (68 + (kappaExp A.h + 2) / 2 * 2 + j + b.getD i 0))
  z * 2 ^ 16 - z

/-- The new prices before they are grounded. `W` holds the numbers `priceStep`. -/
def rawPrices (A : StoredInstance) (p : List ℤ) (T : TestOutput) (W : List ℤ) : List ℤ :=
  (List.range (A.n + 1 + A.k)).map fun v =>
    (T.member.getD v []).foldl (fun s i => s + W.getD i 0) (p.getD v 0)

/-- Ground the prices at the root `n`. -/
def groundPrices (A : StoredInstance) (P : List ℤ) : List ℤ :=
  (List.range (A.n + 1 + A.k)).map fun v => P.getD v 0 - P.getD A.n 0

/-- The steps after the price calculation. -/
def finalPrices (A : StoredInstance) (j : ℕ) (p : List ℤ) (T : TestOutput) (b : List ℕ)
    (out : List ℤ) : List ℤ :=
  groundPrices A (rawPrices A p T
    ((List.range T.tests.length).map (priceStep A j b out)))

/-- **Algorithm 3**, for programs `F₁` of Lemma 5.3 and `F₂` of Lemma 5.6. -/
def priceChange (F₁ : TestInput × List Bool → TestOutput) (F₂ : CalcInput ℕ ℤ → Option (List ℤ))
    (x : (StoredInstance × ℕ × List ℤ) × List Bool) : Option (List ℤ) :=
  let A := x.1.1
  let E := edgeList A x.1.2.1 x.1.2.2
  if failed A E then none else
    let T := F₁ (testInput A E, x.2)
    let R := signRows A E T
    let b := scaleExps A E R T.tests.length
    (F₂ (calcInput A E R b T.tests.length)).map (finalPrices A x.1.2.1 x.1.2.2 T b)

end MinCostFlowRandomizedNearLinear.Lemma4_13
