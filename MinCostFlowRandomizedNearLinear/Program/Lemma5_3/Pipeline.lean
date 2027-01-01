module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Search
public import MinCostFlowRandomizedNearLinear.Program.Section5Data
public import MinCostFlowRandomizedNearLinear.Program.Section8

/-!
# Lemma 5.3: the algorithm

The algorithm of Lemma 5.3 as a function on lists. The function `tree` is the program of Lemma 8.29. The
algorithm finds the components, gives every component numbers of its own, runs `tree` on every component
with at least two vertices, always with the same random bits, and reads the tests off the trees.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

/-! ## The components -/

section Components

variable (X : TestInput)

/-- The ends of the edges. -/
def ends : List (ℕ × ℕ) := X.G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))

/-- The neighbors of every vertex. -/
def nbrs : List (List ℕ) := bucket X.G.n ((ends X).flatMap fun e => [(e.1, e.2), (e.2, e.1)])

/-- The label of every vertex. Two vertices of the same component have the same label. -/
def labs : List ℕ := labels X.G.n (nbrs X)

/-- For every label the vertices with this label. -/
def comps : List (List ℕ) := bucket X.G.n ((List.range X.G.n).map fun v => ((labs X).getD v 0, v))

/-- For every vertex a list with one entry, its number in its component. -/
def places : List (List ℕ) :=
  bucket X.G.n ((comps X).flatMap fun vs => (List.range vs.length).map fun i => (vs.getD i 0, i))

/-- The integral weight `w_e = N^20 a_e`. -/
def edgeWeight (e : ℕ) : ℕ := 2 ^ ((20 * X.h : ℕ) + X.a.getD e 0 : ℤ).natAbs

/-- The label of the edge `e`, its ends in the numbers of the component, and its weight. -/
def edgeData (e : ℕ) : ℕ × ((ℕ × ℕ) × ℕ) :=
  ((labs X).getD ((ends X).getD e (0, 0)).1 0,
    ((((places X).getD ((ends X).getD e (0, 0)).1 []).headD 0,
      ((places X).getD ((ends X).getD e (0, 0)).2 []).headD 0), edgeWeight X e))

/-- For every label the edges of the component, without loops. -/
def compEdges : List (List ((ℕ × ℕ) × ℕ)) :=
  bucket X.G.n ((List.range (ends X).length).filterMap fun e =>
    if decide (((ends X).getD e (0, 0)).1 = ((ends X).getD e (0, 0)).2) then none else some (edgeData X e))

end Components

/-- The input of Lemma 8.29 with `nv` vertices and the edges and weights in the list `es`. -/
def cutInput (κ nv : ℕ) (es : List ((ℕ × ℕ) × ℕ)) : CutInput where
  κ := κ
  rounds := 64 * κ
  G := ⟨nv, if h : ∀ x ∈ es, x.1.1 < nv ∧ x.1.2 < nv then
    es.attach.map fun x => (⟨x.1.1.1, (h x.1 x.2).1⟩, ⟨x.1.1.2, (h x.1 x.2).2⟩) else []⟩
  w := es.map Prod.snd

/-! ## The tests of one tree -/

/-- One step upwards in a tree. The state is the current node and the list of all nodes before it. -/
def pathStep (par : List (Option ℕ)) (s : Option ℕ × List ℕ) : Option ℕ × List ℕ :=
  if s.1.isSome then (par.getD (s.1.getD 0) none, s.1.getD 0 :: s.2) else s

/-- The nodes above the leaf `v`, when there are at most `κ + 1` of them, from the leaf upwards. -/
def nodePath (κ : ℕ) (par : List (Option ℕ)) (v : ℕ) : List ℕ :=
  ((List.range (κ + 1)).foldl (fun s _ => pathStep par s) (some v, [])).2.reverse

/-- For every node the leaves below it. The leaf `v` has the name `vs[v]`. -/
def nodeLeaves (κ : ℕ) (vs : List ℕ) (par : List (Option ℕ)) : List (List ℕ) :=
  bucket par.length ((List.range vs.length).flatMap fun v =>
    (nodePath κ par v).map fun x => (x, vs.getD v 0))

/-- The leaf sets of all nonroot nodes. -/
def treeTests (κ : ℕ) (vs : List ℕ) (par : List (Option ℕ)) : List (List ℕ) :=
  (List.range par.length).filterMap fun x =>
    if (par.getD x none).isSome then some ((nodeLeaves κ vs par).getD x []) else none

/-! ## The whole algorithm -/

section Output

variable (tree : CutInput × List Bool → List (Option ℕ)) (X : TestInput) (β : List Bool)

/-- The input of Lemma 8.29 for the component with the label `c`. -/
def compInput (c : ℕ) : CutInput :=
  cutInput (kappa X.h) ((comps X).getD c []).length ((compEdges X).getD c [])

/-- The tests of the component with the label `c`. "A component with one vertex needs no tests." -/
def compTests (c : ℕ) : List (List ℕ) :=
  if decide (1 < ((comps X).getD c []).length) then
    treeTests (kappa X.h) ((comps X).getD c []) (tree (compInput X c, β))
  else []

/-- All tests. -/
def allTests : List (List ℕ) := (List.range X.G.n).flatMap (compTests tree X β)

/-- For every vertex the tests that contain it. -/
def memberLists (n : ℕ) (tests : List (List ℕ)) : List (List ℕ) :=
  bucket n ((List.range tests.length).flatMap fun j => (tests.getD j []).map fun v => (v, j))

/-- The entries that are in exactly one of two lists. -/
def symmDiffList (l l' : List ℕ) : List ℕ :=
  (l.filter fun j => decide (j ∉ l')) ++ l'.filter fun j => decide (j ∉ l)

/-- "The tests crossed by an edge are found by comparing the lists of tests of its two ends." -/
def crossingLists (E : List (ℕ × ℕ)) (member : List (List ℕ)) : List (List ℕ) :=
  E.map fun e => symmDiffList (member.getD e.1 []) (member.getD e.2 [])

/-- The output of the algorithm. -/
def testOutput : TestOutput where
  tests := allTests tree X β
  member := memberLists X.G.n (allTests tree X β)
  crossing := crossingLists (ends X) (memberLists X.G.n (allTests tree X β))

end Output

end TestProgram

end MinCostFlowRandomizedNearLinear
