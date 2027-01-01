module

public import MinCostFlowRandomizedNearLinear.Paper.Section5Defs
public import MinCostFlowRandomizedNearLinear.Program.Attempts
public import MinCostFlowRandomizedNearLinear.Program.Data

/-!
# The data of the programs of Section 5

The input and the output of the algorithm of Lemma 5.3, which finds tests.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-- The number of random bits of Lemma 5.3: `128 m κ²` with `m = 64 κ` (Lemma 8.29). It is `O(h³)`. -/
def testBits (h : ℕ) : ℕ :=
  128 * (64 * kappa h) * kappa h ^ 2

/-- The input of Lemma 5.3 as it is stored. -/
structure TestInput where
  /-- The parameter `h`, with `N = 2^h`. -/
  h : ℕ
  /-- The graph. -/
  G : NetGraph
  /-- The exponents of the powers of two `a_e`. -/
  a : List ℤ

namespace TestInput

/-- The power of two `a_e` of the edge `e`. -/
noncomputable def scale (X : TestInput) (e : Fin X.G.m) : ℝ :=
  2 ^ X.a.getD e 0

/-- The assumptions of Lemma 5.3. -/
structure IsValid (X : TestInput) : Prop where
  /-- `h ≥ 64`. -/
  h_ge : 64 ≤ X.h
  /-- There is a vertex. -/
  n_pos : 1 ≤ X.G.n
  /-- The size of the graph is at most `N`. -/
  size_le : X.G.n + X.G.m ≤ 2 ^ X.h
  /-- One exponent for each edge. -/
  a_length : X.a.length = X.G.m
  /-- `N^-20 ≤ a_e ≤ N^20`. -/
  a_range : ∀ x ∈ X.a, |x| ≤ 20 * X.h

/-- How the input is stored. -/
def layout : Layout TestInput :=
  (Layout.nat.prod (NetGraph.layout.prod Layout.int.list)).comap fun X => (X.h, X.G, X.a)

end TestInput

/-- The output of Lemma 5.3 as it is stored. -/
structure TestOutput where
  /-- The vertices of every test. -/
  tests : List (List ℕ)
  /-- For every vertex the tests that contain it. -/
  member : List (List ℕ)
  /-- For every edge `e` the tests `S` with `e ∈ ∂S`. -/
  crossing : List (List ℕ)

namespace TestOutput

/-- The test `S_j`. -/
def test (T : TestOutput) (n : ℕ) (j : Fin T.tests.length) : Finset (Fin n) :=
  vertexSet n T.tests[j]

/-- `T` is a list of tests of the graph with fewer than `2 n` tests, every vertex lies in at most `κ`
tests, and the lists of `T` are right. -/
structure IsTestList (T : TestOutput) (X : TestInput) : Prop where
  /-- All entries of the list are tests. -/
  isTest : ∀ j, IsTest X.G.graph (T.test X.G.n j)
  /-- The number of tests is less than twice the number of vertices. -/
  length_lt : T.tests.length < 2 * X.G.n
  /-- A test lists each of its vertices once. -/
  tests_nodup : ∀ S ∈ T.tests, S.Nodup ∧ ∀ v ∈ S, v < X.G.n
  /-- One list of tests for each vertex. -/
  member_length : T.member.length = X.G.n
  /-- The tests that contain a vertex. There are at most `κ`. -/
  member : ∀ l ∈ T.member, l.Nodup ∧ l.length ≤ kappa X.h ∧ ∀ j ∈ l, j < T.tests.length
  /-- The lists of the vertices and the lists of the tests agree. -/
  mem_member : ∀ (v : Fin X.G.n) (j : Fin T.tests.length),
    (j : ℕ) ∈ T.member.getD v [] ↔ v ∈ T.test X.G.n j
  /-- One list of tests for each edge. -/
  crossing_length : T.crossing.length = X.G.m
  /-- A list of tests has no repetition. -/
  crossing_nodup : ∀ l ∈ T.crossing, l.Nodup ∧ ∀ j ∈ l, j < T.tests.length
  /-- The tests that an edge crosses. -/
  mem_crossing : ∀ (e : Fin X.G.m) (j : Fin T.tests.length),
    (j : ℕ) ∈ T.crossing.getD e [] ↔ e ∈ boundary X.G.graph (T.test X.G.n j)

/-- How the output is stored. -/
def layout : Layout TestOutput :=
  (Layout.nat.list.list.prod (Layout.nat.list.list.prod Layout.nat.list.list)).comap fun T =>
    (T.tests, T.member, T.crossing)

end TestOutput

end MinCostFlowRandomizedNearLinear
