module

public import Mathlib.Data.Matrix.Mul
public import MinCostFlowRandomizedNearLinear.Program.Compose
public import MinCostFlowRandomizedNearLinear.Statement.Problem

/-!
# How the programs store numbers, graphs and matrices

The programs of the paper work with dyadic numbers. We store a dyadic number as an integer together with
an exponent that the program knows: the integer `a` stands for `a / 2^s`. A graph is a list of edges, and
a sparse matrix is the list of the nonzero entries of each row.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-- Entry `i` of the vector of dyadic numbers that the list `l` stores with the exponent `s`. -/
noncomputable def dyadic (s : ℕ) (l : List ℤ) (i : ℕ) : ℝ :=
  (l.getD i 0 : ℝ) / 2 ^ s

/-! ## Graphs -/

/-- A directed multigraph with the vertices `0, …, n - 1`, given by the list of its edges. Each edge is a
pair of its tail and its head. -/
structure NetGraph where
  /-- The number of vertices. -/
  n : ℕ
  /-- The edges. -/
  edges : List (Fin n × Fin n)

namespace NetGraph

/-- The number of edges. -/
abbrev m (G : NetGraph) : ℕ := G.edges.length

/-- The graph. -/
def graph (G : NetGraph) : DirectedMultigraph (Fin G.n) (Fin G.m) where
  src e := G.edges[e].1
  tgt e := G.edges[e].2

/-- A graph is stored as its number of vertices and its list of edges. -/
def layout : Layout NetGraph :=
  (Layout.nat.prod (Layout.nat.prod .nat).list).comap fun G =>
    (G.n, G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))

end NetGraph

/-- The vertices with the numbers in the list `l`. -/
def vertexSet (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => (v : ℕ) ∈ l

/-! ## Sparse matrices -/

/-- The rows of a sparse matrix whose nonzero entries are signed powers of two. Row `i` is a list of
triples `(j, negative, e)`. Each stands for the entry `2^-e` or `-2^-e` in column `j`. -/
abbrev SparseRows : Type := List (List (ℕ × Bool × ℕ))

namespace SparseRows

/-- The value of an entry. -/
noncomputable def value (a : ℕ × Bool × ℕ) : ℝ :=
  (if a.2.1 then -1 else 1) / 2 ^ a.2.2

/-- The matrix with `R` rows and `C` columns. -/
noncomputable def matrix (M : SparseRows) (R C : ℕ) : Matrix (Fin R) (Fin C) ℝ :=
  fun i j => (((M.getD i []).filter fun a => a.1 = (j : ℕ)).map value).sum

/-- The list describes a matrix with `R` rows, `C` columns, at most `L` nonzero entries per row, and
entries of magnitude at least `2^-e`. -/
structure IsValid (M : SparseRows) (R C L e : ℕ) : Prop where
  /-- There are `R` rows. -/
  length_eq : M.length = R
  /-- The columns are less than `C`. -/
  col_lt : ∀ row ∈ M, ∀ a ∈ row, a.1 < C
  /-- A row lists every column at most once. -/
  nodup : ∀ row ∈ M, (row.map Prod.fst).Nodup
  /-- A row has at most `L` entries. -/
  row_length : ∀ row ∈ M, row.length ≤ L
  /-- The exponents are at most `e`. -/
  exp_le : ∀ row ∈ M, ∀ a ∈ row, a.2.2 ≤ e

/-- A sparse matrix is stored as a list of lists. -/
def layout : Layout SparseRows :=
  (Layout.nat.prod (Layout.bool.prod .nat)).list.list

end SparseRows

end MinCostFlowRandomizedNearLinear
