module

public import MinCostFlowRandomizedNearLinear.Paper.Section5Defs
public import MinCostFlowRandomizedNearLinear.Program.Data

/-!
# The input of Algorithm 4

How the input of Algorithm 4 is stored, which inputs are valid, and what the given approximations describe.
`Program/Section6.lean` has the contract of the program.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

/-- The input of Algorithm 4 as it is stored. -/
structure CalcInput (S ρ : Type*) where
  /-- The parameter `h`, with `N = 2^h`. -/
  h : ℕ
  /-- The parameter `D`. -/
  D : ℕ
  /-- The parameter `L`. -/
  L : ℕ
  /-- The exponent of `ε = 2^-q`. -/
  q : ℕ
  /-- The rows of `M`. -/
  rows : SparseRows
  /-- The number of columns. -/
  cols : ℕ
  /-- The given approximation of `r`, in multiples of `2^(-8 h)`. -/
  r : List ℤ
  /-- What all row rules share. -/
  par : S
  /-- The data of the rule of each row. -/
  row : List ρ

namespace CalcInput

variable {S ρ : Type*}

/-- `ε`. -/
noncomputable def ε (X : CalcInput S ρ) : ℝ := (2 ^ X.q)⁻¹

/-- The matrix `M`. -/
noncomputable def M (X : CalcInput S ρ) : Matrix (Fin X.rows.length) (Fin X.cols) ℝ :=
  X.rows.matrix _ _

/-- The hypotheses of Lemma 5.6 on the data, and "the entries of `M` are dyadic numbers with `O(h)` bits".
The relation `good` says which data of rules are allowed, and `τ` is the time of the program for the row
rules. -/
structure IsValid (good : ℕ → S → ρ → Prop) (τ : S → ℕ) (X : CalcInput S ρ) : Prop where
  /-- `h ≥ 128`. -/
  h_ge : 128 ≤ X.h
  /-- `1 ≤ D ≤ N`. -/
  D_range : 1 ≤ X.D ∧ X.D ≤ 2 ^ X.h
  /-- `1 ≤ L ≤ N`. -/
  L_range : 1 ≤ X.L ∧ X.L ≤ 2 ^ X.h
  /-- `N^-4 ≤ ε ≤ 1/16`. -/
  q_range : 4 ≤ X.q ∧ X.q ≤ 4 * X.h
  /-- There are at most `D` rows. -/
  rows_le : X.rows.length ≤ X.D
  /-- There are at most `L D` columns. -/
  cols_le : X.cols ≤ X.L * X.D
  /-- Every row has at most `L` nonzero entries, and they have at most `64 h` binary digits. -/
  rows : X.rows.IsValid X.rows.length X.cols X.L (64 * X.h)
  /-- The columns have absolute sums at most `2^-16`. -/
  col_sum : ∀ j, ∑ i, |X.M i j| ≤ (2 ^ 16)⁻¹
  /-- One number for each column. -/
  r_length : X.r.length = X.cols
  /-- The numbers have `O(h)` bits. -/
  r_le : ∀ a ∈ X.r, |a| ≤ 2 ^ (64 * X.h)
  /-- One rule for each row. -/
  row_length : X.row.length = X.rows.length
  /-- The data of the rules are allowed. -/
  row_good : ∀ a ∈ X.row, good X.h X.par a
  /-- `τ ≥ h`. -/
  le_τ : X.h ≤ τ X.par

/-- `rule` and `r` are row rules and a vector that the stored data describe: `approx` gives `u_e(z)` up to
`ε / (1024 √L)`, and the stored vector gives `r` up to `ε / 512`. -/
structure Describes (approx : ℕ × S × ρ × ℤ → ℤ) (X : CalcInput S ρ)
    (rule : Fin X.rows.length → ℝ → ℝ × ℝ) (r : Fin X.cols → ℝ) : Prop where
  /-- Every row has a row rule. -/
  isRowRule : ∀ i, IsRowRule (rule i)
  /-- The program for the rules is precise enough. -/
  approx_near : ∀ (i : Fin X.rows.length) (a : ρ), X.row[(i : ℕ)]? = some a → ∀ ζ : ℤ, |ζ| ≤ 2 ^ (1400 * X.h) →
    |(approx (X.h, X.par, a, ζ) : ℝ) / 2 ^ (8 * X.h) - (rule i (ζ / 2 ^ (1100 * X.h))).1| ≤
      X.ε / (1024 * √X.L)
  /-- The stored vector is precise enough. -/
  r_near : ∀ j : Fin X.cols, |dyadic (8 * X.h) X.r j - r j| ≤ X.ε / 512

/-- The output that the list `out` stores: its entries are multiples of `ε / (256 up(√L)²)`. -/
noncomputable def value (X : CalcInput S ρ) (out : List ℤ) (j : Fin X.cols) : ℝ :=
  out.getD j 0 * (X.ε / (256 * up √X.L ^ 2))

/-- How the input is stored. -/
def layout (A : Layout S) (B : Layout ρ) : Layout (CalcInput S ρ) :=
  (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod (SparseRows.layout.prod
    (Layout.nat.prod (Layout.int.list.prod (A.prod B.list)))))))).comap fun X =>
    (X.h, X.D, X.L, X.q, X.rows, X.cols, X.r, X.par, X.row)

end CalcInput

end MinCostFlowRandomizedNearLinear
