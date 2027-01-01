module

public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MinCostFlowRandomizedNearLinear.Paper.Section5Defs

/-!
# The deterministic price calculation (Section 6): definitions

Definitions 6.1, 6.2, 6.4, 6.5, 6.7, 6.10, 6.12, 6.14 and 6.18.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

/-! ## Column trees -/

/-- A rooted binary tree whose leaves are labelled by rows. The labels of a column tree are distinct,
so a node of the tree is determined by its subtree, and we use the subtree as the node. -/
inductive RowTree (R : Type*)
  /-- The leaf of row `i`. -/
  | leaf (i : R)
  /-- A node with two children. -/
  | node (a b : RowTree R)
  deriving DecidableEq

namespace RowTree

variable {R : Type*} [DecidableEq R]

/-- The rows at the leaves. -/
def rows : RowTree R → Finset R
  | leaf i => {i}
  | node a b => a.rows ∪ b.rows

/-- The nodes of the tree, as subtrees. The tree itself is the root. -/
def nodes : RowTree R → Finset (RowTree R)
  | leaf i => {leaf i}
  | node a b => insert (node a b) (a.nodes ∪ b.nodes)

/-- The mass of a node for the column `v`: the sum of the squares of the entries at its leaves. -/
def mass (v : R → ℝ) (x : RowTree R) : ℝ :=
  ∑ i ∈ x.rows, v i ^ 2

/-- `x'` is the parent of `x`. -/
def IsParent (x' x : RowTree R) : Prop :=
  ∃ a b, x' = node a b ∧ (x = a ∨ x = b)

instance (x' x : RowTree R) : Decidable (IsParent x' x) :=
  match x' with
  | leaf _ => isFalse (by rintro ⟨a, b, h, -⟩; cases h)
  | node a b => decidable_of_iff (x = a ∨ x = b)
      ⟨fun h => ⟨a, b, rfl, h⟩, by rintro ⟨_, _, h, h'⟩; cases h; exact h'⟩

end RowTree

/-- One step of Definition 6.2: two nodes `a`, `b` of least mass among the nodes without a parent get
a common parent. -/
def MergeStep {R : Type*} [DecidableEq R] (v : R → ℝ) (s s' : Multiset (RowTree R)) : Prop :=
  ∃ a b rest, s = a ::ₘ b ::ₘ rest ∧ s' = RowTree.node a b ::ₘ rest ∧
    ∀ x ∈ rest, a.mass v ≤ x.mass v ∧ b.mass v ≤ x.mass v

/-- `T` is a tree of the column `v` (Definition 6.2): it is built from one leaf for each nonzero entry
by merging two nodes of least mass until one is left. The paper does not say how ties are broken, so
a column can have several trees. -/
def IsColumnTree {R : Type*} [Fintype R] [DecidableEq R] (v : R → ℝ) (T : RowTree R) : Prop :=
  Relation.ReflTransGen (MergeStep v)
    ((Finset.univ.filter fun i => v i ≠ 0).val.map RowTree.leaf) {T}

/-! ## The setting -/

/-- The input of Lemma 5.6 and the trees of the columns: what Definition 6.1 fixes. -/
structure CalcData (R C : Type*) where
  /-- The parameter `h`, with `N = 2^h`. -/
  h : ℕ
  /-- The parameter `D`. -/
  D : ℕ
  /-- The parameter `L`. -/
  L : ℕ
  /-- The parameter `ε`. -/
  ε : ℝ
  /-- The matrix `M`. -/
  M : Matrix R C ℝ
  /-- The vector `r` on the columns. -/
  r : C → ℝ
  /-- The row rules. -/
  rule : R → ℝ → ℝ × ℝ
  /-- The tree of each nonzero column, and `none` for a zero column. -/
  tree : C → Option (RowTree R)

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

/-- The hypotheses of Lemma 5.6 on its input. -/
structure IsValid (X : CalcData R C) : Prop where
  /-- `h ≥ 128`. -/
  h_ge : 128 ≤ X.h
  /-- `1 ≤ D ≤ N`. -/
  D_range : 1 ≤ X.D ∧ X.D ≤ 2 ^ X.h
  /-- `1 ≤ L ≤ N`. -/
  L_range : 1 ≤ X.L ∧ X.L ≤ 2 ^ X.h
  /-- `ε` is a power of two. -/
  ε_powTwo : IsPowTwo X.ε
  /-- `N^-4 ≤ ε ≤ 1/16`. -/
  ε_range : ((2 ^ X.h) ^ 4)⁻¹ ≤ X.ε ∧ X.ε ≤ 1 / 16
  /-- There are at most `D` rows. -/
  rows_le : Fintype.card R ≤ X.D
  /-- There are at most `L D` columns. -/
  cols_le : Fintype.card C ≤ X.L * X.D
  /-- Every row has at most `L` nonzero entries. -/
  row_entries : ∀ i, (Finset.univ.filter fun j => X.M i j ≠ 0).card ≤ X.L
  /-- The nonzero entries are signed powers of two. -/
  entry : ∀ i j, X.M i j ≠ 0 → IsPowTwo |X.M i j|
  /-- The columns have absolute sums at most `2^-16`. -/
  col_sum : ∀ j, ∑ i, |X.M i j| ≤ (2 ^ 16)⁻¹
  /-- Every row has a row rule. -/
  isRowRule : ∀ i, IsRowRule (X.rule i)
  /-- `tree j` is a tree of column `j`, if the column is not zero. -/
  tree_some : ∀ j T, X.tree j = some T → IsColumnTree (fun i => X.M i j) T
  /-- `tree j` is `none` exactly for the zero columns. -/
  tree_none : ∀ j, X.tree j = none ↔ ∀ i, X.M i j = 0

variable (X : CalcData R C)

/-- `H = up(√L)` (Definition 6.1). -/
noncomputable def H : ℝ :=
  up √X.L

/-- The nodes of all trees, each with its column. -/
def nodes : Finset (C × RowTree R) :=
  Finset.univ.biUnion fun j => (X.tree j).elim ∅ fun T => T.nodes.image fun x => (j, x)

/-- The type of tree nodes. -/
abbrev Node : Type _ := X.nodes

/-- `p_x`, the least power of two whose square is at least the mass of `x` (Definition 6.2). -/
noncomputable def p (x : X.Node) : ℝ :=
  up √(x.1.2.mass fun i => X.M i x.1.1)

/-- `x'` is the parent of `x`: they lie in the tree of the same column. -/
def IsParent (x' x : X.Node) : Prop :=
  x'.1.1 = x.1.1 ∧ x'.1.2.IsParent x.1.2

/-- `x` is the root of the tree of column `j`. -/
def IsRoot (x : X.Node) (j : C) : Prop :=
  x.1.1 = j ∧ X.tree j = some x.1.2

/-- The rows of the enlarged matrix: an input for every row of `M`, and every tree node. -/
abbrev Rows : Type _ := R ⊕ X.Node

/-- The columns of the enlarged matrix: an output for every column of `M`, and every tree node. -/
abbrev Cols : Type _ := C ⊕ X.Node

/-- The positions: the rows and the columns of the enlarged matrix (Definition 6.4). -/
abbrev Pos : Type _ := X.Rows ⊕ X.Cols

open Classical in
/-- The enlarged matrix `A` (Definition 6.4). -/
noncomputable def A : Matrix X.Rows X.Cols ℝ
  | .inl _, .inl _ => 0
  | .inl i, .inr x => if x.1.2 = .leaf i then SignType.sign (X.M i x.1.1) / (16 * X.H) else 0
  | .inr x, .inr x' =>
      if x = x' then -(1 / 16) else if X.IsParent x' x then X.p x / (16 * X.p x') else 0
  | .inr x, .inl j => if X.IsRoot x j then X.p x else 0

/-- The extension `ŷ` of a vector on the rows of `M` (Definition 6.5). -/
noncomputable def extRow (y : R → ℝ) : X.Rows → ℝ
  | .inl i => X.H * y i
  | .inr x => 1 / X.p x * ∑ i ∈ x.1.2.rows, X.M i x.1.1 * y i

/-- The extension `π̂` of a vector on the columns of `M` (Definition 6.5). -/
noncomputable def extCol (π : C → ℝ) : X.Cols → ℝ
  | .inl j => X.H ^ 2 * π j
  | .inr x => 16 * X.H ^ 2 * X.p x * π x.1.1

/-! ## The local rule -/

/-- The matrix `𝒮 = (0, A; -Aᵀ, 0)` (Definition 6.7). -/
noncomputable def skew : Matrix X.Pos X.Pos ℝ :=
  Matrix.fromBlocks 0 X.A (-X.Aᵀ) 0

/-- `r̂`, which is `r` on the outputs and zero elsewhere (Definition 6.7). -/
def rhat : X.Pos → ℝ :=
  Sum.elim 0 (Sum.elim X.r 0)

/-- `ν + ℒ(ν) = ν + 𝒮 ν + r̂` (Definition 6.7). -/
noncomputable def firstSum (ν : X.Pos → ℝ) : X.Pos → ℝ :=
  ν + X.skew *ᵥ ν + X.rhat

/-- The argument `z_i = (ν + ℒ(ν))_i / H` of the row rule of row `i` (Definition 6.7). -/
noncomputable def arg (ν : X.Pos → ℝ) (i : R) : ℝ :=
  X.firstSum ν (.inl (.inl i)) / X.H

/-- The proposals `U` (Definition 6.7). -/
noncomputable def U (ν : X.Pos → ℝ) : X.Pos → ℝ
  | .inl (.inl i) => X.H * (X.rule i (X.arg ν i)).1
  | x => X.firstSum ν x

/-- The proposals `W` (Definition 6.7). -/
noncomputable def W (ν : X.Pos → ℝ) : X.Pos → ℝ
  | .inl (.inl i) => X.H * (X.rule i (X.arg ν i)).2
  | _ => 0

/-- The ideal rates `F = ℒ(U) - W` (Definition 6.7). -/
noncomputable def F (ν : X.Pos → ℝ) : X.Pos → ℝ :=
  X.skew *ᵥ X.U ν + X.rhat - X.W ν

/-! ## Rounded rates and the trajectory -/

/-- `ℓ = 256 h` (Definition 6.10). -/
def ell : ℕ :=
  256 * X.h

/-- `R = 2^ℓ` (Definition 6.10). -/
def bigR : ℝ :=
  2 ^ X.ell

/-- `ρ = ε / 256` (Definition 6.10). -/
noncomputable def ρ : ℝ :=
  X.ε / 256

/-- `T = up(1024 ℓ / ε)` (Definition 6.10). -/
noncomputable def T : ℝ :=
  up (1024 * X.ell / X.ε)

/-- The display function `β`, the odd function with `β(x) = min{R, 2^⌊x⌋ (1 + x - ⌊x⌋) - 1}` for
`x ≥ 0` (Definition 6.10). -/
noncomputable def β (x : ℝ) : ℝ :=
  SignType.sign x * min X.bigR (2 ^ ⌊|x|⌋₊ * (1 + |x| - ⌊|x|⌋₊) - 1)

/-- `Φ(x) = ∫_0^x β` (Definition 6.10). -/
noncomputable def Φ (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, X.β ξ

/-- `ρ` times the nearest integer to `x / ρ`: rounding to a nearest multiple of `ρ`. -/
noncomputable def nearest (x : ℝ) : ℝ :=
  round (x / X.ρ) * X.ρ

end CalcData

/-- The rounded values that Definition 6.12 lets the algorithm choose: `r̃` on the outputs, and `Ũ_i`
at an input `i` as a function of the argument `z_i`. -/
structure Rounding (X : CalcData R C) where
  /-- `r̃` on the outputs. -/
  r : C → ℝ
  /-- `Ũ_i` as a function of `z_i`. -/
  u : R → ℝ → ℝ
  /-- `r̃` consists of multiples of `ρ`. -/
  r_grid : ∀ j, OnGrid X.ρ (r j)
  /-- `|r̃ - r| ≤ ρ`. -/
  r_near : ∀ j, |r j - X.r j| ≤ X.ρ
  /-- `Ũ_i` is a multiple of `ρ`. -/
  u_grid : ∀ i z, OnGrid X.ρ (u i z)
  /-- `|Ũ_i - U_i| ≤ ρ`. -/
  u_near : ∀ i z, |u i z - X.H * (X.rule i z).1| ≤ X.ρ

/-- A state of the trajectory (Definition 6.14): the memories, the saved values, and the tick at which
each position was last saved, which is `0` if it was never saved. A tick has length `R^-4`. -/
structure TrajState (X : CalcData R C) where
  /-- The memories `m`. -/
  mem : X.Pos → ℝ
  /-- The saved values `ω`. -/
  saved : X.Pos → ℝ
  /-- The ticks of the last saves. -/
  last : X.Pos → ℕ

namespace CalcData

variable (X : CalcData R C) (Y : Rounding X)

/-- `r̃` as a vector on the positions, zero outside the outputs (Definition 6.12). -/
def rtilde : X.Pos → ℝ :=
  Sum.elim 0 (Sum.elim Y.r 0)

/-- `Ũ` (Definition 6.12). -/
noncomputable def Utilde (ν : X.Pos → ℝ) : X.Pos → ℝ
  | .inl (.inl i) => Y.u i (X.arg ν i)
  | x => (ν + X.skew *ᵥ ν + X.rtilde Y) x

/-- `W̃` (Definition 6.12). -/
noncomputable def Wtilde (ν : X.Pos → ℝ) : X.Pos → ℝ
  | .inl (.inl i) => X.H * X.arg ν i - Y.u i (X.arg ν i)
  | _ => 0

/-- The memory rates `ϱ` (Definition 6.12). -/
noncomputable def rate (ν : X.Pos → ℝ) : X.Pos → ℝ :=
  fun x => X.nearest ((X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x) -
    65 / 64 * X.ε * SignType.sign (ν x)

/-- The length `R^-4` of a tick (Definition 6.14). -/
noncomputable def tick : ℝ :=
  (X.bigR ^ 4)⁻¹

/-- The number of ticks in `[0, T]`. -/
noncomputable def ticks : ℕ :=
  ⌊X.T / X.tick⌋₊

/-- The displays `ν_i = β(ω_i)` of a state (Definition 6.14). -/
noncomputable def display (s : TrajState X) : X.Pos → ℝ :=
  fun x => X.β (s.saved x)

/-- The two conditions for a save (Definition 6.14) of position `x` at tick `n`, when its memory is
`m`: `|m - ω| ≥ 1/256` or `(t - t_x) (1 + |ν_x|) ≥ 1/256`. -/
def MustSave (s : TrajState X) (n : ℕ) (m : ℝ) (x : X.Pos) : Prop :=
  1 / 256 ≤ |m - s.saved x| ∨
    1 / 256 ≤ ((n : ℝ) - s.last x) * X.tick * (1 + |X.display s x|)

open Classical in
/-- The trajectory (Definition 6.14): the state at tick `n`, after the saves of this tick. Rates change
only at saves, and saves happen only at ticks. So during the tick after `n` the memories move with the
constant rates of the displays at tick `n`. -/
noncomputable def traj : ℕ → TrajState X
  | 0 => { mem := 0, saved := 0, last := 0 }
  | n + 1 =>
      let s := traj n
      let m := fun x => s.mem x + X.tick * X.rate Y (X.display s) x
      { mem := m
        saved := fun x => if X.MustSave s (n + 1) (m x) x then m x else s.saved x
        last := fun x => if X.MustSave s (n + 1) (m x) x then n + 1 else s.last x }

/-- The displays `ν(t)` during the tick that starts at tick `n`. -/
noncomputable def ν (n : ℕ) : X.Pos → ℝ :=
  X.display (X.traj Y n)

/-- The integral of a quantity over `[0, t₀]`, where `t₀` is tick `n₀`, for a quantity `f` that is
constant during every tick. -/
noncomputable def integral (n₀ : ℕ) (f : ℕ → ℝ) : ℝ :=
  X.tick * ∑ n ∈ Finset.range n₀, f n

/-- The averaged displays `ν̄` (Definition 6.18). -/
noncomputable def avgDisplay (x : X.Pos) : ℝ :=
  X.integral X.ticks (fun n => X.ν Y n x) / X.T

/-- The output `v̄` (Definition 6.18): `(ν̄ + 𝒮 ν̄ + r̃)_j` rounded to a nearest multiple of `ρ` and
divided by `H²`. -/
noncomputable def output (j : C) : ℝ :=
  X.nearest ((X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y + X.rtilde Y) (.inr (.inl j))) / X.H ^ 2

end CalcData

end MinCostFlowRandomizedNearLinear
