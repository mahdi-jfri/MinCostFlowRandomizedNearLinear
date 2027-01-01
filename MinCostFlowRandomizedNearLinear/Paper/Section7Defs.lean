module

public import MinCostFlowRandomizedNearLinear.Paper.Notation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul

/-!
# Signed intervals (Section 7): definitions

The data of Lemma 7.1, Definitions 7.2 and 7.4, and Algorithm 5.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [Fintype C]

/-- The input of Lemma 7.1: the matrix `M`, the box `I = ∏ [lo_i, hi_i]`, the cost `c`, and the
parameters `ℓ` and `θ`. -/
structure BoxData (R C : Type*) where
  /-- The matrix `M`. -/
  M : Matrix R C ℝ
  /-- The lower ends of the intervals. -/
  lo : R → ℝ
  /-- The upper ends of the intervals. -/
  hi : R → ℝ
  /-- The cost `c`. -/
  c : R → ℝ
  /-- The parameter `ℓ`. -/
  ell : ℕ
  /-- The parameter `θ`. -/
  θ : ℝ

namespace BoxData

/-- `Δ = 2^(-64 ℓ)`. -/
noncomputable def Δ (X : BoxData R C) : ℝ :=
  (2 ^ (64 * X.ell))⁻¹

/-- The number of rows `D`. -/
def D (_ : BoxData R C) : ℕ :=
  Fintype.card R

/-- The hypotheses of Lemma 7.1. -/
structure IsValid (X : BoxData R C) : Prop where
  /-- `ℓ ≥ 32`. -/
  ell_ge : 32 ≤ X.ell
  /-- `1 ≤ D`. -/
  one_le_rows : 1 ≤ Fintype.card R
  /-- `D ≤ 2^ℓ`. -/
  rows_le : Fintype.card R ≤ 2 ^ X.ell
  /-- There are at most `D` columns. -/
  cols_le : Fintype.card C ≤ Fintype.card R
  /-- `θ` is a power of two. -/
  θ_powTwo : IsPowTwo X.θ
  /-- `2^(-6 ℓ) ≤ θ`. -/
  le_θ : (2 ^ (6 * X.ell))⁻¹ ≤ X.θ
  /-- `θ ≤ 1/16`. -/
  θ_le : X.θ ≤ 1 / 16
  /-- Every row has at most `2 ℓ` nonzero entries. -/
  row_entries : ∀ i, (Finset.univ.filter fun j => X.M i j ≠ 0).card ≤ 2 * X.ell
  /-- The nonzero entries are signed powers of two. -/
  entry : ∀ i j, X.M i j ≠ 0 → IsPowTwo |X.M i j|
  /-- The columns have absolute sums at most `2^-16`. -/
  col_sum : ∀ j, ∑ i, |X.M i j| ≤ (2 ^ 16)⁻¹
  /-- The intervals contain `0` and lie in `[-1/2, 1/2]`. -/
  box : ∀ i, -(1 / 2) ≤ X.lo i ∧ X.lo i ≤ 0 ∧ 0 ≤ X.hi i ∧ X.hi i ≤ 1 / 2
  /-- The ends of the intervals are multiples of `Δ`. -/
  box_grid : ∀ i, OnGrid X.Δ (X.lo i) ∧ OnGrid X.Δ (X.hi i)
  /-- `|c_i| ≤ 2^(8 ℓ)`. -/
  cost_le : ∀ i, |X.c i| ≤ 2 ^ (8 * X.ell)

/-- `x` is a point of the box `I`. -/
def InBox (X : BoxData R C) (x : R → ℝ) : Prop :=
  ∀ i, X.lo i ≤ x i ∧ x i ≤ X.hi i

/-- `A = (M, -M)` (Definition 7.2). -/
def A (X : BoxData R C) : Matrix R (C ⊕ C) ℝ :=
  Matrix.fromCols X.M (-X.M)

/-- `B = |A|`, entrywise (Definition 7.2). -/
def B (X : BoxData R C) : Matrix R (C ⊕ C) ℝ :=
  X.A.map fun a => |a|

/-- `φ(x) = 1 - Bᵀ x² / 2` (Definition 7.2). -/
noncomputable def φ (X : BoxData R C) (x : R → ℝ) : C ⊕ C → ℝ :=
  fun j => 1 - (X.Bᵀ *ᵥ fun i => x i ^ 2) j / 2

/-- `[x]_Δ`: rounding toward zero to a multiple of `Δ` (Definition 7.2). -/
noncomputable def toZero (X : BoxData R C) (x : ℝ) : ℝ :=
  if 0 ≤ x then ⌊x / X.Δ⌋ * X.Δ else ⌈x / X.Δ⌉ * X.Δ

/-- `⌈x⌉_Δ`: rounding up to a multiple of `Δ` (Definition 7.2). -/
noncomputable def roundUp (X : BoxData R C) (x : ℝ) : ℝ :=
  ⌈x / X.Δ⌉ * X.Δ

/-- Rounding down to a multiple of `Δ`. -/
noncomputable def roundDown (X : BoxData R C) (x : ℝ) : ℝ :=
  ⌊x / X.Δ⌋ * X.Δ

/-- `clip_I(x)`, the point of `I` nearest to `x` in every coordinate (Definition 7.2). -/
noncomputable def clip (X : BoxData R C) (x : R → ℝ) : R → ℝ :=
  fun i => max (X.lo i) (min (X.hi i) (x i))

end BoxData

/-- What Algorithm 5 keeps from pass to pass: the weights `p`, the point `x`, the average `ȳ` and the
vector `d`. -/
structure BoxState (R C : Type*) where
  /-- The weights `p` on the columns of `A`. -/
  p : C ⊕ C → ℝ
  /-- The point `x`. -/
  x : R → ℝ
  /-- The average `ȳ`. -/
  ybar : R → ℝ
  /-- The vector `d`. -/
  d : R → ℝ

namespace BoxData

variable (X : BoxData R C)

/-- Line 1 of Algorithm 5. -/
noncomputable def start : BoxState R C where
  p := fun _ => 1
  x := 0
  ybar := 0
  d := fun i => X.θ * (2 ^ (8 * X.ell))⁻¹ * X.c i

/-- `a = 1 + B p`. -/
noncomputable def stepSize (p : C ⊕ C → ℝ) : R → ℝ :=
  fun i => 1 + (X.B *ᵥ p) i

/-- `ϱ = p (φ(x) - 2 q(x))` with `q(x) = Aᵀ (x - ȳ)`, lines 3 and 4 of Algorithm 5. -/
noncomputable def passRho (s : BoxState R C) : C ⊕ C → ℝ :=
  fun j => s.p j * (X.φ s.x j - 2 * (X.Aᵀ *ᵥ (s.x - s.ybar)) j)

/-- `v = (1 + θ) A ϱ`, line 4 of Algorithm 5. -/
noncomputable def passV (s : BoxState R C) : R → ℝ :=
  fun i => (1 + X.θ) * (X.A *ᵥ X.passRho s) i

/-- `y = [clip_I(x + (v - d) / a)]_Δ`, line 5 of Algorithm 5. -/
noncomputable def passY (s : BoxState R C) : R → ℝ :=
  fun i => X.toZero (X.clip (fun i => s.x i + (X.passV s i - s.d i) / X.stepSize s.p i) i)

/-- `q = Aᵀ (y - ȳ)`, line 6 of Algorithm 5. -/
noncomputable def passQ (s : BoxState R C) : C ⊕ C → ℝ :=
  X.Aᵀ *ᵥ (X.passY s - s.ybar)

/-- One pass of Algorithm 5. -/
noncomputable def pass (s : BoxState R C) : BoxState R C :=
  let y := X.passY s
  let q := X.passQ s
  let p' := fun j => X.roundUp (s.p j * (1 - q j + q j ^ 2))
  let d' := fun i => X.toZero ((1 + X.θ) * s.d i - X.θ * X.passV s i)
  let mid := fun i => (s.ybar i + X.θ * y i) / (1 + X.θ)
  { p := p'
    x := fun i => X.toZero (X.stepSize s.p i * y i / X.stepSize p' i)
    ybar := fun i => if 0 < d' i then X.roundDown (mid i) else X.roundUp (mid i)
    d := d' }

/-- The state at the start of pass `t`. -/
noncomputable def stateAt (t : ℕ) : BoxState R C :=
  X.pass^[t] X.start

/-- The number `T = 64 ℓ / θ` of passes. It is a natural number, since `θ` is a power of two and at
most `1/16`. -/
noncomputable def passes : ℕ :=
  ⌊64 * X.ell / X.θ⌋₊

/-- The output `ȳ` of Algorithm 5. -/
noncomputable def output : R → ℝ :=
  (X.stateAt X.passes).ybar

/-- `Γ = dᵀ (ȳ - z) / θ` (Definition 7.4). -/
noncomputable def Γ (z : R → ℝ) (s : BoxState R C) : ℝ :=
  s.d ⬝ᵥ (s.ybar - z) / X.θ

/-- `Ψ = ‖p‖₁ + ∑_i a_i (x_i² / 2 - x_i z_i)` with `a = 1 + B p` (Definition 7.4). -/
noncomputable def Ψ (z : R → ℝ) (s : BoxState R C) : ℝ :=
  ∑ j, |s.p j| + ∑ i, X.stepSize s.p i * (s.x i ^ 2 / 2 - s.x i * z i)

end BoxData

end MinCostFlowRandomizedNearLinear
