module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Data.Int.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import PaperLib.Combinatorics.MatrixTree.Directed

/-!
# Notation (Section 3 of the paper)

The paper's `[x]₊ = max(0, x)` is Mathlib's `x⁺`, and `[-x]₊` is `x⁻`. The incidence matrix and
`∂⁺S` are in `Statement/Problem.lean`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-- `up x` is the least power of two that is at least `x`, for `x > 0`, and `up 0 = 0`
(Section 3.1). The exponent may be negative. -/
noncomputable def up (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (2 : ℝ) ^ Int.clog 2 x

/-- `x` lies on the grid `Δ`: it is an integer multiple of `Δ` (Section 3.1). -/
def OnGrid (Δ x : ℝ) : Prop :=
  ∃ a : ℤ, x = a * Δ

/-- `x` is a power of two, with any integer exponent (Section 3.1). -/
def IsPowTwo (x : ℝ) : Prop :=
  ∃ j : ℤ, x = 2 ^ j

/-- The graph is connected when the directions of its arcs are ignored. -/
def IsConnected {V E : Type*} (G : DirectedMultigraph V E) : Prop :=
  ∀ x y, Relation.EqvGen (fun a b => ∃ e, G.src e = a ∧ G.tgt e = b) x y

end MinCostFlowRandomizedNearLinear
