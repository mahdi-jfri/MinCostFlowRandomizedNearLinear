module

public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Matrix.Mul
public import PaperLib.Combinatorics.MatrixTree.Directed

/-!
# The minimum-cost flow problem

This file defines the problem of Theorem 1.1 of M. Hajiaghayi and M. JafariRaviz, *A Simpler
Randomized Near-Linear Time Algorithm for Minimum-Cost Flow*: flow instances, feasible flows,
certifying prices and infeasibility certificates (Section 3.2 and Definitions 4.1 and 4.2 of the
paper), and how instances and answers are written as lists of words.

* The graph is a `DirectedMultigraph V E` of PaperLib: vertices `V`, arcs `E`, and for each arc
  its tail (`src`) and its head (`tgt`). Parallel arcs and loops are allowed.
* A flow is a vector of real numbers on the arcs, as in Definition 4.1. An answer is integral, and
  its cost is compared with the cost of every feasible real flow.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*}

/-- The incidence matrix `B` of a directed multigraph (Section 3.2). It "has one row per vertex and
one column per arc. The column of an arc `vw` with `v ≠ w` has entry `+1` at the head `w`, entry
`-1` at the tail `v`, and zeros elsewhere. The column of a loop is zero." So `(B f)_v` is the net
inflow of `f` at `v`: the flow that enters `v` minus the flow that leaves `v`. -/
def incidence [DecidableEq V] (G : DirectedMultigraph V E) : Matrix V E ℝ :=
  fun v i => (if v = G.tgt i then 1 else 0) - (if v = G.src i then 1 else 0)

/-- The set `∂⁺A` of the arcs with tail in `A` and head outside `A` (Section 3.2). -/
def outBoundary [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (A : Finset V) :
    Finset E :=
  Finset.univ.filter fun i => G.src i ∈ A ∧ G.tgt i ∉ A

/-- A flow instance (Definition 4.1): "a directed multigraph […] and integral vectors of capacities
`u ≥ 0` and costs `c` on its arcs and of prescribed net inflows `b` on its vertices". -/
structure FlowInstance (V E : Type*) where
  /-- The directed multigraph. -/
  graph : DirectedMultigraph V E
  /-- The capacities `u`. -/
  capacity : E → ℕ
  /-- The costs `c`. -/
  cost : E → ℤ
  /-- The prescribed net inflows `b`. -/
  inflow : V → ℤ

namespace FlowInstance

/-- A feasible flow (Definition 4.1): "a vector `f` on the arcs with `B f = b` and
`0 ≤ f ≤ u`". -/
structure IsFeasible [Fintype E] [DecidableEq V] (I : FlowInstance V E) (f : E → ℝ) : Prop where
  /-- The net inflows are the prescribed ones: `B f = b`. -/
  netInflow : incidence I.graph *ᵥ f = fun v => (I.inflow v : ℝ)
  /-- `0 ≤ f`. -/
  nonneg : ∀ i, 0 ≤ f i
  /-- `f ≤ u`. -/
  le_capacity : ∀ i, f i ≤ I.capacity i

/-- The cost `cᵀ f` of a flow (Definition 4.1). -/
def flowCost [Fintype E] (I : FlowInstance V E) (f : E → ℝ) : ℝ :=
  (fun i => (I.cost i : ℝ)) ⬝ᵥ f

/-- `f` is a minimum-cost feasible flow: it is feasible, and no feasible flow costs less. -/
structure IsMinCost [Fintype E] [DecidableEq V] (I : FlowInstance V E) (f : E → ℝ) : Prop where
  /-- The flow is feasible. -/
  feasible : I.IsFeasible f
  /-- Its cost is at most the cost of every feasible flow. -/
  cost_le : ∀ g, I.IsFeasible g → I.flowCost f ≤ I.flowCost g

/-- `I.ResidualStep f x x' κ`: there is a residual step of `f` from `x` to `x'` of cost `κ`
(Definition 4.2). "For every arc `i = vw` with `f_i < u_i` there is a residual step from `v` to `w`
of cost `c_i`. For every arc `i = vw` with `f_i > 0` there is a residual step from `w` to `v` of
cost `-c_i`." -/
inductive ResidualStep (I : FlowInstance V E) (f : E → ℝ) : V → V → ℤ → Prop
  /-- The step along an arc that has room. -/
  | forward (i : E) (h : f i < I.capacity i) :
      ResidualStep I f (I.graph.src i) (I.graph.tgt i) (I.cost i)
  /-- The step against an arc that carries flow. -/
  | backward (i : E) (h : 0 < f i) :
      ResidualStep I f (I.graph.tgt i) (I.graph.src i) (-I.cost i)

/-- The prices `q` are certifying prices for `f` (Definition 4.2): "every residual step has
nonnegative reduced cost", where "the reduced cost of a residual step of cost `κ` from `x` to `x'`
is `κ - q_{x'} + q_x`". -/
def IsCertifying (I : FlowInstance V E) (f : E → ℝ) (q : V → ℝ) : Prop :=
  ∀ x x' κ, I.ResidualStep f x x' κ → 0 ≤ (κ : ℝ) - q x' + q x

/-- The first kind of infeasibility certificate (Definition 4.2): "the fact that `∑_v b_v ≠ 0`". -/
def IsUnbalanced [Fintype V] (I : FlowInstance V E) : Prop :=
  ∑ v, I.inflow v ≠ 0

/-- The second kind of infeasibility certificate (Definition 4.2): "a vertex set `A` with
`b(A) < -u(∂⁺A)`". The set must lose more flow than its leaving arcs can carry. -/
def IsBlockingSet [Fintype E] [DecidableEq V] (I : FlowInstance V E) (A : Finset V) : Prop :=
  ∑ v ∈ A, I.inflow v < -∑ i ∈ outBoundary I.graph A, (I.capacity i : ℤ)

/-- The bounds of Theorem 1.1 on the numbers of an instance: "integral capacities `0 ≤ u_i ≤ U₀`,
integral costs `|c_i| ≤ C₀`, and integral net inflows `|b_v| ≤ D₀`". -/
structure IsBoundedBy (I : FlowInstance V E) (U₀ C₀ D₀ : ℕ) : Prop where
  /-- `u_i ≤ U₀`. -/
  capacity_le : ∀ i, I.capacity i ≤ U₀
  /-- `|c_i| ≤ C₀`. -/
  cost_le : ∀ i, |I.cost i| ≤ C₀
  /-- `|b_v| ≤ D₀`. -/
  inflow_le : ∀ v, |I.inflow v| ≤ D₀

end FlowInstance

/-- An answer of the algorithm of Theorem 1.1: an integral flow with integral prices, or one of the
two kinds of infeasibility certificates. A feasible flow is nonnegative, so an integral flow is a
vector of natural numbers. -/
inductive Answer (V E : Type*)
  /-- The flow `f` and the prices `q`. -/
  | flow (f : E → ℕ) (q : V → ℤ)
  /-- The report that the prescribed net inflows do not sum to zero. -/
  | unbalanced
  /-- The vertex set `A`. -/
  | blocked (A : Finset V)

/-- The answer is correct for the instance `I` (Theorem 1.1): "an integral minimum-cost feasible
flow and integral certifying prices, or an infeasibility certificate". -/
def Answer.IsCorrect [Fintype V] [Fintype E] [DecidableEq V] (I : FlowInstance V E) :
    Answer V E → Prop
  | .flow f q => I.IsMinCost (fun i => (f i : ℝ)) ∧
      I.IsCertifying (fun i => (f i : ℝ)) (fun v => (q v : ℝ))
  | .unbalanced => I.IsUnbalanced
  | .blocked A => I.IsBlockingSet A

/-! ## Words

The vertices are `0, …, n - 1` and the arcs are `0, …, m - 1`. Natural numbers are written as they
are. An integer is written as one word in cslib-frontier's sign-and-magnitude encoding
(`Cslib.WordRAM.Signed.encode`): twice its absolute value, plus one if it is negative. -/

open Cslib.WordRAM

variable {n m : ℕ}

/-- The input: `n`, `m`, the list of the arcs, and the net inflows `b_0, …, b_{n-1}`. Each arc is
written as its tail, its head, its capacity and its cost. -/
def FlowInstance.encode (I : FlowInstance (Fin n) (Fin m)) : List ℕ :=
  n :: m :: ((List.finRange m).flatMap fun i =>
      [(I.graph.src i : ℕ), (I.graph.tgt i : ℕ), I.capacity i, Signed.encode (I.cost i)]) ++
    (List.finRange n).map fun v => Signed.encode (I.inflow v)

/-- The output. A flow with prices is `1`, then `f_0, …, f_{m-1}`, then `q_0, …, q_{n-1}`. The
report that the net inflows do not sum to zero is `[0]`. A vertex set `A` is `2`, and then for each
vertex a word that is `1` if the vertex is in `A` and `0` otherwise. -/
def Answer.encode : Answer (Fin n) (Fin m) → List ℕ
  | .flow f q => 1 :: (List.finRange m).map f ++
      (List.finRange n).map fun v => Signed.encode (q v)
  | .unbalanced => [0]
  | .blocked A => 2 :: (List.finRange n).map fun v => if v ∈ A then 1 else 0

end MinCostFlowRandomizedNearLinear
