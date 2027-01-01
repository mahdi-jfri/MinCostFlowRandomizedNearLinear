module

public import MinCostFlowRandomizedNearLinear.Paper.Notation
public import MinCostFlowRandomizedNearLinear.Statement.Problem
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The augmented and the split instance (Definitions 4.4, 4.6, 4.7 and 4.10)

`J` is always the flow instance that the algorithm is given. All other instances and all parameters
are functions of `J`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*}

namespace FlowInstance

section Norms

variable [Fintype V] [Fintype E]

/-- `‖u‖_∞`, which is `0` if there are no arcs. -/
def maxCapacity (I : FlowInstance V E) : ℕ :=
  Finset.univ.sup I.capacity

/-- `‖c‖_∞`, which is `0` if there are no arcs. -/
def maxCost (I : FlowInstance V E) : ℕ :=
  Finset.univ.sup fun i => (I.cost i).natAbs

/-- `‖b‖_∞`. -/
def maxInflow (I : FlowInstance V E) : ℕ :=
  Finset.univ.sup fun v => (I.inflow v).natAbs

end Norms

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- What the arcs of one group share: the tail, the head and the cost. -/
def arcKey (J : FlowInstance V E) (i : E) : V × V × ℤ :=
  (J.graph.src i, J.graph.tgt i, J.cost i)

/-- The groups of parallel arcs of the same cost, without the arcs of capacity zero. -/
def groups (J : FlowInstance V E) : Finset (V × V × ℤ) :=
  (Finset.univ.filter fun i => 0 < J.capacity i).image J.arcKey

/-- The grouped instance (Definition 4.4): it "is obtained by removing all arcs of capacity zero and
replacing all arcs with the same tail, head, and cost by one arc whose capacity is the sum of their
capacities. Loops are kept." -/
def grouped (J : FlowInstance V E) : FlowInstance V J.groups where
  graph := ⟨fun g => g.1.1, fun g => g.1.2.1⟩
  capacity g := ∑ i with J.arcKey i = g.1, J.capacity i
  cost g := g.1.2.2
  inflow := J.inflow

/-- `(B u)_v` as an integer: the capacity that enters `v` minus the capacity that leaves `v`. -/
def capacityInflow (I : FlowInstance V E) (v : V) : ℤ :=
  ∑ i with I.graph.tgt i = v, (I.capacity i : ℤ) - ∑ i with I.graph.src i = v, (I.capacity i : ℤ)

/-- `δ_v = 2 b_v - (B' u')_v` (Definition 4.4). -/
def rootExcess (J : FlowInstance V E) (v : V) : ℤ :=
  2 * J.inflow v - J.grouped.capacityInflow v

/-- The cost `L_c = 1 + n ‖c'‖_∞` of the root arcs (Definition 4.4). -/
def rootCost (J : FlowInstance V E) : ℕ :=
  1 + Fintype.card V * J.grouped.maxCost

/-- The augmented instance (Definition 4.4). The root `r` is `none`. The arc `r v` is
`Sum.inr (v, true)`, of capacity `1 + [δ_v]₊`, and the arc `v r` is `Sum.inr (v, false)`, of capacity
`1 + [-δ_v]₊`. -/
def augmented (J : FlowInstance V E) : FlowInstance (Option V) (J.groups ⊕ V × Bool) where
  graph :=
    { src := Sum.elim (fun g => some g.1.1) fun a => if a.2 then none else some a.1
      tgt := Sum.elim (fun g => some g.1.2.1) fun a => if a.2 then some a.1 else none }
  capacity := Sum.elim J.grouped.capacity fun a =>
    1 + (if a.2 then J.rootExcess a.1 else -J.rootExcess a.1).toNat
  cost := Sum.elim J.grouped.cost fun _ => J.rootCost
  inflow := fun v => v.elim 0 J.inflow

/-- The number `k = m' + 2 n` of arcs of the augmented instance. -/
def numArcs (J : FlowInstance V E) : ℕ :=
  J.groups.card + 2 * Fintype.card V

/-- The exponent `h` of `N = 2^h` (Definition 4.6): `N` is "the least power of two with
`N ≥ 2^128 (2 + n + k + ‖u‖_∞ + ‖c‖_∞ + ‖b‖_∞)`", for the data of the augmented instance. -/
def logN (J : FlowInstance V E) : ℕ :=
  Nat.clog 2 (2 ^ 128 * (2 + Fintype.card V + J.numArcs + J.augmented.maxCapacity +
    J.augmented.maxCost + J.augmented.maxInflow))

/-- `N = 2^h` (Definition 4.6). -/
def bigN (J : FlowInstance V E) : ℕ :=
  2 ^ J.logN

/-- `D = 2^18 k` (Definition 4.6). -/
def bigD (J : FlowInstance V E) : ℕ :=
  2 ^ 18 * J.numArcs

end FlowInstance

/-- The vertices of the split graph: the vertices of the augmented instance, and a private vertex
`p_i` for each of its arcs. -/
abbrev SplitVertex (J : FlowInstance V E) [Fintype V] [DecidableEq V] [Fintype E] : Type _ :=
  Option V ⊕ (J.groups ⊕ V × Bool)

/-- The edges of the split graph: `(i, +)` is `(i, true)` and `(i, -)` is `(i, false)`. -/
abbrev SplitEdge (J : FlowInstance V E) [Fintype V] [DecidableEq V] [Fintype E] : Type _ :=
  (J.groups ⊕ V × Bool) × Bool

namespace FlowInstance

variable [Fintype V] [DecidableEq V] [Fintype E] (J : FlowInstance V E)

/-- The split graph (Definition 4.7): "Replace each arc `i = vw` by a new private vertex `p_i` and
two edges `(i,+) = p_i w` and `(i,-) = p_i v`, both directed away from `p_i`." -/
def splitGraph : DirectedMultigraph (SplitVertex J) (SplitEdge J) where
  src e := .inr e.1
  tgt e := .inl (if e.2 then J.augmented.graph.tgt e.1 else J.augmented.graph.src e.1)

/-- The incidence matrix `B_s` of the split graph. -/
noncomputable def splitIncidence : Matrix (SplitVertex J) (SplitEdge J) ℝ :=
  incidence J.splitGraph

/-- The offsets `η_{i,+} = N^5 c_i` and `η_{i,-} = 0` (Definition 4.7). -/
noncomputable def offset (e : SplitEdge J) : ℝ :=
  if e.2 then (J.bigN : ℝ) ^ 5 * J.augmented.cost e.1 else 0

/-- The midpoint `y⁰_{i,+} = y⁰_{i,-} = u_i / 2` (Definition 4.7). -/
noncomputable def midpoint (e : SplitEdge J) : ℝ :=
  J.augmented.capacity e.1 / 2

/-- The prescribed net inflows `d = B_s y⁰` (Definition 4.7). -/
noncomputable def splitInflow : SplitVertex J → ℝ :=
  J.splitIncidence *ᵥ J.midpoint

/-- `x` is a nonnegative solution of `B_s x = d`. -/
def IsSplitSolution (x : SplitEdge J → ℝ) : Prop :=
  J.splitIncidence *ᵥ x = J.splitInflow ∧ 0 ≤ x

/-- The objective `ηᵀ x + ‖x‖₂² / 2` of Lemma 4.9. -/
noncomputable def quadraticCost (x : SplitEdge J → ℝ) : ℝ :=
  J.offset ⬝ᵥ x + x ⬝ᵥ x / 2

/-- The vector `g = η + y - B_sᵀ P` of Lemma 4.9. -/
noncomputable def slack (y : SplitEdge J → ℝ) (P : SplitVertex J → ℝ) : SplitEdge J → ℝ :=
  J.offset + y - J.splitIncidenceᵀ *ᵥ P

/-- `y` and `P` are a fixed optimal pair (Lemma 4.9): `y` minimizes `ηᵀ x + ‖x‖₂² / 2` over the
nonnegative solutions of `B_s x = d`, and `g = η + y - B_sᵀ P` has `g ≥ 0` and `y_e g_e = 0` for every
edge. The paper fixes one such pair. Our statements hold for every such pair. -/
structure IsOptimalPair (y : SplitEdge J → ℝ) (P : SplitVertex J → ℝ) : Prop where
  /-- `y` is a nonnegative solution. -/
  solution : J.IsSplitSolution y
  /-- `y` is a minimizer. -/
  minimal : ∀ x, J.IsSplitSolution x → J.quadraticCost y ≤ J.quadraticCost x
  /-- `g ≥ 0`. -/
  slack_nonneg : 0 ≤ J.slack y P
  /-- `y_e g_e = 0`. -/
  complementary : ∀ e, y e * J.slack y P e = 0

/-- The scaled reduced costs `s = γ (η - B_sᵀ P)` (Definition 4.10). -/
noncomputable def scaledCost (γ : ℝ) (P : SplitVertex J → ℝ) : SplitEdge J → ℝ :=
  γ • (J.offset - J.splitIncidenceᵀ *ᵥ P)

/-- The prices are grounded: the root has price zero (Definition 4.10). -/
def IsGrounded (P : SplitVertex J → ℝ) : Prop :=
  P (.inl none) = 0

end FlowInstance

/-- The function `F(s) = [-s]₊ + 1 / (1 + [s]₊)` (Definition 4.10). -/
noncomputable def errorF (s : ℝ) : ℝ :=
  s⁻ + 1 / (1 + s⁺)

/-- The error `E_{γ,e}(s) = ([-s]₊ - Y)² + 2 Y [s]₊ + Z F(s)` of one edge, equation (4.1), as a
function of `Y = γ y_e` and `Z = γ g_e` (Definition 4.10). -/
noncomputable def edgeError (Y Z s : ℝ) : ℝ :=
  (s⁻ - Y) ^ 2 + 2 * Y * s⁺ + Z * errorF s

/-- The error `E_γ(s) = ∑_e E_{γ,e}(s_e)` for the pair `y`, `Pstar` (Definition 4.10). -/
noncomputable def FlowInstance.error [Fintype V] [DecidableEq V] [Fintype E] (J : FlowInstance V E)
    (y : SplitEdge J → ℝ) (Pstar : SplitVertex J → ℝ) (γ : ℝ) (s : SplitEdge J → ℝ) : ℝ :=
  ∑ e, edgeError (γ * y e) (γ * J.slack y Pstar e) (s e)

end MinCostFlowRandomizedNearLinear
