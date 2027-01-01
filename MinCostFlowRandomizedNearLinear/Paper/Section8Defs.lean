module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Setoid.Basic
public import MinCostFlowRandomizedNearLinear.Paper.Section5Defs

/-!
# Building the tests (Section 8): the graph, the forest and one split

Definitions 8.1, 8.2, 8.4, 8.6, 8.8, 8.10, 8.11 and 8.14.

The graph `H` is undirected. We give it as a `DirectedMultigraph` and never use the directions, except
to give the amount on an edge a sign. A partition of `V` is a `Setoid V`, and its blocks are the
equivalence classes.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open scoped Classical in
/-- The class of `v` as a finite set. -/
noncomputable def block {V : Type*} [Fintype V] (P : Setoid V) (v : V) : Finset V :=
  Finset.univ.filter fun v' => P v v'

/-- The graph `H` with its weights, and the parameters `κ` and `m` (Definition 8.1). -/
structure CutGraph (V E : Type*) where
  /-- The graph `H`, whose directions do not matter. -/
  graph : DirectedMultigraph V E
  /-- The weights `w`. -/
  w : E → ℕ
  /-- The parameter `κ`. -/
  κ : ℕ
  /-- The number `m` of rounds in a transition. -/
  m : ℕ

/-- A cut tree (Definition 8.2): "a rooted tree whose leaves are the vertices of `H`". -/
structure CutTree (V : Type*) where
  /-- The nodes. -/
  Node : Type
  /-- There are finitely many nodes. -/
  [fintype : Fintype Node]
  /-- The parent of a node, and `none` for the root. -/
  parent : Node → Option Node
  /-- The leaf of a vertex. -/
  leaf : V → Node
  /-- The root. -/
  root : Node
  /-- Only the root has no parent. -/
  parent_none : ∀ x, parent x = none ↔ x = root
  /-- Every node lies below the root. -/
  below_root : ∀ x, Relation.ReflTransGen (fun a b => parent a = some b) x root
  /-- Different vertices have different leaves. -/
  leaf_injective : Function.Injective leaf
  /-- The leaves are the nodes without children. -/
  leaf_iff : ∀ x, (∃ v, leaf v = x) ↔ ∀ x', parent x' ≠ some x

attribute [instance] CutTree.fintype

variable {V E : Type*} [Fintype V] [Fintype E]

namespace CutGraph

variable (H : CutGraph V E)

/-- The total weight `W`. -/
def W : ℕ :=
  ∑ e, H.w e

/-- The size `σ`: the number of vertices plus the number of edges. -/
def size (_ : CutGraph V E) : ℕ :=
  Fintype.card V + Fintype.card E

/-- `κ₀ = ⌈log₂ (2^16 (σ + W))⌉`. -/
def κ₀ : ℕ :=
  Nat.clog 2 (2 ^ 16 * (H.size + H.W))

/-- `K = 64 κ`. -/
def K : ℕ := 64 * H.κ

/-- `Λ = 512 m`. -/
def Λ : ℕ := 512 * H.m

/-- `Γ = K Λ`. -/
def Γ : ℕ := H.K * H.Λ

/-- `A = 128 Γ`. -/
def A : ℕ := 128 * H.Γ

/-- `Q₀ = 1024 κ² A`. -/
def Q₀ : ℕ := 1024 * H.κ ^ 2 * H.A

/-- `R = 2 Q₀`. -/
def R : ℕ := 2 * H.Q₀

/-- What Definition 8.1 assumes about `H` and the parameters. -/
structure IsValid : Prop where
  /-- `H` has at least two vertices. -/
  two_le : 2 ≤ Fintype.card V
  /-- `H` has no loops. -/
  loopless : H.graph.IsLoopless
  /-- `H` is connected. -/
  connected : IsConnected H.graph
  /-- The weights are positive. -/
  w_pos : ∀ e, 0 < H.w e
  /-- `κ` is a power of two. -/
  κ_powTwo : ∃ j, H.κ = 2 ^ j
  /-- `κ ≥ 32`. -/
  κ_ge : 32 ≤ H.κ
  /-- `κ ≥ κ₀`. -/
  κ₀_le : H.κ₀ ≤ H.κ
  /-- `m ∈ {K, K²}`. -/
  m_eq : H.m = H.K ∨ H.m = H.K ^ 2

/-- The variation `|z|_H = ∑_{uv} w_{uv} |z_u - z_v|` (Definition 8.1). -/
def variation (z : V → ℝ) : ℝ :=
  ∑ e, (H.w e : ℝ) * |z (H.graph.src e) - z (H.graph.tgt e)|

/-- The weight `∑ w_e` of the edges that satisfy `p`. -/
noncomputable def weightOf (p : E → Prop) : ℕ :=
  open scoped Classical in ∑ e with p e, H.w e

/-- `w(∂C)`. -/
noncomputable def cut (C : Finset V) : ℕ :=
  H.weightOf fun e => ¬(H.graph.src e ∈ C ↔ H.graph.tgt e ∈ C)

/-- The edge `e` has the end `v`. -/
def IsEnd (e : E) (v : V) : Prop :=
  H.graph.src e = v ∨ H.graph.tgt e = v

/-- The total weight of the edges at `v` whose ends are in different blocks of `P`. For the partition
`P_i` this is `d_i(v)` (Definition 8.4), and for the candidates after the rounds it is `t(v)`
(Algorithm 6). -/
noncomputable def crossing (P : Setoid V) (v : V) : ℕ :=
  H.weightOf fun e => H.IsEnd e v ∧ ¬P (H.graph.src e) (H.graph.tgt e)

end CutGraph

/-! ## Cut trees -/

namespace CutTree

variable (T : CutTree V)

/-- `x` is `a` or lies above `a`. -/
def IsAbove (x a : T.Node) : Prop :=
  Relation.ReflTransGen (fun a b => T.parent a = some b) a x

open scoped Classical in
/-- The set `C_x` of the vertices whose leaves are below `x` (Definition 8.2). -/
noncomputable def leaves (x : T.Node) : Finset V :=
  Finset.univ.filter fun v => T.IsAbove x (T.leaf v)

/-- `|ẑ|_𝒯`, the sum of `w(∂C_x) |ẑ_x - ẑ_{x'}|` over the nonroot nodes `x` with parent `x'`
(Definition 8.2). -/
noncomputable def variation (H : CutGraph V E) (z : T.Node → ℝ) : ℝ :=
  ∑ x, (T.parent x).elim 0 fun x' => (H.cut (T.leaves x) : ℝ) * |z x - z x'|

/-- An extension rule (Definition 8.2): "a linear map that sends every price vector `z` on `V` to
prices on the nodes of `𝒯` that agree with `z` at the leaves". -/
def IsExtensionRule (f : (V → ℝ) →ₗ[ℝ] (T.Node → ℝ)) : Prop :=
  ∀ z v, f z (T.leaf v) = z v

open scoped Classical in
/-- Every node with children has at least two of them. -/
def IsBranching : Prop :=
  ∀ x, (∃ x', T.parent x' = some x) →
    2 ≤ (Finset.univ.filter fun x' => T.parent x' = some x).card

open scoped Classical in
/-- The number of nonroot nodes above the leaf of `v`, including the leaf. -/
noncomputable def depth (v : V) : ℕ :=
  (Finset.univ.filter fun x => T.IsAbove x (T.leaf v) ∧ x ≠ T.root).card

end CutTree

/-! ## The forest of a sequence of partitions

`P j` is the partition `𝒫_j`, for `1 ≤ j ≤ i`. Prices on the nodes of `ℱ_i` are functions
`z : ℕ → Finset V → ℝ` of a level and a group. -/

section Forest

variable (H : CutGraph V E) (P : ℕ → Setoid V) (i : ℕ)

open scoped Classical in
/-- The group at level `j` of `ℱ_i` that contains `v` (Definition 8.4): the intersection
`B_j ∩ … ∩ B_i` of the blocks of `v`. -/
noncomputable def group (j : ℕ) (v : V) : Finset V :=
  Finset.univ.filter fun v' => ∀ l, j ≤ l → l ≤ i → P l v v'

open scoped Classical in
/-- The groups at level `j` of `ℱ_i`. -/
noncomputable def groupsAt (j : ℕ) : Finset (Finset V) :=
  Finset.univ.image (group P i j)

open scoped Classical in
/-- `|ẑ|_{ℱ_i}` (Definition 8.4): the sum over all links, from a group `C` at a level `j < i` to the
group at level `j + 1` that contains it, of `w(∂C)` times the absolute price difference. -/
noncomputable def forestVariation (z : ℕ → Finset V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 i, ∑ C ∈ groupsAt P i j,
    (H.cut C : ℝ) * |z j C - z (j + 1) (Finset.univ.filter fun v' => ∃ v ∈ C, v' ∈ group P i (j + 1) v)|

/-- The prices that `ẑ` gives to the vertices: its values at the groups of level `1`. -/
noncomputable def atVertices (z : ℕ → Finset V → ℝ) : V → ℝ :=
  fun v => z 1 (group P i 1 v)

/-- `p(ẑ) = |z|_H + |ẑ|_{ℱ_i} / Q₀` (Definition 8.11). -/
noncomputable def priceSize (z : ℕ → Finset V → ℝ) : ℝ :=
  H.variation (atVertices P i z) + forestVariation H P i z / H.Q₀

/-- `p_Λ(ẑ) = |z|_H + Λ |ẑ|_{ℱ_i} / Q₀` (Definition 8.11). -/
noncomputable def priceSizeΛ (z : ℕ → Finset V → ℝ) : ℝ :=
  H.variation (atVertices P i z) + H.Λ * forestVariation H P i z / H.Q₀

end Forest

/-! ## Split networks -/

/-- The data of a split network (Definition 8.6): the partitions `𝒫_1, …, 𝒫_i`, the candidates, the
factor `τ`, and the left and right weights. -/
structure SplitData (V : Type*) where
  /-- The partitions. -/
  P : ℕ → Setoid V
  /-- The number of partitions. -/
  i : ℕ
  /-- The candidates. -/
  cand : Setoid V
  /-- The factor `τ`. -/
  τ : ℕ
  /-- The left weights. -/
  νL : V → ℕ
  /-- The right weights. -/
  νR : V → ℕ

/-- A flow in a split network with a set of low nodes (Lemma 8.7). A node of the network is the leaf
set of a node of a copy, and the vertex `v` is the node `{v}`. All amounts have signs. -/
structure SplitFlow (V E : Type*) where
  /-- The amount on an edge of `H`, from its source to its target. -/
  edge : E → ℝ
  /-- The amount on the link above a node, from the node to its parent. -/
  link : Finset V → ℝ
  /-- The amount on a left spoke, from the hub to the vertex. -/
  left : V → ℝ
  /-- The amount on a right spoke, from the vertex to the hub. -/
  right : V → ℝ
  /-- The low nodes. -/
  low : Finset V → Prop

namespace SplitData

variable (S : SplitData V)

/-- `ν = ν^L + ν^R` (Definition 8.6). -/
def ν (v : V) : ℕ :=
  S.νL v + S.νR v

/-- What Definition 8.6 assumes. The partition `𝒫_1` consists of single vertices (Definition 8.4). -/
structure IsValid (H : CutGraph V E) : Prop where
  /-- `𝒫_1` consists of single vertices. -/
  bot : S.P 1 = ⊥
  /-- `1 ≤ i ≤ κ`. -/
  i_range : 1 ≤ S.i ∧ S.i ≤ H.κ
  /-- `τ ∈ {16, Λ}`. -/
  τ_eq : S.τ = 16 ∨ S.τ = H.Λ
  /-- `ν ≥ d_i`. -/
  degree_le : ∀ v, H.crossing (S.P S.i) v ≤ S.ν v
  /-- `ν(V) ≤ 34 W`. -/
  sum_le : ∑ v, S.ν v ≤ 34 * H.W

open scoped Classical in
/-- The nodes of the network (Definition 8.6(ii)). For a candidate `T`, "it has one node for every
node of `ℱ_i` whose group `C` meets `T`, and the leaf set of this node is `C ∩ T`". After suppression
different nodes have different leaf sets, so we use the leaf set as the node. -/
noncomputable def nodes : Finset (Finset V) :=
  (Finset.Icc 1 S.i).biUnion fun j =>
    Finset.univ.image fun v => group S.P S.i j v ∩ block S.cand v

/-- `C'` is the parent of `C` in its copy: the least node that properly contains `C`. -/
def IsParent (C' C : Finset V) : Prop :=
  C ∈ S.nodes ∧ C' ∈ S.nodes ∧ C ⊂ C' ∧ ∀ C'' ∈ S.nodes, C ⊂ C'' → C' ⊆ C''

/-- `L(C') = τ w(∂_{H[T]} C') + ν(C')` (Definition 8.6(ii)), for a node `C'` of the copy of `T`. An edge
of `H[T]` has both ends in the candidate `T`. -/
noncomputable def L (H : CutGraph V E) (C : Finset V) : ℕ :=
  S.τ * (H.weightOf fun e => S.cand (H.graph.src e) (H.graph.tgt e) ∧
    ¬(H.graph.src e ∈ C ↔ H.graph.tgt e ∈ C)) + ∑ v ∈ C, S.ν v

/-- The capacity of an edge of `H`: `τ w_e` inside a candidate, and `0` for an edge that is not in the
network. -/
noncomputable def edgeCap (H : CutGraph V E) (e : E) : ℝ :=
  open scoped Classical in if S.cand (H.graph.src e) (H.graph.tgt e) then S.τ * H.w e else 0

/-- The capacity `L(C) / R` of the link above `C`, and `0` if `C` has no parent. -/
noncomputable def linkCap (H : CutGraph V E) (C : Finset V) : ℝ :=
  open scoped Classical in if ∃ C', S.IsParent C' C then (S.L H C : ℝ) / H.R else 0

open scoped Classical in
/-- What leaves the node `C` of the network minus what enters it: along the edges of `H` and the
spokes if `C` is a single vertex, along the link above `C`, and along the links from its children. -/
noncomputable def netOutflow (H : CutGraph V E) (f : SplitFlow V E) (C : Finset V) : ℝ :=
  (∑ v with C = {v}, (∑ e with H.graph.src e = v, f.edge e - ∑ e with H.graph.tgt e = v, f.edge e +
      f.right v - f.left v)) +
    f.link C - ∑ C' ∈ S.nodes with S.IsParent C C', f.link C'

/-- The conclusion of Lemma 8.7 about a flow `f` and its low nodes: (a) inflow equals outflow at every
node, and every amount is at most `5/4` times the capacity, (b) spokes, (c) edges and links between
low and high nodes, and the amounts are multiples of `2^(-64 κ) / R`. An omitted edge, link or spoke
has capacity `0`, so (a) makes its amount `0`. -/
structure IsSplit (H : CutGraph V E) (f : SplitFlow V E) : Prop where
  /-- (a) At every node the inflow equals the outflow. -/
  conserve : ∀ C ∈ S.nodes, S.netOutflow H f C = 0
  /-- (a) The amounts on the edges. -/
  edge_le : ∀ e, |f.edge e| ≤ 5 / 4 * S.edgeCap H e
  /-- (a) The amounts on the links. -/
  link_le : ∀ C, |f.link C| ≤ 5 / 4 * S.linkCap H C
  /-- (a) The amounts on the spokes. -/
  spoke_le : ∀ v, |f.left v| ≤ 5 / 4 * S.νL v ∧ |f.right v| ≤ 5 / 4 * S.νR v
  /-- (b) A high vertex receives at least `3/4` of its left weight. -/
  left_ge : ∀ v, ¬f.low {v} → 3 / 4 * (S.νL v : ℝ) ≤ f.left v
  /-- (b) A low vertex sends at least `3/4` of its right weight. -/
  right_ge : ∀ v, f.low {v} → 3 / 4 * (S.νR v : ℝ) ≤ f.right v
  /-- (c) The edges between a low and a high vertex. -/
  edge_ge : ∀ e, (f.low {H.graph.src e} → ¬f.low {H.graph.tgt e} →
      3 / 4 * S.edgeCap H e ≤ f.edge e) ∧
    (¬f.low {H.graph.src e} → f.low {H.graph.tgt e} → 3 / 4 * S.edgeCap H e ≤ -f.edge e)
  /-- (c) The links between a low and a high node. -/
  link_ge : ∀ C C', S.IsParent C' C → (f.low C → ¬f.low C' → 3 / 4 * S.linkCap H C ≤ f.link C) ∧
    (¬f.low C → f.low C' → 3 / 4 * S.linkCap H C ≤ -f.link C)
  /-- All amounts are multiples of `2^(-64 κ) / R`. -/
  grid : (∀ e, OnGrid ((2 ^ (64 * H.κ) * H.R : ℝ)⁻¹) (f.edge e)) ∧
    (∀ C, OnGrid ((2 ^ (64 * H.κ) * H.R : ℝ)⁻¹) (f.link C)) ∧
    ∀ v, OnGrid ((2 ^ (64 * H.κ) * H.R : ℝ)⁻¹) (f.left v) ∧
      OnGrid ((2 ^ (64 * H.κ) * H.R : ℝ)⁻¹) (f.right v)

open scoped Classical in
/-- The part of `𝒢(ζ)` for the edges and links whose two ends satisfy `p` (Definition 8.8). For `p` true
it is `𝒢(ζ)`, for the high nodes `𝒢_hi(ζ)` and for the low nodes `𝒢_lo(ζ)`. -/
noncomputable def networkVariation (H : CutGraph V E) (p : Finset V → Prop) (ζ : Finset V → ℝ) : ℝ :=
  (∑ e with p {H.graph.src e} ∧ p {H.graph.tgt e},
      S.edgeCap H e * |ζ {H.graph.src e} - ζ {H.graph.tgt e}|) +
    ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C ∧ p C ∧ p C',
      S.linkCap H C * |ζ C - ζ C'|

open scoped Classical in
/-- The price that a node `C` of a copy gets from prices on `ℱ_i` (Definition 8.11). "Every node of a
copy that remains after suppression comes from one node of `ℱ_i`, and it gets the price of this node."
Suppression removes a node with one child, so of all nodes with the leaf set `C` the one of the lowest
level remains. -/
noncomputable def copyPrice (z : ℕ → Finset V → ℝ) (C : Finset V) : ℝ :=
  if h : ∃ j v, 1 ≤ j ∧ j ≤ S.i ∧ v ∈ C ∧ group S.P S.i j v ∩ block S.cand v = C then
    z (Nat.find h) (group S.P S.i (Nat.find h) (Classical.choose (Nat.find_spec h)))
  else 0

/-- The children of the candidates (Definition 8.10): the sets `T ∩ V_lo` and `T ∩ V_hi`. -/
def children (f : SplitFlow V E) : Setoid V where
  r v v' := S.cand v v' ∧ (f.low {v} ↔ f.low {v'})
  iseqv := ⟨fun v => ⟨S.cand.refl v, Iff.rfl⟩, fun h => ⟨S.cand.symm h.1, h.2.symm⟩,
    fun h h' => ⟨S.cand.trans h.1 h'.1, h.2.trans h'.2⟩⟩

end SplitData

/-- The split of a round (Definition 8.10): factor `Λ`, and the weight `d_i(v)` on the side of `v`. -/
noncomputable def roundData (H : CutGraph V E) (P : ℕ → Setoid V) (i : ℕ) (cand : Setoid V)
    (isLeft : V → Bool) : SplitData V where
  P := P
  i := i
  cand := cand
  τ := H.Λ
  νL v := if isLeft v then H.crossing (P i) v else 0
  νR v := if isLeft v then 0 else H.crossing (P i) v

/-- The last split of a transition (Algorithm 6): factor `16`, left weights `16 t` and right weights
`d_i`, where `t(v)` is the weight of the edges at `v` between different candidates. -/
noncomputable def lastData (H : CutGraph V E) (P : ℕ → Setoid V) (i : ℕ) (cand : Setoid V) :
    SplitData V where
  P := P
  i := i
  cand := cand
  τ := 16
  νL v := 16 * H.crossing cand v
  νR v := H.crossing (P i) v

/-- `v` is marked after a round (Definition 8.14): it has `d(v) > 0`, and it is high and was on the right
side, or it is low and was on the left side. -/
def IsMarked (H : CutGraph V E) (P : Setoid V) (isLeft : V → Bool) (f : SplitFlow V E) (v : V) : Prop :=
  0 < H.crossing P v ∧ (f.low {v} ↔ isLeft v = true)

end MinCostFlowRandomizedNearLinear
