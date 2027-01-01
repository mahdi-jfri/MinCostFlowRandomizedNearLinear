module

public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Program.Section5Data

/-!
# The data of the programs of Section 4

How the augmented instance, its split instance, prices and flows are stored.

The given instance has the vertices `0, …, n - 1`, and the root gets the number `n`. The arcs of the
augmented instance get the numbers `0, …, k - 1`, first the arcs of the grouped instance and then the root
arcs. The private vertex of arc `i` gets the number `n + 1 + i`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-- The number of a vertex of the augmented instance. The root has the number `n`. -/
def vertexNumber {n : ℕ} (v : Option (Fin n)) : ℕ :=
  v.elim n fun v => v

/-- The augmented instance with its parameter `h`, as it is stored. The split instance has no further
data. -/
structure StoredInstance where
  /-- The number of vertices of the given instance. -/
  n : ℕ
  /-- The parameter `h`, with `N = 2^h`. -/
  h : ℕ
  /-- The arcs of the augmented instance: tail, head, capacity and cost. -/
  arcs : List (ℕ × ℕ × ℕ × ℤ)
  /-- The net inflows of the given instance. The root has net inflow `0`. -/
  inflow : List ℤ

namespace StoredInstance

/-- The number `k` of arcs of the augmented instance. -/
abbrev k (A : StoredInstance) : ℕ := A.arcs.length

/-- How the data are stored. -/
def layout : Layout StoredInstance :=
  (Layout.nat.prod (Layout.nat.prod
    ((Layout.nat.prod (Layout.nat.prod (Layout.nat.prod .int))).list.prod Layout.int.list))).comap
    fun A => (A.n, A.h, A.arcs, A.inflow)

/-- `A` stores the augmented instance of `J`, and `num` gives the numbers of its arcs. -/
structure Stores {n m : ℕ} (A : StoredInstance) (J : FlowInstance (Fin n) (Fin m))
    (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k) : Prop where
  /-- The number of vertices. -/
  n_eq : A.n = n
  /-- The parameter `h`. -/
  h_eq : A.h = J.logN
  /-- The arcs. -/
  arc : ∀ i, A.arcs[num i] = (vertexNumber (J.augmented.graph.src i),
    vertexNumber (J.augmented.graph.tgt i), J.augmented.capacity i, J.augmented.cost i)
  /-- The arcs of the grouped instance come first. -/
  group_lt : ∀ g, (num (.inl g) : ℕ) < J.groups.card
  /-- The root arcs `r v` and `v r` follow, vertex by vertex. -/
  root_num : ∀ v b, (num (.inr (v, b)) : ℕ) = J.groups.card + 2 * v + if b then 0 else 1
  /-- The net inflows. -/
  inflow : A.inflow = List.ofFn J.inflow

/-- `A` stores the augmented instance of some instance with `n ≥ 1` vertices whose net inflows sum to
zero. -/
def IsStored (A : StoredInstance) : Prop :=
  ∃ (n m : ℕ) (J : FlowInstance (Fin n) (Fin m)) (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k),
    1 ≤ n ∧ ∑ v, J.inflow v = 0 ∧ A.Stores J num

/-- `p` can be prices that are multiples of `N^-12` and at most `N^31` in magnitude, one for each vertex of
the split graph. They are stored in multiples of `N^-12`. -/
structure IsPriceList (A : StoredInstance) (p : List ℤ) : Prop where
  /-- One price for each vertex of the split graph. -/
  length_eq : p.length = A.n + 1 + A.k
  /-- The prices are at most `N^31` in magnitude. -/
  le : ∀ a ∈ p, |a| ≤ 2 ^ (43 * A.h)

/-- `p` can be grounded prices that are multiples of `N^-12` and at most `N^31` in magnitude. -/
structure IsPrices (A : StoredInstance) (p : List ℤ) : Prop extends A.IsPriceList p where
  /-- The root has price zero. -/
  root : p.getD A.n 0 = 0

/-- `f` and `q` can be an integral flow and integral prices in the augmented instance. Their entries have
`O(h)` bits. -/
structure IsPair (A : StoredInstance) (f : List ℕ) (q : List ℤ) : Prop where
  /-- One amount for each arc. -/
  f_length : f.length = A.k
  /-- The amounts have `O(h)` bits. -/
  f_le : ∀ a ∈ f, a ≤ 2 ^ (32 * A.h)
  /-- One price for each vertex. -/
  q_length : q.length = A.n + 1
  /-- The prices have `O(h)` bits. -/
  q_le : ∀ a ∈ q, |a| ≤ 2 ^ (32 * A.h)

end StoredInstance

section Vectors

variable {n m k : ℕ} {J : FlowInstance (Fin n) (Fin m)}

/-- The number of a vertex of the split graph. -/
def splitNumber (num : J.groups ⊕ Fin n × Bool ≃ Fin k) : SplitVertex J → ℕ :=
  Sum.elim vertexNumber fun i => n + 1 + num i

/-- The prices on the split graph that the list `p` stores, in multiples of `N^-12`. -/
noncomputable def priceVector (num : J.groups ⊕ Fin n × Bool ≃ Fin k) (p : List ℤ) :
    SplitVertex J → ℝ :=
  fun x => dyadic (12 * J.logN) p (splitNumber num x)

/-- The amounts on the arcs of the augmented instance that the list `f` stores. -/
def flowVector (num : J.groups ⊕ Fin n × Bool ≃ Fin k) (f : List ℕ) : J.groups ⊕ Fin n × Bool → ℝ :=
  fun i => f.getD (num i) 0

/-- The integral prices on the vertices of the augmented instance that the list `q` stores. -/
def integralPrices (n : ℕ) (q : List ℤ) : Option (Fin n) → ℝ :=
  fun v => q.getD (vertexNumber v) 0

/-- The scale `γ = 2^j N^-10`. -/
noncomputable def scaleAt (J : FlowInstance (Fin n) (Fin m)) (j : ℕ) : ℝ :=
  2 ^ j / (J.bigN : ℝ) ^ 10

/-- The error `E_γ(γ (η - B_sᵀ P))` of the stored prices `p` at the scale `γ`. -/
noncomputable def priceError (num : J.groups ⊕ Fin n × Bool ≃ Fin k) (y : SplitEdge J → ℝ)
    (Pstar : SplitVertex J → ℝ) (γ : ℝ) (p : List ℤ) : ℝ :=
  J.error y Pstar γ (J.scaledCost γ (priceVector num p))

end Vectors

/-- The number of random bits of Algorithm 1: `18 h + 1` scales, each with the bits of Lemma 5.3. It is
`O(h⁴)`. -/
def loopBits (h : ℕ) : ℕ :=
  (18 * h + 1) * testBits h

/-! ## The given instance -/

/-- A flow instance with its numbers of vertices and arcs. -/
abbrev AnyInstance : Type :=
  Σ (n : ℕ) (m : ℕ), FlowInstance (Fin n) (Fin m)

/-- What Algorithm 2 prepares before its attempts. -/
structure Prepared where
  /-- Whether the net inflows sum to zero. -/
  balanced : Bool
  /-- The augmented instance. -/
  A : StoredInstance
  /-- The arcs of the given instance: tail, head, capacity and cost. -/
  arcs : List (ℕ × ℕ × ℕ × ℤ)
  /-- For every arc of the given instance of positive capacity the number of its group. -/
  group : List ℕ

namespace Prepared

/-- `P` holds the arcs of `J` and, if the net inflows of `J` sum to zero, its augmented instance with the
numbers `num` of the arcs. -/
structure Stores {n m : ℕ} (P : Prepared) (J : FlowInstance (Fin n) (Fin m))
    (num : J.groups ⊕ Fin n × Bool ≃ Fin P.A.k) : Prop where
  /-- The augmented instance. -/
  stored : P.A.Stores J num
  /-- The given arcs. -/
  arcs : P.arcs = List.ofFn fun i =>
    ((J.graph.src i : ℕ), (J.graph.tgt i : ℕ), J.capacity i, J.cost i)
  /-- One group for each arc. -/
  group_length : P.group.length = m
  /-- The groups of the arcs. -/
  group : ∀ i (hi : 0 < J.capacity i), P.group.getD i 0 =
    num (.inl ⟨J.arcKey i, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩)

/-- `P` is what Algorithm 2 prepares for some instance with `n ≥ 1` vertices whose net inflows sum to
zero. -/
def IsStored (P : Prepared) : Prop :=
  ∃ (n m : ℕ) (J : FlowInstance (Fin n) (Fin m)) (num : J.groups ⊕ Fin n × Bool ≃ Fin P.A.k),
    1 ≤ n ∧ ∑ v, J.inflow v = 0 ∧ P.Stores J num

/-- The number of bits of the numbers in the prepared data. -/
def size (P : Prepared) : ℕ := P.A.h + Nat.size P.arcs.length

/-- How the prepared data are stored. -/
def layout : Layout Prepared :=
  (Layout.bool.prod (StoredInstance.layout.prod
    ((Layout.nat.prod (Layout.nat.prod (Layout.nat.prod .int))).list.prod Layout.nat.list))).comap
    fun P => (P.balanced, P.A, P.arcs, P.group)

end Prepared

end MinCostFlowRandomizedNearLinear
