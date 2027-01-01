module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Order

/-!
# The input of the pairing and the first records

The input as lists of numbers, and the program that makes "one record for every edge, link, and spoke with
a positive amount in the direction of the flow".
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

open FlowRecord

variable {X Y Z : Type*}

/-! ## Rules with a common bound on the time -/

section Time

variable {A : Layout X} {B : Layout Y} {C : Layout Z} {dom : X → Prop} {size T : X → ℕ}

/-- Apply `G` to the result of `F`. -/
theorem opT {G : Y → Z} {dom' : Y → Prop} {sz tm : Y → ℕ} (K : ℕ) (hG : Computes B C G dom' sz tm)
    {F : X → Y} (hF : Computes A B F dom size T) (hdom : ∀ x, dom x → dom' (F x))
    (hsz : ∀ x, dom x → sz (F x) ≤ K * (size x + 1))
    (htm : ∀ x, dom x → tm (F x) ≤ K * (T x + 1)) :
    Computes A C (fun x => G (F x)) dom size T := by
  have h1 : ∀ x, size x ≤ (K + 1) * (size x + 1) := fun x =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
  have h2 : ∀ x, K * (size x + 1) ≤ (K + 1) * (size x + 1) := fun x =>
    Nat.mul_le_mul_right _ (Nat.le_succ K)
  have hF' : Computes A B F dom (fun x => (K + 1) * (size x + 1)) T :=
    hF.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun x _ => by have := h1 x; omega) fun x _ => by omega
  refine (Computes.comp hG hF' hdom fun x hx => (hsz x hx).trans (h2 x)).weaken (K + 1)
    (fun _ h => h) (fun _ _ => rfl) (fun x _ => le_rfl) fun x hx => ?_
  have := htm x hx
  have e : (K + 1) * (T x + 1) = K * (T x + 1) + (T x + 1) := by ring
  omega

theorem pairT {F : X → Y} {G : X → Z} (hF : Computes A B F dom size T) (hG : Computes A C G dom size T) :
    Computes A (B.prod C) (fun x => (F x, G x)) dom size T :=
  (Computes.pair hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

theorem toT {F : X → Y} (hF : TreeLog A B F dom size) (h : ∀ x, dom x → size x ≤ T x) :
    Computes A B F dom size T :=
  hF.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => by have := h x hx; omega

theorem rangeT {N : X → ℕ} (K : ℕ) (hN : Computes A .nat N dom size T)
    (h : ∀ x, dom x → N x ≤ K * (T x + 1)) :
    Computes A Layout.nat.list (fun x => List.range (N x)) dom size T :=
  opT K (Computes.range fun _ => 0) hN (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) h

/-- The entries that `f` keeps, for a list `l x`. -/
theorem filterMapT {f : X × Y → Option Z} {dom' : X × Y → Prop} {l : X → List Y} (K : ℕ)
    (hf : TreeLog (A.prod B) C.option f dom' fun y => size y.1) (hl : Computes A B.list l dom size T)
    (h : ∀ x, dom x → ∀ y ∈ l x, dom' (x, y))
    (ht : ∀ x, dom x → (l x).length * (size x + 1) ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (l x).filterMap fun y => f (x, y)) dom size T := by
  have h0 : Computes A A (fun x => x) dom size T := (TreeFast.id A dom size).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => Nat.zero_le _
  refine opT (K + 1) (Computes.filterMap hf (fun x => size x.1) fun _ _ _ _ => le_rfl) (pairT h0 hl)
    (fun x hx => h x hx) (fun x _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)))
    fun x hx => ?_
  dsimp only
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  exact (ht x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

theorem appendT {F G : X → List Y} (K : ℕ) (hF : Computes A B.list F dom size T)
    (hG : Computes A B.list G dom size T) (h : ∀ x, dom x → (F x).length + (G x).length ≤ K * (T x + 1)) :
    Computes A B.list (fun x => F x ++ G x) dom size T :=
  opT K (Computes.append B fun _ => 0) (pairT hF hG) (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) h

/-- The length of a list. -/
theorem lengthL {F : X → List Y} (hF : TreeLog A B.list F dom size) :
    TreeLog A .nat (fun x => (F x).length) dom size :=
  op 0 (Computes.length B fun _ => 0) hF (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

end Time

/-! ## The input -/

/-- The input of the pairing as it is stored. -/
abbrev Raw := (ℕ × ℕ × (ℕ × List (ℕ × ℕ)) × List ℕ) × List (List ℕ) × List ℕ × List Bool ×
  List ℤ × List (ℕ × ℕ × ℤ) × List ℤ × List ℤ × List Bool

/-- How the input is stored. -/
def rawL : Layout Raw :=
  .prod (.prod .nat (.prod .nat (.prod (.prod .nat (Layout.prod .nat .nat).list) Layout.nat.list)))
    (.prod Layout.nat.list.list (.prod Layout.nat.list (.prod Layout.bool.list (.prod Layout.int.list
      (.prod (Layout.prod .nat (.prod .nat .int)).list (.prod Layout.int.list
        (.prod Layout.int.list Layout.bool.list)))))))

namespace Raw

variable (R : Raw)

/-- The parameter `κ`. -/
def κ : ℕ := R.1.1
/-- The number of rounds. -/
def rounds : ℕ := R.1.2.1
/-- The number of vertices. -/
def n : ℕ := R.1.2.2.1.1
/-- The edges. -/
def edges : List (ℕ × ℕ) := R.1.2.2.1.2
/-- The weights. -/
def w : List ℕ := R.1.2.2.2
/-- The partitions. -/
def parts : List (List ℕ) := R.2.1
/-- The amounts on the edges. -/
def edge : List ℤ := R.2.2.2.2.1
/-- The links with their amounts. -/
def links : List (ℕ × ℕ × ℤ) := R.2.2.2.2.2.1
/-- The amounts on the left spokes. -/
def left : List ℤ := R.2.2.2.2.2.2.1
/-- The amounts on the right spokes. -/
def right : List ℤ := R.2.2.2.2.2.2.2.1
/-- The low vertices. -/
def low : List Bool := R.2.2.2.2.2.2.2.2

end Raw

section Access

variable {A : Layout X} {dom : X → Prop} {size : X → ℕ} {F : X → Raw}

theorem rκ (h : TreeLog A rawL F dom size) : TreeLog A .nat (fun x => (F x).κ) dom size :=
  fst (F := fun x => (F x).1) (fst h)

theorem rRounds (h : TreeLog A rawL F dom size) : TreeLog A .nat (fun x => (F x).rounds) dom size :=
  fst (F := fun x => (F x).1.2) (snd (F := fun x => (F x).1) (fst h))

theorem rGraph (h : TreeLog A rawL F dom size) :
    TreeLog A (.prod .nat (Layout.prod .nat .nat).list) (fun x => (F x).1.2.2.1) dom size :=
  fst (F := fun x => (F x).1.2.2) (snd (F := fun x => (F x).1.2) (snd (F := fun x => (F x).1) (fst h)))

theorem rn (h : TreeLog A rawL F dom size) : TreeLog A .nat (fun x => (F x).n) dom size :=
  fst (F := fun x => (F x).1.2.2.1) (rGraph h)

theorem rEdges (h : TreeLog A rawL F dom size) :
    TreeLog A (Layout.prod .nat .nat).list (fun x => (F x).edges) dom size :=
  snd (F := fun x => (F x).1.2.2.1) (rGraph h)

theorem rw' (h : TreeLog A rawL F dom size) : TreeLog A Layout.nat.list (fun x => (F x).w) dom size :=
  snd (F := fun x => (F x).1.2.2) (snd (F := fun x => (F x).1.2) (snd (F := fun x => (F x).1) (fst h)))

theorem rParts (h : TreeLog A rawL F dom size) :
    TreeLog A Layout.nat.list.list (fun x => (F x).parts) dom size :=
  fst (F := fun x => (F x).2) (snd h)

theorem rFlow (h : TreeLog A rawL F dom size) :
    TreeLog A (.prod Layout.int.list (.prod (Layout.prod .nat (.prod .nat .int)).list
      (.prod Layout.int.list (.prod Layout.int.list Layout.bool.list))))
      (fun x => (F x).2.2.2.2) dom size :=
  snd (F := fun x => (F x).2.2.2) (snd (F := fun x => (F x).2.2) (snd (F := fun x => (F x).2) (snd h)))

theorem rEdge (h : TreeLog A rawL F dom size) :
    TreeLog A Layout.int.list (fun x => (F x).edge) dom size :=
  fst (F := fun x => (F x).2.2.2.2) (rFlow h)

theorem rLinks (h : TreeLog A rawL F dom size) :
    TreeLog A (Layout.prod .nat (.prod .nat .int)).list (fun x => (F x).links) dom size :=
  fst (F := fun x => (F x).2.2.2.2.2) (snd (F := fun x => (F x).2.2.2.2) (rFlow h))

theorem rSpokes (h : TreeLog A rawL F dom size) :
    TreeLog A (.prod Layout.int.list (.prod Layout.int.list Layout.bool.list))
      (fun x => (F x).2.2.2.2.2.2) dom size :=
  snd (F := fun x => (F x).2.2.2.2.2) (snd (F := fun x => (F x).2.2.2.2) (rFlow h))

theorem rLeft (h : TreeLog A rawL F dom size) :
    TreeLog A Layout.int.list (fun x => (F x).left) dom size :=
  fst (F := fun x => (F x).2.2.2.2.2.2) (rSpokes h)

theorem rRight (h : TreeLog A rawL F dom size) :
    TreeLog A Layout.int.list (fun x => (F x).right) dom size :=
  fst (F := fun x => (F x).2.2.2.2.2.2.2) (snd (F := fun x => (F x).2.2.2.2.2.2) (rSpokes h))

theorem rLow (h : TreeLog A rawL F dom size) :
    TreeLog A Layout.bool.list (fun x => (F x).low) dom size :=
  snd (F := fun x => (F x).2.2.2.2.2.2.2) (snd (F := fun x => (F x).2.2.2.2.2.2) (rSpokes h))

end Access

/-! ## The first records -/

/-- The record of an edge from `a` to `b` with the signed amount `z`, in the direction of the flow. -/
def arc (a b : ℕ) (z : ℤ) : Option Rec :=
  if decide (z < 0) then some (b, a, z.natAbs)
  else if decide (z.natAbs = 0) then none else some (a, b, z.natAbs)

/-- The amount on the spoke of `v`, with a sign. -/
def Raw.spoke (R : Raw) (v : ℕ) : ℤ := R.left.getD v 0 - R.right.getD v 0

/-- The records at the start: one for each edge, link and spoke with a nonzero amount. The terminal of `v`
has the number `2 n + v`. -/
def recs₀ (R : Raw) : List Rec :=
  ((List.range R.edges.length).filterMap fun e =>
    arc (R.edges.getD e (0, 0)).1 (R.edges.getD e (0, 0)).2 (R.edge.getD e 0)) ++
  ((R.links.filterMap fun a => arc a.1 a.2.1 a.2.2) ++
    (List.range R.n).filterMap fun v => arc (R.n + R.n + v) v (R.spoke v))

/-- What we know about the input. -/
structure Good (R : Raw) : Prop where
  size_le : R.edges.length + 3 * R.n ≤ 2 ^ R.κ
  links_le : R.links.length ≤ 2 * R.n
  rounds_le : R.rounds ≤ 2 ^ (3 * R.κ)
  edges_ok : ∀ e ∈ R.edges, e.1 < R.n ∧ e.2 < R.n ∧ e.1 ≠ e.2
  links_ok : ∀ a ∈ R.links, a.1 < 2 * R.n ∧ a.2.1 < 2 * R.n ∧ a.1 ≠ a.2.1
  w_length : R.w.length = R.edges.length
  w_sum : R.w.sum ≤ 2 ^ R.κ
  parts_ne : R.parts ≠ []
  parts_le : R.parts.length ≤ 2 ^ R.κ
  part_length : ∀ P ∈ R.parts, P.length = R.n
  edge_length : R.edge.length = R.edges.length
  left_length : R.left.length = R.n
  right_length : R.right.length = R.n
  low_length : R.n ≤ R.low.length
  edge_lt : ∀ z ∈ R.edge, z.natAbs < 2 ^ (90 * R.κ)
  link_lt : ∀ a ∈ R.links, a.2.2.natAbs < 2 ^ (90 * R.κ)
  left_lt : ∀ z ∈ R.left, z.natAbs < 2 ^ (90 * R.κ)
  right_lt : ∀ z ∈ R.right, z.natAbs < 2 ^ (90 * R.κ)
  net : ∀ x < 2 * R.n, netInflow x (((recs₀ R).map toRec : List (FlowRecord ℕ)) : Multiset _) = 0

/-- The size of the graph, plus one. -/
def Raw.σ (R : Raw) : ℕ := R.n + R.edges.length + 1

/-- The bound on the time. -/
def Raw.time (R : Raw) : ℕ := R.σ * (R.κ + 1) * (R.κ + 1)

theorem Raw.σ_time (R : Raw) : R.σ * (R.κ + 1) ≤ R.time := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem Raw.κ_time (R : Raw) : R.κ ≤ R.time :=
  (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans R.σ_time)

/-- A bound on the time from a bound on the number of steps. -/
theorem Raw.time_of_le (R : Raw) {N K : ℕ} (h : N ≤ K * R.σ) : N * (R.κ + 1) ≤ K * (R.time + 1) :=
  calc N * (R.κ + 1) ≤ K * R.σ * (R.κ + 1) := Nat.mul_le_mul_right _ h
    _ = K * (R.σ * (R.κ + 1)) := Nat.mul_assoc _ _ _
    _ ≤ K * (R.time + 1) := Nat.mul_le_mul_left _ (R.σ_time.trans (Nat.le_succ _))

theorem Raw.time_of_le' (R : Raw) {N K : ℕ} (h : N ≤ K * R.σ) : N ≤ K * (R.time + 1) :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (R.time_of_le h)

theorem length_filterMap_le' {α β : Type*} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := List.length_filterMap_le f l

theorem recs₀_length {R : Raw} (h : Good R) : (recs₀ R).length ≤ R.edges.length + 3 * R.n := by
  unfold recs₀
  rw [List.length_append, List.length_append]
  have h1 := length_filterMap_le' (fun e =>
    arc (R.edges.getD e (0, 0)).1 (R.edges.getD e (0, 0)).2 (R.edge.getD e 0)) (List.range R.edges.length)
  have h2 := length_filterMap_le' (fun a : ℕ × ℕ × ℤ => arc a.1 a.2.1 a.2.2) R.links
  have h3 := length_filterMap_le' (fun v => arc (R.n + R.n + v) v (R.spoke v)) (List.range R.n)
  rw [List.length_range] at h1 h3
  have := h.links_le
  omega

theorem arc_some {a b : ℕ} {z : ℤ} {r : Rec} (h : arc a b z = some r) :
    r.2.2 = z.natAbs ∧ 0 < r.2.2 ∧ ((r.1 = a ∧ r.2.1 = b) ∨ (r.1 = b ∧ r.2.1 = a)) := by
  unfold arc at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some_injective _ h
    have : z < 0 := by simpa using h1
    exact ⟨rfl, Int.natAbs_pos.2 this.ne, .inr ⟨rfl, rfl⟩⟩
  · obtain rfl := Option.some_injective _ h
    have : z.natAbs ≠ 0 := by simpa using h2
    exact ⟨rfl, Nat.pos_of_ne_zero this, .inl ⟨rfl, rfl⟩⟩

theorem getD_mem {α : Type*} {l : List α} {i : ℕ} (h : i < l.length) (d : α) : l.getD i d ∈ l := by
  have e : l.getD i d = l[i] := by simp [List.getD, h]
  rw [e]; exact List.getElem_mem h

theorem Good.spoke_lt {R : Raw} (h : Good R) {v : ℕ} (hv : v < R.n) :
    (R.spoke v).natAbs < 2 ^ (90 * (R.κ + 1)) := by
  have h1 := h.left_lt _ (getD_mem (h.left_length ▸ hv) 0)
  have h2 := h.right_lt _ (getD_mem (h.right_length ▸ hv) 0)
  have h3 : 2 * 2 ^ (90 * R.κ) ≤ 2 ^ (90 * (R.κ + 1)) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 := Int.natAbs_sub_le (R.left.getD v 0) (R.right.getD v 0)
  unfold Raw.spoke
  omega

/-- The bounds for the first records. -/
theorem recs₀_ok {R : Raw} (h : Good R) : ∀ r ∈ recs₀ R,
    r.1 < 3 * R.n ∧ r.2.1 < 3 * R.n ∧ r.1 ≠ r.2.1 ∧ 0 < r.2.2 ∧ r.2.2 < 2 ^ (90 * (R.κ + 1)) := by
  have hp : 2 ^ (90 * R.κ) ≤ 2 ^ (90 * (R.κ + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  intro r hr
  unfold recs₀ at hr
  simp only [List.mem_append, List.mem_filterMap, List.mem_range] at hr
  rcases hr with ⟨e, he, hr⟩ | ⟨a, ha, hr⟩ | ⟨v, hv, hr⟩
  · obtain ⟨h1, h2, h3⟩ := arc_some hr
    obtain ⟨g1, g2, g3⟩ := h.edges_ok _ (getD_mem he (0, 0))
    have g4 := h.edge_lt _ (getD_mem (h.edge_length ▸ he) 0)
    refine ⟨?_, ?_, ?_, h2, by omega⟩ <;> rcases h3 with h3 | h3 <;> omega
  · obtain ⟨h1, h2, h3⟩ := arc_some hr
    obtain ⟨g1, g2, g3⟩ := h.links_ok a ha
    have g4 := h.link_lt a ha
    refine ⟨?_, ?_, ?_, h2, by omega⟩ <;> rcases h3 with h3 | h3 <;> omega
  · obtain ⟨h1, h2, h3⟩ := arc_some hr
    have g4 := h.spoke_lt hv
    refine ⟨?_, ?_, ?_, h2, by omega⟩ <;> rcases h3 with h3 | h3 <;> omega

section ArcProgram

variable {A : Layout X} {dom : X → Prop} {size : X → ℕ}

theorem arc_log (K : ℕ) {a b : X → ℕ} {z : X → ℤ} (ha : TreeLog A .nat a dom size)
    (hb : TreeLog A .nat b dom size) (hz : TreeLog A .int z dom size)
    (h : ∀ x, dom x → Small K (size x) (z x).natAbs) :
    TreeLog A recL.option (fun x => arc (a x) (b x) (z x)) dom size := by
  have h1 : TreeLog A .bool (fun x => decide (z x < 0)) dom size :=
    op K computes_isNeg hz (fun _ _ => trivial) h fun _ _ => Nat.zero_le _
  have h2 : TreeLog A .nat (fun x => (z x).natAbs) dom size :=
    op K computes_natAbs hz (fun _ _ => trivial) h fun _ _ => Nat.zero_le _
  exact ite h1 ((optSome (recMk hb ha h2)).mono (fun _ h => h.1) fun _ _ => rfl)
    (ite ((eq h2 (const 0)).mono (fun _ h => h.1) fun _ _ => rfl) optNone
      ((optSome (recMk ha hb h2)).mono (fun _ h => h.1.1) fun _ _ => rfl))

theorem small_nat {a s K : ℕ} (hK : 1 ≤ K) (h : a < 2 ^ (s + 1)) : Small K s a :=
  small_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hK)))

theorem recs₀_log : Computes rawL recL.list recs₀ Good Raw.κ Raw.time := by
  have hself : TreeLog rawL rawL (fun R => R) Good Raw.κ := self
  have ht := fun (R : Raw) (_ : Good R) => R.κ_time
  have hσ : ∀ R : Raw, R.σ = R.n + R.edges.length + 1 := fun _ => rfl
  have hp : ∀ s, 2 ^ (90 * s) ≤ 2 ^ (90 * (s + 1)) := fun s =>
    Nat.pow_le_pow_right (by norm_num) (by omega)
  -- The edges.
  have h1 : Computes rawL recL.list (fun R => (List.range R.edges.length).filterMap fun e =>
      arc (R.edges.getD e (0, 0)).1 (R.edges.getD e (0, 0)).2 (R.edge.getD e 0)) Good Raw.κ Raw.time := by
    refine filterMapT (B := .nat) (dom' := fun y => Good y.1 ∧ y.2 < y.1.edges.length) 1
      (f := fun y : Raw × ℕ => arc (y.1.edges.getD y.2 (0, 0)).1 (y.1.edges.getD y.2 (0, 0)).2
        (y.1.edge.getD y.2 0)) ?_
      (rangeT 1 (toT (lengthL (rEdges hself)) ht) fun R _ => R.time_of_le' (by rw [hσ]; omega))
      (fun R hR e he => ⟨hR, List.mem_range.1 he⟩) fun R _ => by
        rw [List.length_range]; exact R.time_of_le (by rw [hσ]; omega)
    have g0 : TreeLog (rawL.prod .nat) rawL (fun y => y.1)
      (fun y => Good y.1 ∧ y.2 < y.1.edges.length) (fun y => y.1.κ) := fst self
    have g1 := get (0, 0) (rEdges g0) (snd self) fun y hy => hy.2
    exact arc_log 90 (fst g1) (snd g1) (get 0 (rEdge g0) (snd self) fun y hy => by
      rw [hy.1.edge_length]; exact hy.2) fun y hy => small_of_lt
        ((hy.1.edge_lt _ (getD_mem (by rw [hy.1.edge_length]; exact hy.2) 0)).trans_le (hp _))
  -- The links.
  have h2 : Computes rawL recL.list (fun R => R.links.filterMap fun a => arc a.1 a.2.1 a.2.2) Good
      Raw.κ Raw.time := by
    refine filterMapT (B := .prod .nat (.prod .nat .int)) (dom' := fun y => Good y.1 ∧ y.2 ∈ y.1.links) 2
      (f := fun y : Raw × (ℕ × ℕ × ℤ) => arc y.2.1 y.2.2.1 y.2.2.2) ?_ (toT (rLinks hself) ht)
      (fun R hR a ha => ⟨hR, ha⟩) fun R hR => by
        have := hR.links_le; exact R.time_of_le (by rw [hσ]; omega)
    have g0 : TreeLog (rawL.prod (.prod .nat (.prod .nat .int))) (.prod .nat (.prod .nat .int))
      (fun y => y.2) (fun y => Good y.1 ∧ y.2 ∈ y.1.links) (fun y => y.1.κ) := snd self
    exact arc_log 90 (fst g0) (fst (snd g0)) (snd (snd g0)) fun y hy =>
      small_of_lt ((hy.1.link_lt _ hy.2).trans_le (hp _))
  -- The spokes.
  have h3 : Computes rawL recL.list (fun R => (List.range R.n).filterMap fun v =>
      arc (R.n + R.n + v) v (R.spoke v)) Good Raw.κ Raw.time := by
    refine filterMapT (B := .nat) (dom' := fun y => Good y.1 ∧ y.2 < y.1.n) 1
      (f := fun y : Raw × ℕ => arc (y.1.n + y.1.n + y.2) y.2 (y.1.spoke y.2)) ?_
      (rangeT 1 (toT (rn hself) ht) fun R _ => R.time_of_le' (by rw [hσ]; omega))
      (fun R hR e he => ⟨hR, List.mem_range.1 he⟩) fun R _ => by
        rw [List.length_range]; exact R.time_of_le (by rw [hσ]; omega)
    have g0 : TreeLog (rawL.prod .nat) rawL (fun y => y.1) (fun y => Good y.1 ∧ y.2 < y.1.n)
      (fun y => y.1.κ) := fst self
    have hv : TreeLog (rawL.prod .nat) .nat (fun y => y.2) (fun y => Good y.1 ∧ y.2 < y.1.n)
      (fun y => y.1.κ) := snd self
    have hb : ∀ y : Raw × ℕ, Good y.1 ∧ y.2 < y.1.n → 3 * y.1.n < 2 ^ (y.1.κ + 1) := fun y hy => by
      have := hy.1.size_le
      have := Nat.two_pow_pos y.1.κ
      rw [pow_succ]; omega
    refine arc_log 90 (add 1 (add 1 (rn g0) (rn g0) (fun y hy => small_nat le_rfl (by
      have := hb y hy; omega)) fun y hy => small_nat le_rfl (by have := hb y hy; omega)) hv
      (fun y hy => small_nat le_rfl (by have := hb y hy; omega))
      fun y hy => small_nat le_rfl (by have := hb y hy; have := hy.2; omega)) hv ?_
      fun y hy => small_of_lt (hy.1.spoke_lt hy.2)
    refine op 180 computes_int_sub (pair (get 0 (rLeft g0) hv fun y hy => by
      rw [hy.1.left_length]; exact hy.2) (get 0 (rRight g0) hv fun y hy => by
      rw [hy.1.right_length]; exact hy.2)) (fun _ _ => trivial) (fun y hy => ?_) fun _ _ => Nat.zero_le _
    have k1 := Nat.size_le.2 (hy.1.left_lt _ (getD_mem (hy.1.left_length ▸ hy.2) 0))
    have k2 := Nat.size_le.2 (hy.1.right_lt _ (getD_mem (hy.1.right_length ▸ hy.2) 0))
    unfold intBits₂
    dsimp only
    omega
  refine appendT 3 h1 (appendT 3 h2 h3 fun R hR => ?_) fun R hR => R.time_of_le' ?_
  · have := recs₀_length hR
    unfold recs₀ at this
    rw [List.length_append, List.length_append] at this
    exact R.time_of_le' (by rw [hσ]; omega)
  · have := recs₀_length hR
    unfold recs₀ at this
    rw [List.length_append] at this
    rw [hσ]; omega

end ArcProgram

/-! ## The first state -/

/-- The records of a list with their places as ids. -/
def numbered (l : List Rec) (d : List ℕ) : List (ℕ × Rec) := d.map fun i => (i, l.getD i (0, 0, 0))

/-- The state with the records of `y.2.2`. -/
def build (y : ℕ × ℕ × List Rec) : St :=
  (List.range y.2.2.length).foldl
    (fun st i => (st.1, st.2.1, keyedInsert st.2.2 i (y.2.2.getD i (0, 0, 0)))) (y.1, y.2.1, [])

/-- The bounds for the input of `build`. -/
structure BuildOk (y : ℕ × ℕ × List Rec) : Prop where
  le : y.2.1 ≤ 2 ^ y.1
  length_le : y.2.2.length ≤ 2 ^ y.1
  recs : ∀ r ∈ y.2.2, r.1 < 2 ^ y.1 ∧ r.2.1 < 2 ^ y.1 ∧ r.1 ≠ r.2.1 ∧ 0 < r.2.2 ∧
    r.2.2 < 2 ^ (90 * (y.1 + 1))

theorem insert_last {V : Type*} {l : List (ℕ × V)} {k : ℕ} (h : ∀ a ∈ l, a.1 < k) (v : V) :
    keyedInsert l k v = l ++ [(k, v)] := by
  unfold keyedInsert
  rw [List.filter_eq_self.2 fun a ha => by simpa using h a ha,
    List.filter_eq_nil_iff.2 fun a ha => by simpa using (h a ha).le]

theorem numbered_ok {y : ℕ × ℕ × List Rec} (h : BuildOk y) {k : ℕ} (hk : k ≤ y.2.2.length) :
    Ok (y.1, y.2.1, numbered y.2.2 (List.range k)) := by
  refine ⟨?_, fun p hp => ?_, h.le⟩
  · exact List.pairwise_map.2 List.pairwise_lt_range
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    have hi := (List.mem_range.1 hi).trans_le hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.recs _ (getD_mem hi (0, 0, 0))
    exact ⟨hi.trans_le h.length_le, h1, h2, h3, h4, h5⟩

/-- The program that makes the first state. -/
theorem build_log : Computes (.prod .nat (.prod .nat recL.list)) stateL build BuildOk (fun y => y.1)
      (fun y => y.1 + y.2.2.length + y.2.2.length * (y.1 + 1)) ∧
    ∀ y, BuildOk y → build y = (y.1, y.2.1, numbered y.2.2 (List.range y.2.2.length)) := by
  let L : Layout (ℕ × ℕ × List Rec) := .prod .nat (.prod .nat recL.list)
  have hle : ∀ y : ℕ × ℕ × List Rec, y.1 ≤ y.1 + y.2.2.length := fun _ => Nat.le_add_right _ _
  have h := computes_fold (A := L) (S := stateL) (B := .nat) (dom := BuildOk) (size := fun y => y.1)
    (t := fun y => y.1 + y.2.2.length) (l := fun y => List.range y.2.2.length)
    (s₀ := fun y => (y.1, y.2.1, []))
    (f := fun z : (ℕ × ℕ × List Rec) × St × ℕ =>
      (z.2.1.1, z.2.1.2.1, keyedInsert z.2.1.2.2 z.2.2 (z.1.2.2.getD z.2.2 (0, 0, 0))))
    (dom' := fun z => BuildOk z.1 ∧ z.2.2 < z.1.2.2.length ∧
      z.2.1 = (z.1.1, z.1.2.1, numbered z.1.2.2 (List.range z.2.2)))
    (fun y d st => st = (y.1, y.2.1, numbered y.2.2 d)) ?_
    (toT (stEmpty (fst self) (fst (snd self))) fun y _ => hle y)
    (rangeT 1 (toT (lengthL (snd (snd self))) fun y _ => hle y) fun y _ => by omega)
    (fun y _ => rfl) ?_
  · exact ⟨h.1.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun y _ => by
      rw [List.length_range]; omega, h.2⟩
  · refine stNew (F := fun z : (ℕ × ℕ × List Rec) × St × ℕ => z.2.1) (fst (snd self)) (snd (snd self))
      (get (0, 0, 0) (snd (snd (fst self))) (snd (snd self)) fun z hz => hz.2.1)
      (fun z hz => by rw [hz.2.2]) (fun z hz => by rw [hz.2.2]; exact numbered_ok hz.1 hz.2.1.le)
      (fun z hz r hm => ?_) fun z hz => ?_
    · rw [hz.2.2] at hm
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hm
      have : i = z.2.2 := congrArg Prod.fst e
      exact absurd (List.mem_range.1 hi) (by omega)
    · have := (numbered_ok hz.1 (Nat.succ_le_of_lt hz.2.1)).recs (z.2.2, z.1.2.2.getD z.2.2 (0, 0, 0))
        (List.mem_map.2 ⟨z.2.2, List.mem_range.2 (Nat.lt_succ_self _), rfl⟩)
      rw [hz.2.2]
      exact this
  · intro y hy d i r st hl hst
    -- The entries that are done are `0, …, i - 1`.
    have hd : d = List.range i ∧ i < y.2.2.length := by
      have h1 : i = d.length := by
        have := congrArg (fun l => l[d.length]?) hl
        have hlt : d.length < y.2.2.length := by
          have := congrArg List.length hl
          simp at this; omega
        simp [hlt] at this
        exact this.symm
      have h2 : i < y.2.2.length := by
        have := congrArg List.length hl
        simp at this; omega
      refine ⟨?_, h2⟩
      have h3 := congrArg (List.take d.length) hl
      rw [List.take_left, List.take_range, ← h1, min_eq_left h2.le] at h3
      exact h3.symm
    obtain ⟨rfl, hi⟩ := hd
    refine ⟨⟨hy, hi, hst⟩, ?_⟩
    dsimp only
    rw [hst]
    dsimp only
    rw [insert_last (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact List.mem_range.1 hj)]
    simp [numbered]

theorem toL_numbered (l : List Rec) : toL (numbered l (List.range l.length)) =
    ((l.map toRec : List (FlowRecord ℕ)) : Multiset _) := by
  unfold toL numbered
  rw [Multiset.map_coe, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < l.length := by simpa using h2
  simp [this]

/-! ## The records that remain -/

/-- The state after the elimination. -/
noncomputable def finalSt (R : Raw) : St := elimAll (build (R.κ, R.n + R.n, recs₀ R))

theorem buildOk {R : Raw} (h : Good R) : BuildOk (R.κ, R.n + R.n, recs₀ R) := by
  have h1 := h.size_le
  refine ⟨by dsimp only; omega, (recs₀_length h).trans h1, fun r hr => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := recs₀_ok h r hr
  exact ⟨by dsimp only; omega, by dsimp only; omega, g3, g4, g5⟩

theorem allInv {R : Raw} (h : Good R) : AllInv (build (R.κ, R.n + R.n, recs₀ R)) := by
  rw [build_log.2 _ (buildOk h)]
  refine ⟨numbered_ok (buildOk h) le_rfl, fun x hx => ?_⟩
  dsimp only at hx ⊢
  rw [toL_numbered]
  exact h.net x (by omega)

/-- The records that remain go from terminals to terminals, and they arise by pairings. -/
theorem finalSt_spec {R : Raw} (h : Good R) :
    Ok (finalSt R) ∧ (finalSt R).1 = R.κ ∧
      Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B)
        (((recs₀ R).map toRec : List (FlowRecord ℕ)) : Multiset _) (toL (finalSt R).2.2) ∧
      (finalSt R).2.2.length ≤ R.edges.length + 3 * R.n ∧
      ∀ p ∈ (finalSt R).2.2, ∃ v < R.n, ∃ v' < R.n, p.2.1 = R.n + R.n + v ∧ p.2.2.1 = R.n + R.n + v' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := elimAll_spec (allInv h)
  have hok := (allInv h).1
  have hrec := hok.isRecords
  have e := build_log.2 _ (buildOk h)
  have e1 : (build (R.κ, R.n + R.n, recs₀ R)).1 = R.κ := by rw [e]
  have e2 : (build (R.κ, R.n + R.n, recs₀ R)).2.1 = R.n + R.n := by rw [e]
  have e3 : toL (build (R.κ, R.n + R.n, recs₀ R)).2.2 =
      ((recs₀ R).map toRec : List (FlowRecord ℕ)) := by rw [e]; exact toL_numbered _
  rw [e1] at h2
  rw [e2] at h5
  rw [e3] at h4 hrec
  refine ⟨h1, h2, h4, ?_, fun p hp => ?_⟩
  · have := steps_card h4
    rw [card_toL, Multiset.coe_card, List.length_map] at this
    exact this.trans (recs₀_length h)
  · have hm : toRec p.2 ∈ toL (finalSt R).2.2 := Multiset.mem_map.2 ⟨p, Multiset.mem_coe.2 hp, rfl⟩
    -- No end is a node, and no end is too large, since the first records have no such ends.
    have g1 : ∀ x < R.n + R.n, p.2.1 ≠ x ∧ p.2.2.1 ≠ x := fun x hx => by
      have h6 := h5 x hx
      rw [Ok.deg_eq h1, countAt_eq_zero] at h6
      exact h6 _ hm
    have g2 : ∀ x, 3 * R.n ≤ x → p.2.1 ≠ x ∧ p.2.2.1 ≠ x := fun x hx =>
      (steps_keep (fun _ _ h => h) (fun _ _ _ _ _ => trivial) hrec h4).2.2.2 x (fun r hr => by
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hr)
        obtain ⟨k1, k2, -⟩ := recs₀_ok h r' hr'
        change r'.1 ≠ x ∧ r'.2.1 ≠ x
        omega) _ hm
    have a1 : R.n + R.n ≤ p.2.1 := by by_contra hc; exact (g1 _ (not_le.1 hc)).1 rfl
    have a2 : R.n + R.n ≤ p.2.2.1 := by by_contra hc; exact (g1 _ (not_le.1 hc)).2 rfl
    have b1 : p.2.1 < 3 * R.n := by by_contra hc; exact (g2 _ (not_lt.1 hc)).1 rfl
    have b2 : p.2.2.1 < 3 * R.n := by by_contra hc; exact (g2 _ (not_lt.1 hc)).2 rfl
    exact ⟨p.2.1 - (R.n + R.n), by omega, p.2.2.1 - (R.n + R.n), by omega, by omega, by omega⟩

/-- The program up to the end of the elimination. -/
theorem finalSt_log : Computes rawL stateL finalSt Good Raw.κ Raw.time := by
  have ht := fun (R : Raw) (_ : Good R) => R.κ_time
  have h1 : Computes rawL (.prod .nat (.prod .nat recL.list)) (fun R => (R.κ, R.n + R.n, recs₀ R)) Good
      Raw.κ Raw.time :=
    pairT (toT (rκ self) ht) (pairT (toT (add 1 (rn self) (rn self) (fun R hR => small_nat le_rfl (by
      have := hR.size_le; have := Nat.two_pow_pos R.κ; rw [pow_succ]; omega)) fun R hR =>
        small_nat le_rfl (by have := hR.size_le; have := Nat.two_pow_pos R.κ; rw [pow_succ]; omega)) ht)
      recs₀_log)
  have hlen : ∀ R, Good R → (recs₀ R).length ≤ 3 * R.σ := fun R hR => by
    have := recs₀_length hR; unfold Raw.σ; omega
  have h2 := opT 8 build_log.1 h1 (fun R hR => buildOk hR) (fun R _ => by dsimp only; omega) fun R hR => by
    have g1 := R.time_of_le (hlen R hR)
    have g2 := R.time_of_le' (hlen R hR)
    have g3 := R.κ_time
    dsimp only
    omega
  refine opT 40 elimAll_log h2 (fun R hR => allInv hR) (fun R hR => ?_) fun R hR => ?_
  · rw [build_log.2 _ (buildOk hR)]; dsimp only; omega
  · -- There are at most `2 n` nodes, so the elimination takes `O(σ κ)` steps.
    rw [build_log.2 _ (buildOk hR)]
    dsimp only
    have e1 : (numbered (recs₀ R) (List.range (recs₀ R).length)).length = (recs₀ R).length := by
      simp [numbered]
    have e2 : (leftNodes (R.κ, R.n + R.n, numbered (recs₀ R) (List.range (recs₀ R).length))).card ≤
        R.n + R.n := (Finset.card_filter_le _ _).trans (by simp)
    rw [e1]
    have h3 := hR.size_le
    have h4 := Nat.two_pow_pos R.κ
    have h5 : (leftNodes (R.κ, R.n + R.n, numbered (recs₀ R) (List.range (recs₀ R).length))).card <
        2 ^ (R.κ + 1) := by rw [pow_succ]; omega
    have h6 := cost_le (M := (recs₀ R).length) h5
    have h7 := hlen R hR
    have h8 : (R.κ + 1) * (2 * (recs₀ R).length) ≤ 6 * (R.σ * (R.κ + 1)) := by
      calc (R.κ + 1) * (2 * (recs₀ R).length) ≤ (R.κ + 1) * (2 * (3 * R.σ)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h7)
        _ = 6 * (R.σ * (R.κ + 1)) := by ring
    have h9 : R.σ ≤ R.σ * (R.κ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h10 : cost (recs₀ R).length
        (leftNodes (R.κ, R.n + R.n, numbered (recs₀ R) (List.range (recs₀ R).length))).card ≤
          15 * (R.σ * (R.κ + 1)) := by
      have : R.σ = R.n + R.edges.length + 1 := rfl
      omega
    calc _ ≤ (R.κ + 1) * (15 * (R.σ * (R.κ + 1))) := Nat.mul_le_mul_left _ h10
      _ = 15 * R.time := by unfold Raw.time; ring
      _ ≤ 40 * (R.time + 1) := by omega

end PairProgram

end MinCostFlowRandomizedNearLinear
