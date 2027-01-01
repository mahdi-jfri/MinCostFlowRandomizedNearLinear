module

public import Mathlib.Algebra.BigOperators.Fin
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7.Network
public import MinCostFlowRandomizedNearLinear.Program.Data
public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Matrix
public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Output

/-!
# From numbers to nodes

The program of Lemma 8.15 works with numbers of nodes and with amounts in units of `2^(-64 κ) / R`. This
file translates its records to the records of the proof of Lemma 8.15, and it shows that the input of the
program is as the program needs it (`Reads.good`).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

open FlowRecord

/-! ## Renaming the nodes -/

section Rename

variable {N N' : Type*}

/-- Rename the nodes by `φ`, and multiply the amounts by `u`. -/
def rename (φ : N → N') (u : ℝ) (r : FlowRecord N) : FlowRecord N' := ⟨φ r.tail, φ r.head, r.amount * u⟩

variable {φ : N → N'} {u : ℝ} {S : Set N} {L L' : Multiset (FlowRecord N)}

/-- All ends of records lie in `S`. -/
def EndsIn (S : Set N) (L : Multiset (FlowRecord N)) : Prop := ∀ r ∈ L, r.tail ∈ S ∧ r.head ∈ S

theorem rest_rename (hu : 0 < u) (r : FlowRecord N) (α : ℝ) :
    (rest r α).map (rename φ u) = rest (rename φ u r) (α * u) := by
  have e : (rename φ u r).amount = α * u ↔ r.amount = α := mul_left_inj' hu.ne'
  unfold rest
  by_cases h : r.amount = α
  · rw [ite_eq_left h, ite_eq_left (e.2 h)]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (e.1 h'), Multiset.map_singleton]
    unfold rename
    rw [sub_mul]

theorem shortcut_rename (hφ : Set.InjOn φ S) {a b : N} (ha : a ∈ S) (hb : b ∈ S) (α : ℝ) :
    (shortcut a b α).map (rename φ u) = shortcut (φ a) (φ b) (α * u) := by
  have e : φ a = φ b ↔ a = b := hφ.eq_iff ha hb
  unfold shortcut
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left (e.2 h)]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (e.1 h'), Multiset.map_singleton]
    rfl

/-- A pairing stays a pairing when the nodes get other names. -/
theorem pairStep_rename (hu : 0 < u) (hφ : Set.InjOn φ S) (hL : EndsIn S L) {x : N}
    (h : PairStep x L L') : PairStep (φ x) (L.map (rename φ u)) (L'.map (rename φ u)) := by
  obtain ⟨r₁, r₂, M, h1, h2, rfl, rfl⟩ := h
  have hmin : min (rename φ u r₁).amount (rename φ u r₂).amount = min r₁.amount r₂.amount * u :=
    (min_mul_of_nonneg _ _ hu.le).symm
  refine ⟨rename φ u r₁, rename φ u r₂, M.map (rename φ u), congrArg φ h1, congrArg φ h2, ?_, ?_⟩
  · rw [Multiset.map_cons, Multiset.map_cons]
  · rw [hmin, Multiset.map_add, Multiset.map_add, Multiset.map_add, rest_rename hu, rest_rename hu,
      shortcut_rename hφ (hL r₁ (by simp)).1 (hL r₂ (by simp)).2]
    rfl

theorem steps_rename (hu : 0 < u) (hφ : Set.InjOn φ S) (hL : EndsIn S L)
    (h : Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) L L') : EndsIn S L' ∧
      Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) (L.map (rename φ u))
        (L'.map (rename φ u)) := by
  induction h with
  | refl => exact ⟨hL, .refl⟩
  | tail _ h ih =>
    obtain ⟨x, h⟩ := h
    refine ⟨fun r hr => ?_, ih.2.tail ⟨φ x, pairStep_rename hu hφ ih.1 h⟩⟩
    obtain ⟨⟨r₁, m1, e1⟩, r₂, m2, e2⟩ := h.ends hr
    exact ⟨e1 ▸ (ih.1 r₁ m1).1, e2 ▸ (ih.1 r₂ m2).2⟩

theorem total_rename (w : N' → N' → ℝ) (L : Multiset (FlowRecord N)) :
    total w (L.map (rename φ u)) = total (fun a b => w (φ a) (φ b)) L * u := by
  rw [total_apply, total_apply, Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun r _ => ?_)
  simp only [Function.comp, rename]
  ring

/-- The net inflow of a node does not depend on its name. -/
theorem netInflow_rename (hu : 0 < u) (hφ : Set.InjOn φ S) (hL : EndsIn S L) {x : N} (hx : x ∈ S)
    (h : netInflow (φ x) (L.map (rename φ u)) = 0) : netInflow x L = 0 := by
  unfold netInflow at h ⊢
  rw [total_rename] at h
  refine Eq.trans (total_congr fun r hr => ?_) ((mul_eq_zero.1 h).resolve_right hu.ne')
  have e1 : φ r.tail = φ x ↔ r.tail = x := hφ.eq_iff (hL r hr).1 hx
  have e2 : φ r.head = φ x ↔ r.head = x := hφ.eq_iff (hL r hr).2 hx
  by_cases h1 : r.tail = x <;> by_cases h2 : r.head = x <;> simp [h1, h2, e1, e2]

theorem netInflow_not_mem (hL : EndsIn S L) {x : N} (hx : x ∉ S) : netInflow x L = 0 := by
  unfold netInflow
  rw [← total_zero_weight L]
  refine total_congr fun r hr => ?_
  have h1 : r.tail ≠ x := fun e => hx (e ▸ (hL r hr).1)
  have h2 : r.head ≠ x := fun e => hx (e ▸ (hL r hr).2)
  simp [h1, h2]

/-- The records that a list gives, as a sum. -/
theorem filterMap_sum {α : Type*} (l : List α) (g : α → Option Rec) (F : Rec → FlowRecord N') :
    (((l.filterMap g).map F : List (FlowRecord N')) : Multiset (FlowRecord N')) =
      (l.map fun a => (((g a).toList.map F : List (FlowRecord N')) : Multiset (FlowRecord N'))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.filterMap_cons]
    cases g a with
    | none => simp
    | some b =>
      rw [List.map_cons, Option.toList_some, List.map_singleton, ← Multiset.cons_coe,
        ← Multiset.singleton_add]
      rfl

/-- The record of an edge, with the names of the nodes. -/
theorem arc_rename (φ : ℕ → N') (hu : 0 < u) (a b : ℕ) (z : ℤ) :
    (((arc a b z).toList.map fun r => rename φ u (toRec r) : List (FlowRecord N')) : Multiset _) =
      ofArc (φ a) (φ b) (z * u) := by
  unfold arc ofArc
  by_cases h1 : z < 0
  · have h2 : (z : ℝ) * u < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast h1) hu
    have e : ((z.natAbs : ℕ) : ℝ) = -(z : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_neg h1]; push_cast; rfl
    rw [ite_eq_right (not_lt.2 h2.le), ite_eq_left h2]
    simp [h1, rename, toRec, e]
  · by_cases h2 : z = 0
    · subst h2; simp
    · have h3 : 0 < z := by omega
      have h4 : 0 < (z : ℝ) * u := mul_pos (by exact_mod_cast h3) hu
      have e : ((z.natAbs : ℕ) : ℝ) = (z : ℝ) := by
        rw [Nat.cast_natAbs, abs_of_pos h3]
      rw [ite_eq_left h4]
      simp [h1, h2, rename, toRec, e]

/-- A sum over the numbers below `n` as a sum over `Fin n`. -/
theorem range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

end Rename

/-! ## The input of the program and the objects of the paper -/

/-- The numbers in `R` describe the graph `H`, the partition `P i` and the flow `f` in the split network of a
round. `node x` is the leaf set of the node with the number `x`. -/
structure Reads (G : NetGraph) (H : CutGraph (Fin G.n) (Fin G.m)) (P : ℕ → Setoid (Fin G.n)) (i : ℕ)
    (S : SplitData (Fin G.n)) (f : SplitFlow (Fin G.n) (Fin G.m)) (node : ℕ → Finset (Fin G.n))
    (R : Raw) : Prop where
  graph : H.graph = G.graph
  κ : R.κ = H.κ
  rounds : R.rounds = H.m
  n : R.n = G.n
  edges : R.edges = G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))
  w_length : R.w.length = G.m
  w : ∀ e, H.w e = R.w.getD e 0
  parts_length : R.parts.length = i
  part_length : ∀ Q ∈ R.parts, Q.length = G.n
  blk : ∀ v v' : Fin G.n, R.blk v = R.blk v' ↔ P i v v'
  edge_length : R.edge.length = G.m
  edge : ∀ e, f.edge e = R.edge.getD e 0 * flowGrid H
  left_length : R.left.length = G.n
  left : ∀ v, f.left v = R.left.getD v 0 * flowGrid H
  right_length : R.right.length = G.n
  right : ∀ v, f.right v = R.right.getD v 0 * flowGrid H
  low_length : G.n ≤ R.low.length
  low : ∀ v, f.low {v} ↔ R.low.getD v false = true
  node_single : ∀ v : Fin G.n, node v = {v}
  node_inj : ∀ x < 2 * G.n, ∀ x' < 2 * G.n, node x = node x' → node x ∈ S.nodes → x = x'
  links_nodup : (R.links.map Prod.fst).Nodup
  links : ∀ a ∈ R.links, a.1 < 2 * G.n ∧ a.2.1 < 2 * G.n ∧ S.IsParent (node a.2.1) (node a.1) ∧
    f.link (node a.1) = a.2.2 * flowGrid H
  links_all : ∀ C C', S.IsParent C' C → ∃ a ∈ R.links, node a.1 = C

/-- The node or the terminal with the number `x`. -/
def name (n : ℕ) (node : ℕ → Finset (Fin n)) (x : ℕ) : Finset (Fin n) ⊕ Fin n :=
  if x < 2 * n then .inl (node x) else if h : x - (n + n) < n then .inr ⟨x - (n + n), h⟩ else .inl ∅

theorem name_node {n : ℕ} (node : ℕ → Finset (Fin n)) {x : ℕ} (h : x < 2 * n) :
    name n node x = .inl (node x) := ite_eq_left h

theorem name_terminal {n : ℕ} (node : ℕ → Finset (Fin n)) (v : Fin n) :
    name n node (n + n + v) = .inr v := by
  unfold name
  rw [ite_eq_right (by omega), dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by dsimp only; omega)

section Reading

variable {G : NetGraph} {H : CutGraph (Fin G.n) (Fin G.m)} {P : ℕ → Setoid (Fin G.n)} {i : ℕ}
  {cand : Setoid (Fin G.n)} {isLeft : Fin G.n → Bool} {f : SplitFlow (Fin G.n) (Fin G.m)}
  {node : ℕ → Finset (Fin G.n)} {R : Raw}

/-- The numbers of nodes and terminals. -/
def ends (S : SplitData (Fin G.n)) (node : ℕ → Finset (Fin G.n)) : Set ℕ :=
  {x | (x < 2 * G.n ∧ node x ∈ S.nodes) ∨ ∃ v : Fin G.n, x = G.n + G.n + v}

namespace Reads

variable {S : SplitData (Fin G.n)}

theorem name_injOn (h : Reads G H P i S f node R) : Set.InjOn (name G.n node) (ends S node) := by
  rintro x (⟨h1, h2⟩ | ⟨v, rfl⟩) y (⟨h3, h4⟩ | ⟨v', rfl⟩) e
  · rw [name_node node h1, name_node node h3] at e
    exact h.node_inj x h1 y h3 (Sum.inl.inj e) h2
  · rw [name_node node h1, name_terminal] at e; cases e
  · rw [name_node node h3, name_terminal] at e; cases e
  · rw [name_terminal, name_terminal] at e
    rw [Sum.inr.inj e]

theorem edges_length (h : Reads G H P i S f node R) : R.edges.length = G.m := by
  rw [h.edges, List.length_map]

theorem src_eq (h : Reads G H P i S f node R) (e : Fin G.m) :
    R.src e = H.graph.src e ∧ R.tgt e = H.graph.tgt e := by
  unfold Raw.src Raw.tgt
  rw [h.edges, h.graph]
  simp [NetGraph.graph, List.getD]

open scoped Classical in
/-- The first records of the program are the first records in the proof of Lemma 8.15. -/
theorem first_eq (h : Reads G H P i S f node R) (hu : 0 < flowGrid H) :
    (((recs₀ R).map toRec : List (FlowRecord ℕ)) : Multiset (FlowRecord ℕ)).map
      (rename (name G.n node) (flowGrid H)) = firstRecords H S f := by
  have hlt : ∀ v : Fin G.n, (v : ℕ) < 2 * G.n := fun v => by omega
  have hv : ∀ v : Fin G.n, name G.n node v = .inl {v} := fun v => by
    rw [name_node node (hlt v), h.node_single]
  rw [Multiset.map_coe, List.map_map]
  unfold recs₀ firstRecords
  rw [List.map_append, List.map_append, ← Multiset.coe_add, ← Multiset.coe_add, filterMap_sum,
    filterMap_sum, filterMap_sum, ← add_assoc]
  congr 1
  · congr 1
    · rw [range_sum, h.edges_length]
      refine Finset.sum_congr rfl fun e _ => ?_
      obtain ⟨h1, h2⟩ := h.src_eq e
      refine (arc_rename (name G.n node) hu _ _ _).trans ?_
      change ofArc (name G.n node (R.src e)) (name G.n node (R.tgt e)) _ = _
      rw [h1, h2, hv, hv, h.edge]
    · -- There is one link for every node with a parent.
      have hnd : R.links.Nodup := List.Nodup.of_map _ h.links_nodup
      rw [← List.sum_toFinset _ hnd, Finset.sum_sigma']
      refine Finset.sum_bij (fun a _ => ⟨node a.1, node a.2.1⟩) (fun a ha => ?_) (fun a ha b hb e => ?_)
        (fun q hq => ?_) fun a ha => ?_
      · obtain ⟨-, -, h3, -⟩ := h.links a (List.mem_toFinset.1 ha)
        exact Finset.mem_sigma.2 ⟨h3.1, Finset.mem_filter.2 ⟨h3.2.1, h3⟩⟩
      · have ha := List.mem_toFinset.1 ha
        have hb := List.mem_toFinset.1 hb
        obtain ⟨h1, -, h3, -⟩ := h.links a ha
        obtain ⟨g1, -, -, -⟩ := h.links b hb
        have e1 : node a.1 = node b.1 := congrArg Sigma.fst e
        exact List.inj_on_of_nodup_map h.links_nodup ha hb (h.node_inj _ h1 _ g1 e1 h3.1)
      · obtain ⟨C, C'⟩ := q
        have hp : S.IsParent C' C := (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).2
        obtain ⟨a, ha, rfl⟩ := h.links_all C C' hp
        refine ⟨a, List.mem_toFinset.2 ha, ?_⟩
        rw [SplitData.parent_unique (h.links a ha).2.2.1 hp]
      · obtain ⟨h1, h2, -, h4⟩ := h.links a (List.mem_toFinset.1 ha)
        refine (arc_rename (name G.n node) hu _ _ _).trans ?_
        rw [name_node node h1, name_node node h2, h4]
  · rw [range_sum, h.n]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine (arc_rename (name G.n node) hu _ _ _).trans ?_
    rw [name_terminal, hv, spoke, h.left, h.right, Raw.spoke]
    congr 1
    push_cast
    ring

/-- The ends of the first records are nodes and terminals. -/
theorem first_ends (h : Reads G H P i S f node R) (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i) :
    EndsIn (ends S node) (((recs₀ R).map toRec : List (FlowRecord ℕ)) : Multiset _) := by
  have hv : ∀ v : Fin G.n, (v : ℕ) ∈ ends S node := fun v => .inl ⟨by omega, by
    rw [h.node_single]; exact SplitData.singleton_mem_nodes h1 hi v⟩
  have harc : ∀ {a b : ℕ} {z : ℤ} {r : Rec}, arc a b z = some r → a ∈ ends S node → b ∈ ends S node →
      (toRec r).tail ∈ ends S node ∧ (toRec r).head ∈ ends S node := fun hr ha hb => by
    obtain ⟨-, -, h3 | h3⟩ := arc_some hr
    · exact ⟨by rw [← h3.1] at ha; exact ha, by rw [← h3.2] at hb; exact hb⟩
    · exact ⟨by rw [← h3.1] at hb; exact hb, by rw [← h3.2] at ha; exact ha⟩
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hr')
  clear hr'
  unfold recs₀ at hr
  simp only [List.mem_append, List.mem_filterMap, List.mem_range] at hr
  rcases hr with ⟨e, he, hr⟩ | ⟨a, ha, hr⟩ | ⟨v, hv', hr⟩
  · obtain ⟨g1, g2⟩ := h.src_eq ⟨e, h.edges_length ▸ he⟩
    refine harc hr ?_ ?_
    · change R.src e ∈ _; rw [g1]; exact hv _
    · change R.tgt e ∈ _; rw [g2]; exact hv _
  · obtain ⟨g1, g2, g3, -⟩ := h.links a ha
    exact harc hr (.inl ⟨g1, g3.1⟩) (.inl ⟨g2, g3.2.1⟩)
  · rw [h.n] at hv' hr
    exact harc hr (.inr ⟨⟨v, hv'⟩, rfl⟩) (hv ⟨v, hv'⟩)

end Reads

theorem flowGrid_pos (hH : H.IsValid) : 0 < flowGrid H := by
  have : (0 : ℝ) < H.R := by exact_mod_cast CutGraph.R_pos hH
  unfold flowGrid; positivity

/-- An amount that is bounded by a capacity is a number with `O(κ)` bits. -/
theorem amount_lt (hH : H.IsValid) {z : ℤ} {c : ℝ} {N : ℕ} (hN : N ≤ 2 ^ (10 * H.κ))
    (hc : (N : ℝ) = H.R * c) (hz : |(z : ℝ) * flowGrid H| ≤ 5 / 4 * c) :
    z.natAbs < 2 ^ (90 * H.κ) := by
  have hR : (0 : ℝ) < H.R := by exact_mod_cast CutGraph.R_pos hH
  have hκ := hH.κ_ge
  have h1 : |(z : ℝ)| ≤ 5 / 4 * N * 2 ^ (64 * H.κ) := by
    rw [abs_mul, abs_of_pos (flowGrid_pos hH), flowGrid, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hz
    rw [hc]
    calc _ ≤ _ := hz
      _ = _ := by ring
  have h2 : (z.natAbs : ℝ) ≤ ((2 * N * 2 ^ (64 * H.κ) : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine h1.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
  have h3 : z.natAbs ≤ 2 * N * 2 ^ (64 * H.κ) := by exact_mod_cast h2
  calc z.natAbs ≤ 2 * 2 ^ (10 * H.κ) * 2 ^ (64 * H.κ) :=
        h3.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN))
    _ = 2 ^ (1 + 10 * H.κ + 64 * H.κ) := by rw [pow_add, pow_add, pow_one]
    _ < 2 ^ (90 * H.κ) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The input of the program is as the program needs it. -/
theorem Reads.good (h : Reads G H P i (roundData H P i cand isLeft) f node R) (hH : H.IsValid)
    (hP : IsSequence H P i) (hf : (roundData H P i cand isLeft).IsSplit H f) : Good R := by
  have hS := roundData_isValid hH hP cand isLeft
  have hu := flowGrid_pos hH
  have hκ := hH.κ_ge
  have hsize : 2 ^ 16 * (G.n + G.m + H.W) ≤ 2 ^ H.κ := by
    have := CutGraph.size_add_W_le hH
    rwa [CutGraph.size, Fintype.card_fin, Fintype.card_fin] at this
  have hends := h.first_ends hP.bot hP.i_range.1
  have hedge : ∀ {l : List ℤ} {m : ℕ}, l.length = m → (∀ e : Fin m, (l.getD e 0).natAbs < 2 ^ (90 * H.κ)) →
      ∀ z ∈ l, z.natAbs < 2 ^ (90 * H.κ) := by
    intro l m hm hl z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have := hl ⟨j, hm ▸ hj⟩
    simpa [List.getD, hj] using this
  refine
    { size_le := ?_, links_le := ?_, rounds_le := ?_, edges_ok := ?_, links_ok := ?_, w_length := ?_,
      w_sum := ?_, parts_ne := ?_, parts_le := ?_, part_length := ?_, edge_length := ?_,
      left_length := ?_, right_length := ?_, low_length := ?_, edge_lt := ?_, link_lt := ?_,
      left_lt := ?_, right_lt := ?_, net := ?_ }
  · rw [h.edges_length, h.n, h.κ]; omega
  · -- Different links start at different nodes.
    have h1 := (List.subperm_of_subset h.links_nodup (l₂ := List.range (2 * G.n)) (by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
      exact List.mem_range.2 (h.links a ha).1)).length_le
    rw [h.n]; simpa using h1
  · rw [h.rounds, h.κ]
    refine le_trans ?_ (CutGraph.Λ_le hH)
    unfold CutGraph.Λ; omega
  · intro e he
    rw [h.edges] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
    have hne := hH.ne ⟨j, hj⟩
    rw [h.graph] at hne
    rw [h.n]
    exact ⟨Fin.isLt _, Fin.isLt _, fun e => hne (Fin.ext e)⟩
  · intro a ha
    obtain ⟨h1, h2, h3, -⟩ := h.links a ha
    rw [h.n]
    exact ⟨h1, h2, fun e => h3.2.2.1.ne (by rw [e])⟩
  · rw [h.w_length, h.edges_length]
  · rw [h.κ]
    have e : R.w.sum = H.W := by
      rw [← map_getD_range h.w_length, range_sum]
      exact Finset.sum_congr rfl fun e _ => (h.w e).symm
    rw [e]; omega
  · intro e
    have := h.parts_length
    rw [e] at this
    have := hP.i_range.1
    simp at *; omega
  · rw [h.parts_length, h.κ]
    exact hP.i_range.2.trans Nat.lt_two_pow_self.le
  · rw [h.n]; exact h.part_length
  · rw [h.edge_length, h.edges_length]
  · rw [h.left_length, h.n]
  · rw [h.right_length, h.n]
  · rw [h.n]; exact h.low_length
  · rw [h.κ]
    refine hedge h.edge_length fun e => ?_
    exact amount_lt hH (SplitData.capR_le hH hS (.inl e)) (SplitData.capR_edge e)
      (h.edge e ▸ hf.edge_le e)
  · intro a ha
    obtain ⟨-, -, h3, h4⟩ := h.links a ha
    rw [h.κ]
    exact amount_lt hH (SplitData.capR_le hH hS (.inr (.inl ⟨node a.1, h3.1⟩)))
      (SplitData.capR_link hH ⟨node a.1, h3.1⟩) (h4 ▸ hf.link_le (node a.1))
  · rw [h.κ]
    refine hedge h.left_length fun v => ?_
    exact amount_lt hH (SplitData.capR_le hH hS (.inr (.inr (.inl v)))) (Nat.cast_mul _ _)
      (h.left v ▸ (hf.spoke_le v).1)
  · rw [h.κ]
    refine hedge h.right_length fun v => ?_
    exact amount_lt hH (SplitData.capR_le hH hS (.inr (.inr (.inr v)))) (Nat.cast_mul _ _)
      (h.right v ▸ (hf.spoke_le v).2)
  · -- Inflow equals outflow at every node.
    intro x hx
    rw [h.n] at hx
    by_cases hm : x ∈ ends (roundData H P i cand isLeft) node
    · refine netInflow_rename hu h.name_injOn hends hm ?_
      rw [h.first_eq hu, name_node node hx]
      classical
      have h1 := firstRecords_net hP.bot hP.i_range.1 hf (fun D => if D = node x then 1 else 0) fun _ => 0
      simp only [mul_zero, Finset.sum_const_zero, neg_zero] at h1
      rw [← h1]
      refine total_congr fun r _ => ?_
      rcases r.tail with a | a <;> rcases r.head with b | b <;> simp
    · exact netInflow_not_mem hends hm

end Reading

end PairProgram

end MinCostFlowRandomizedNearLinear
