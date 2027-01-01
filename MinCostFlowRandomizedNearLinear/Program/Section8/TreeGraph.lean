module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_17.Graph
public import MinCostFlowRandomizedNearLinear.Program.Data
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeLookup
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeSums

/-!
# Helpers for Lemma 8.29: the graph, partitions as lists, and the degrees

A partition is a list with the least vertex of the block of every vertex. The files `Program/Section8/` cannot
import `Program/Section8.lean`, so they use the tuple `Ctx` for the stored graph and `labels` for the list of a
partition. Both agree by definition with `CutInput` and `blockList`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## The graph -/

/-- The parameters `κ` and `m`, the graph `H`, and its weights. -/
abbrev Ctx : Type := ℕ × ℕ × NetGraph × List ℕ

namespace Ctx

/-- The parameter `κ`. -/
abbrev κ (c : Ctx) : ℕ := c.1
/-- The number of rounds. -/
abbrev rounds (c : Ctx) : ℕ := c.2.1
/-- The number of vertices. -/
abbrev n (c : Ctx) : ℕ := c.2.2.1.n
/-- The number of edges. -/
abbrev e (c : Ctx) : ℕ := c.2.2.1.m
/-- The weights. -/
abbrev w (c : Ctx) : List ℕ := c.2.2.2

/-- The graph with weights and parameters of Definition 8.1. -/
def graph (c : Ctx) : CutGraph (Fin c.n) (Fin c.e) where
  graph := c.2.2.1.graph
  w e := c.w.getD e 0
  κ := c.κ
  m := c.rounds

/-- The assumptions of Definition 8.1. -/
structure Ok (c : Ctx) : Prop where
  /-- What Definition 8.1 assumes. -/
  valid : c.graph.IsValid
  /-- One weight for each edge. -/
  length : c.w.length = c.e

/-- How the graph is stored. -/
def layout : Layout Ctx :=
  Layout.nat.prod (Layout.nat.prod (NetGraph.layout.prod Layout.nat.list))

/-- The edges as pairs of numbers. -/
def edges (c : Ctx) : List (ℕ × ℕ) := c.2.2.1.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))

/-- The time that we allow for all work of a round other than the split. -/
def base (c : Ctx) : ℕ := (c.n + c.e) * c.κ ^ 3

variable {c : Ctx} (h : c.Ok)

include h

theorem Ok.κ_ge : 32 ≤ c.κ := h.valid.κ_ge

theorem Ok.two_le : 2 ≤ c.n := by simpa using h.valid.two_le

theorem Ok.size_le : 2 ^ 16 * (c.n + c.e + c.graph.W) ≤ 2 ^ c.κ := by
  have h1 : 2 ^ 16 * (c.graph.size + c.graph.W) ≤ 2 ^ c.graph.κ₀ := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ c.graph.κ₀ ≤ 2 ^ c.κ := Nat.pow_le_pow_right (by norm_num) h.valid.κ₀_le
  have h3 : c.graph.size = c.n + c.e := by simp [CutGraph.size]
  rw [h3] at h1
  exact h1.trans h2

theorem Ok.lt_pow {a : ℕ} (ha : a ≤ 2 ^ 15 * (c.n + c.e + c.graph.W)) : a < 2 ^ c.κ := by
  have := h.size_le
  have := h.two_le
  omega

theorem Ok.size_bits {a : ℕ} (ha : a ≤ 2 ^ 15 * (c.n + c.e + c.graph.W)) : Nat.size a ≤ c.κ :=
  Nat.size_le.2 (h.lt_pow ha)

omit h in
/-- Work `b` for each of `a` objects. -/
theorem le_base (i j : ℕ) {a b : ℕ} (ha : a ≤ i * (c.n + c.e)) (hb : b ≤ j * c.κ ^ 3) :
    a * b ≤ i * j * (c.base + 1) := by
  refine (Nat.mul_le_mul ha hb).trans ?_
  rw [show i * (c.n + c.e) * (j * c.κ ^ 3) = i * j * c.base by unfold base; ring]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

omit h in
theorem κ_le_cube : c.κ ≤ c.κ ^ 3 := Nat.le_self_pow (by norm_num) _

theorem Ok.sq_le_cube : c.κ ^ 2 ≤ c.κ ^ 3 :=
  Nat.pow_le_pow_right (by have := h.κ_ge; omega) (by norm_num)

theorem Ok.cube_le_base : c.κ ^ 3 ≤ c.base := by
  have := h.two_le
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem Ok.n_le_base : c.n ≤ c.base := by
  have := h.κ_ge
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem Ok.e_le_base : c.e ≤ c.base := by
  have := h.κ_ge
  exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))

omit h in
theorem length_edges : c.edges.length = c.e := by simp [edges]

omit h in
theorem edges_getD (e : Fin c.e) : c.edges.getD e (0, 0) =
    (((c.graph.graph.src e : Fin c.n) : ℕ), ((c.graph.graph.tgt e : Fin c.n) : ℕ)) := by
  have he : (e : ℕ) < c.2.2.1.edges.length := e.2
  simp [edges, List.getD_eq_getElem?_getD, he, graph, NetGraph.graph]

end Ctx

section Parts

variable {X : Type*} {A : Layout X} {dom : X → Prop} {size T : X → ℕ} {c : X → Ctx}
  (h : Computes A Ctx.layout c dom size T)

include h

theorem ctx_κ : Computes A .nat (fun x => (c x).κ) dom size T := fst h

theorem ctx_rounds : Computes A .nat (fun x => (c x).rounds) dom size T := fst (snd h)

theorem ctx_graph : Computes A (Layout.nat.prod (Layout.nat.prod .nat).list)
    (fun x => ((c x).n, (c x).edges)) dom size T :=
  relabel (A' := Layout.nat.prod (Layout.nat.prod .nat).list) (B := NetGraph.layout)
    (fun G : NetGraph => (G.n, G.edges.map fun e : Fin G.n × Fin G.n => ((e.1 : ℕ), (e.2 : ℕ)))) rfl
    (fst (snd (snd h))) fun _ _ _ _ h => h

theorem ctx_n : Computes A .nat (fun x => (c x).n) dom size T := fst (ctx_graph h)

theorem ctx_edges : Computes A (Layout.nat.prod .nat).list (fun x => (c x).edges) dom size T :=
  snd (ctx_graph h)

theorem ctx_e : Computes A .nat (fun x => (c x).e) dom size T :=
  congr (length (ctx_edges h)) (fun _ h => h) fun _ _ => Ctx.length_edges.symm

theorem ctx_w : Computes A Layout.nat.list (fun x => (c x).w) dom size T := snd (snd (snd h))

end Parts

/-! ## Lists with one entry for each vertex -/

theorem getD_range_map {α : Type*} (f : ℕ → α) (d : α) {n v : ℕ} (h : v < n) :
    ((List.range n).map f).getD v d = f v := by
  simp [List.getD_eq_getElem?_getD, h]

theorem ofFn_eq_range_map {α : Type*} {n : ℕ} (f : Fin n → α) (g : ℕ → α) (h : ∀ v : Fin n, f v = g v) :
    List.ofFn f = (List.range n).map g := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simpa using h ⟨i, hi⟩

/-! ## Partitions as lists -/

open Classical in
/-- For every vertex the least vertex in its block. -/
noncomputable def labels {n : ℕ} (P : Setoid (Fin n)) : List ℕ :=
  List.ofFn fun v : Fin n => Nat.find (p := fun a => ∃ v' : Fin n, (v' : ℕ) = a ∧ P v v')
    ⟨v, v, rfl, P.refl v⟩

/-- Replace every key by the first place where it occurs. -/
def canon (l : List ℕ) : List ℕ := l.map fun k => l.idxOf k

section Labels

variable {n : ℕ} (P : Setoid (Fin n))

theorem length_labels : (labels P).length = n := by simp [labels]

theorem labels_spec (v : Fin n) : ∃ v' : Fin n, (labels P).getD v 0 = v' ∧ P v v' ∧
    ∀ u : Fin n, P v u → (v' : ℕ) ≤ u := by
  classical
  have h : ∃ a, ∃ v' : Fin n, (v' : ℕ) = a ∧ P v v' := ⟨v, v, rfl, P.refl v⟩
  have h1 : (labels P).getD v 0 = Nat.find h := by
    simp [labels, List.getD_eq_getElem?_getD]
  obtain ⟨v', h2, h3⟩ := Nat.find_spec h
  exact ⟨v', h1.trans h2.symm, h3, fun u hu => h2 ▸ Nat.find_min' h ⟨u, rfl, hu⟩⟩

theorem labels_lt (v : Fin n) : (labels P).getD v 0 < n := by
  obtain ⟨v', h, -⟩ := labels_spec P v
  rw [h]
  exact v'.2

theorem labels_eq_iff (v u : Fin n) : (labels P).getD v 0 = (labels P).getD u 0 ↔ P v u := by
  obtain ⟨v', h1, h2, h3⟩ := labels_spec P v
  obtain ⟨u', h4, h5, h6⟩ := labels_spec P u
  rw [h1, h4]
  constructor
  · intro h
    rw [Fin.ext h] at h2
    exact P.trans h2 (P.symm h5)
  · intro h
    exact le_antisymm (h3 _ (P.trans h h5)) (h6 _ (P.trans (P.symm h) h2))

theorem labels_injective : Function.Injective (labels (n := n)) := fun P Q h => by
  ext v u
  rw [← labels_eq_iff, ← labels_eq_iff, h]

/-- Any keys that separate exactly the blocks give the same list. -/
theorem canon_eq (key : ℕ → ℕ) (h : ∀ v u : Fin n, key v = key u ↔ P v u) :
    canon ((List.range n).map key) = labels P := by
  refine List.ext_getElem (by simp [canon, length_labels]) fun i h1 h2 => ?_
  have hi : i < n := by simpa [canon] using h1
  obtain ⟨v', h3, h4, h5⟩ := labels_spec P ⟨i, hi⟩
  have h6 : (labels P)[i] = v' := by
    rw [← h3]
    simp [List.getD_eq_getElem?_getD, h2]
  rw [h6]
  simp only [canon, List.getElem_map, List.getElem_range]
  have hkey : key v' = key i := ((h ⟨i, hi⟩ v').mpr h4).symm
  have hmem : key i ∈ (List.range n).map key := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hlt := List.idxOf_lt_length_iff.mpr hmem
  have hlt' : ((List.range n).map key).idxOf (key i) < n := by simpa using hlt
  have hget := List.getElem_idxOf hlt
  simp only [List.getElem_map, List.getElem_range] at hget
  refine le_antisymm ?_ (h5 ⟨_, hlt'⟩ ((h ⟨i, hi⟩ ⟨_, hlt'⟩).mp hget.symm))
  by_contra hn
  have := List.not_of_lt_findIdx (p := fun a => a == key i) (xs := (List.range n).map key) (i := v')
    (by simpa [List.idxOf] using hn)
  simp [hkey] at this

theorem labels_bot : labels (⊥ : Setoid (Fin n)) = List.range n := by
  refine List.ext_getElem (by simp [length_labels]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  obtain ⟨v', h3, h4, -⟩ := labels_spec (⊥ : Setoid (Fin n)) ⟨i, hi⟩
  have h5 : (⟨i, hi⟩ : Fin n) = v' := h4
  have h6 : (labels (⊥ : Setoid (Fin n)))[i] = v' := by
    rw [← h3]
    simp [List.getD_eq_getElem?_getD, h1]
  rw [h6, ← h5, List.getElem_range]

theorem labels_top : labels (⊤ : Setoid (Fin n)) = (List.range n).map fun _ => 0 := by
  refine List.ext_getElem (by simp [length_labels]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  obtain ⟨v', h3, -, h5⟩ := labels_spec (⊤ : Setoid (Fin n)) ⟨i, hi⟩
  have h6 : (labels (⊤ : Setoid (Fin n)))[i] = v' := by
    rw [← h3]
    simp [List.getD_eq_getElem?_getD, h1]
  rw [h6, List.getElem_map]
  exact Nat.le_zero.mp (h5 ⟨0, by omega⟩ trivial)

/-- The partition has one block exactly if all entries are zero. -/
theorem labels_all_zero : (labels P).all (fun a => decide (a = 0)) = true ↔ P = ⊤ := by
  constructor
  · intro h
    refine Setoid.eq_top_iff.mpr fun v u => ?_
    have h0 : ∀ v : Fin n, (labels P).getD v 0 = 0 := fun v => by
      have hv : (v : ℕ) < (labels P).length := by rw [length_labels]; exact v.2
      have := List.all_eq_true.mp h _ (List.getElem_mem hv)
      simpa [List.getD_eq_getElem?_getD, hv] using this
    exact (labels_eq_iff P v u).mp ((h0 v).trans (h0 u).symm)
  · rintro rfl
    rw [labels_top]
    simp

end Labels

theorem computes_canon {X : Type*} {A : Layout X} {dom : X → Prop} {size T : X → ℕ} {l : X → List ℕ}
    (K : ℕ) (hl : Computes A Layout.nat.list l dom size T)
    (hs : ∀ x, dom x → Nat.size (l x).length ≤ K * (size x + 1))
    (ht : ∀ x, dom x → (l x).length * (Nat.size (l x).length + 1) ≤ K * (T x + 1)) :
    Computes A Layout.nat.list (fun x => canon (l x)) dom size T :=
  app (F := fun x => (l x, l x)) (G := fun x : List ℕ × List ℕ => x.2.map fun k => x.1.idxOf k) (2 * K)
    computes_lookup (pair hl hl) (fun _ _ => trivial)
    (fun x hx => (hs x hx).trans (Nat.mul_le_mul_right _ (by omega))) fun x hx => by
      have := ht x hx
      dsimp only
      rw [Nat.add_mul, Nat.mul_assoc 2 K]
      omega

/-! ## Degrees -/

/-- The weight of edge `e` if its ends have different labels, and zero otherwise. -/
def crossWeight (c : Ctx) (lab : List ℕ) (e : ℕ) : ℕ :=
  if lab.getD (c.edges.getD e (0, 0)).1 0 = lab.getD (c.edges.getD e (0, 0)).2 0 then 0 else c.w.getD e 0

/-- Both ends of every edge with the weight of the edge. -/
def crossPairs (c : Ctx) (lab : List ℕ) : List (ℕ × ℕ) :=
  ((List.range c.e).map fun e => ((c.edges.getD e (0, 0)).1, crossWeight c lab e)) ++
    (List.range c.e).map fun e => ((c.edges.getD e (0, 0)).2, crossWeight c lab e)

/-- For every vertex the weight of its edges whose ends have different labels. -/
def degrees (c : Ctx) (lab : List ℕ) : List ℕ :=
  (List.range c.n).map fun v => weightAt (crossPairs c lab) v

theorem weightAt_map (m : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    weightAt ((List.range m).map fun e => (f e, g e)) k = ∑ e : Fin m, if f e = k then g e else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun e => if f e = k then g e else 0) m]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, weightAt_append, ih, Finset.sum_range_succ]
    by_cases h : f m = k <;> simp [weightAt, h]

theorem sum_snd_map (m : ℕ) (f g : ℕ → ℕ) :
    (((List.range m).map fun e => (f e, g e)).map Prod.snd).sum = ∑ e : Fin m, g e := by
  rw [Fin.sum_univ_eq_sum_range g m]
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem crossWeight_labels (c : Ctx) (P : Setoid (Fin c.n)) (e : Fin c.e) [Decidable (P (c.graph.graph.src e)
    (c.graph.graph.tgt e))] : crossWeight c (labels P) e =
      if P (c.graph.graph.src e) (c.graph.graph.tgt e) then 0 else c.graph.w e := by
  unfold crossWeight
  simp only [Ctx.edges_getD, labels_eq_iff]
  rfl

theorem weightAt_crossPairs (c : Ctx) (P : Setoid (Fin c.n)) (v : Fin c.n) :
    weightAt (crossPairs c (labels P)) v = c.graph.crossing P v := by
  classical
  rw [crossPairs, weightAt_append, weightAt_map, weightAt_map, ← Finset.sum_add_distrib,
    CutGraph.crossing, Lemma8_17.weightOf_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [crossWeight_labels, Ctx.edges_getD]
  simp only [CutGraph.IsEnd, Fin.val_inj]
  by_cases h : P (c.graph.graph.src e) (c.graph.graph.tgt e)
  · simp [h]
  · have hne : c.graph.graph.src e ≠ c.graph.graph.tgt e := fun h' => h (by rw [h'])
    by_cases h1 : c.graph.graph.src e = v
    · have h2 : c.graph.graph.tgt e ≠ v := fun h' => hne (h1.trans h'.symm)
      simp [h1, h2]
    · by_cases h2 : c.graph.graph.tgt e = v <;> simp [h1, h2]

theorem degrees_getD (c : Ctx) (P : Setoid (Fin c.n)) (v : Fin c.n) :
    (degrees c (labels P)).getD v 0 = c.graph.crossing P v := by
  rw [degrees, getD_range_map _ _ v.2, weightAt_crossPairs]

theorem length_degrees (c : Ctx) (lab : List ℕ) : (degrees c lab).length = c.n := by simp [degrees]

theorem sum_crossPairs_le (c : Ctx) (lab : List ℕ) :
    ((crossPairs c lab).map Prod.snd).sum ≤ 2 * c.graph.W := by
  have h : ∑ e : Fin c.e, crossWeight c lab e ≤ c.graph.W := Finset.sum_le_sum fun e _ => by
    unfold crossWeight
    split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
  rw [crossPairs, List.map_append, List.sum_append, sum_snd_map, sum_snd_map]
  omega

theorem computes_degrees : Computes (Ctx.layout.prod Layout.nat.list) Layout.nat.list
    (fun x : Ctx × List ℕ => degrees x.1 x.2) (fun x => x.1.Ok ∧ x.2.length = x.1.n)
    (fun x => x.1.κ) fun x => x.1.base := by
  have hw : Computes ((Ctx.layout.prod Layout.nat.list).prod .nat) .nat
      (fun p : (Ctx × List ℕ) × ℕ => crossWeight p.1.1 p.1.2 p.2)
      (fun p => (p.1.1.Ok ∧ p.1.2.length = p.1.1.n) ∧ p.2 ∈ List.range p.1.1.e)
      (fun p => p.1.1.κ) fun _ => 0 := by
    have hedge := get (0, 0) (ctx_edges (fst (fst self))) (snd self)
      (dom := fun p : (Ctx × List ℕ) × ℕ => (p.1.1.Ok ∧ p.1.2.length = p.1.1.n) ∧ p.2 ∈ List.range p.1.1.e)
      (size := fun p => p.1.1.κ) (T := fun _ => 0) (A := (Ctx.layout.prod Layout.nat.list).prod .nat)
      fun p hp => by rw [Ctx.length_edges]; exact List.mem_range.mp hp.2
    have hlt : ∀ p : (Ctx × List ℕ) × ℕ, (p.1.1.Ok ∧ p.1.2.length = p.1.1.n) ∧ p.2 ∈ List.range p.1.1.e →
        (p.1.1.edges.getD p.2 (0, 0)).1 < p.1.2.length ∧ (p.1.1.edges.getD p.2 (0, 0)).2 < p.1.2.length := by
      rintro p ⟨⟨-, h⟩, hp⟩
      rw [h, Ctx.edges_getD ⟨p.2, List.mem_range.mp hp⟩]
      exact ⟨Fin.is_lt _, Fin.is_lt _⟩
    refine congr (ite' (eq (get 0 (snd (fst self)) (fst hedge) fun p hp => (hlt p hp).1)
      (get 0 (snd (fst self)) (snd hedge) fun p hp => (hlt p hp).2)) (natConst 0)
      (get 0 (ctx_w (fst (fst self))) (snd self) fun p hp => by
        rw [hp.1.1.length]; exact List.mem_range.mp hp.2)) (fun _ h => h) fun p _ => ?_
    simp [crossWeight]
  have hrange : Computes (Ctx.layout.prod Layout.nat.list) Layout.nat.list
      (fun x : Ctx × List ℕ => List.range x.1.e) (fun x => x.1.Ok ∧ x.2.length = x.1.n)
      (fun x => x.1.κ) fun x => x.1.base :=
    range 1 (ctx_e (fst self)) fun x hx => by have := hx.1.e_le_base; omega
  have hedge := get (0, 0) (ctx_edges (fst (fst self))) (snd self)
    (dom := fun p : (Ctx × List ℕ) × ℕ => (p.1.1.Ok ∧ p.1.2.length = p.1.1.n) ∧ p.2 ∈ List.range p.1.1.e)
    (size := fun p => p.1.1.κ) (T := fun _ => 0) (A := (Ctx.layout.prod Layout.nat.list).prod .nat)
    fun p hp => by rw [Ctx.length_edges]; exact List.mem_range.mp hp.2
  have hlen : ∀ x : Ctx × List ℕ, x.1.Ok ∧ x.2.length = x.1.n →
      (List.range x.1.e).length * (0 + 1) ≤ 1 * (x.1.base + 1) := fun x hx => by
    have := hx.1.e_le_base
    simp only [List.length_range]
    omega
  have hpairs : Computes (Ctx.layout.prod Layout.nat.list) (Layout.nat.prod .nat).list
      (fun x : Ctx × List ℕ => crossPairs x.1 x.2) (fun x => x.1.Ok ∧ x.2.length = x.1.n)
      (fun x => x.1.κ) fun x => x.1.base :=
    append 2 (map' (f := fun p : (Ctx × List ℕ) × ℕ => ((p.1.1.edges.getD p.2 (0, 0)).1,
        crossWeight p.1.1 p.1.2 p.2)) (u := fun _ => 0) 1 hrange (pair (fst hedge) hw) hlen)
      (map' (f := fun p : (Ctx × List ℕ) × ℕ => ((p.1.1.edges.getD p.2 (0, 0)).2,
        crossWeight p.1.1 p.1.2 p.2)) (u := fun _ => 0) 1 hrange (pair (snd hedge) hw) hlen)
      fun x hx => by
        have := hx.1.e_le_base
        simp only [List.length_map, List.length_range]
        omega
  have hl : ∀ x : Ctx × List ℕ, (crossPairs x.1 x.2).length = 2 * x.1.e := fun x => by
    simp only [crossPairs, List.length_append, List.length_map, List.length_range]
    omega
  have hs1 : ∀ x : Ctx × List ℕ, x.1.Ok → Nat.size (crossPairs x.1 x.2).length ≤ x.1.κ := fun x hx =>
    hx.size_bits (by rw [hl]; omega)
  refine app (F := fun x : Ctx × List ℕ => (crossPairs x.1 x.2, x.1.n)) 4 computes_sums
    (pair hpairs (ctx_n (fst self))) (fun _ _ => trivial) (fun x hx => ?_) fun x hx => ?_
  · have h1 := hs1 x hx.1
    have h2 : Nat.size ((crossPairs x.1 x.2).map Prod.snd).sum ≤ x.1.κ :=
      hx.1.size_bits ((sum_crossPairs_le _ _).trans (by omega))
    dsimp only
    omega
  · refine Ctx.le_base (c := x.1) 2 2 (by rw [hl]; dsimp only; omega) ?_
    have := hs1 x hx.1
    have := Ctx.κ_le_cube (c := x.1)
    have := hx.1.κ_ge
    dsimp only
    omega

end TreeProgram

end MinCostFlowRandomizedNearLinear
