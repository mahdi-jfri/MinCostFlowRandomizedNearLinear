module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_15.Elimination
public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Store

/-!
# The records of the pairing

A record `(x, x', α)` has a number, its id. The state of the elimination is the sorted list of the ids with
their records. It is stored together with the ids at every node and the heap of the nodes. This file has
the operations that remove, change and add one record.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

open FlowRecord

variable {X : Type*}

/-- A record: where the amount comes from, where it goes, and the amount. -/
abbrev Rec := ℕ × ℕ × ℕ

/-- How a record is stored. -/
def recL : Layout Rec := .prod .nat (.prod .nat .nat)

/-- The ids of the records that go to `x`. -/
def inIds (l : List (ℕ × Rec)) (x : ℕ) : Ids :=
  (l.filter fun p => p.2.2.1 = x).map fun p => (p.1, ())

/-- The ids of the records that come from `x`. -/
def outIds (l : List (ℕ × Rec)) (x : ℕ) : Ids :=
  (l.filter fun p => p.2.1 = x).map fun p => (p.1, ())

/-- The ids of the records at `x`. -/
def idsOf (l : List (ℕ × Rec)) (x : ℕ) : Ids × Ids := (inIds l x, outIds l x)

theorem mem_inIds {l : List (ℕ × Rec)} {x : ℕ} {a : ℕ × Unit} :
    a ∈ inIds l x ↔ ∃ r : Rec, (a.1, r) ∈ l ∧ r.2.1 = x := by
  simp only [inIds, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨p.2, h1, h2⟩
  · rintro ⟨r, h1, h2⟩; exact ⟨(a.1, r), ⟨h1, h2⟩, rfl⟩

theorem mem_outIds {l : List (ℕ × Rec)} {x : ℕ} {a : ℕ × Unit} :
    a ∈ outIds l x ↔ ∃ r : Rec, (a.1, r) ∈ l ∧ r.1 = x := by
  simp only [outIds, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨p.2, h1, h2⟩
  · rintro ⟨r, h1, h2⟩; exact ⟨(a.1, r), ⟨h1, h2⟩, rfl⟩

theorem keyed_inIds {l : List (ℕ × Rec)} (h : IsKeyed l) (x : ℕ) : IsKeyed (inIds l x) :=
  List.pairwise_map.2 (h.filter _)

theorem keyed_outIds {l : List (ℕ × Rec)} (h : IsKeyed l) (x : ℕ) : IsKeyed (outIds l x) :=
  List.pairwise_map.2 (h.filter _)

/-! ## Sorted lists up to their order -/

theorem perm_insert {V : Type*} {l : List (ℕ × V)} (h : IsKeyed l) (k : ℕ) (v : V) :
    (keyedInsert l k v).Perm ((k, v) :: keyedErase l k) := by
  rw [List.perm_ext_iff_of_nodup (keyed_nodup (isKeyed_insert h k v))
    (List.nodup_cons.2 ⟨fun hm => (mem_erase.1 hm).2 rfl, keyed_nodup (isKeyed_erase h k)⟩)]
  intro a
  rw [mem_insert, List.mem_cons, mem_erase]

theorem perm_erase {V : Type*} {l : List (ℕ × V)} (h : IsKeyed l) {k : ℕ} {v : V} (hm : (k, v) ∈ l) :
    l.Perm ((k, v) :: keyedErase l k) := by
  rw [List.perm_ext_iff_of_nodup (keyed_nodup h)
    (List.nodup_cons.2 ⟨fun hm => (mem_erase.1 hm).2 rfl, keyed_nodup (isKeyed_erase h k)⟩)]
  intro a
  rw [List.mem_cons, mem_erase]
  constructor
  · intro ha
    by_cases hk : a.1 = k
    · exact .inl (Prod.ext hk (keyed_eq_of_mem h (k := a.1) ha (hk ▸ hm)))
    · exact .inr ⟨ha, hk⟩
  · rintro (rfl | ha)
    · exact hm
    · exact ha.1

theorem erase_of_not_mem {V : Type*} {l : List (ℕ × V)} {k : ℕ} (h : ∀ v, (k, v) ∉ l) :
    keyedErase l k = l := by
  refine List.filter_eq_self.2 fun a ha => ?_
  have : a.1 ≠ k := fun e => h a.2 (e ▸ ha)
  simpa using this

theorem length_insert_new {V : Type*} {l : List (ℕ × V)} (h : IsKeyed l) {k : ℕ} (v : V)
    (hk : ∀ v, (k, v) ∉ l) : (keyedInsert l k v).length = l.length + 1 := by
  rw [(perm_insert h k v).length_eq, erase_of_not_mem hk, List.length_cons]

theorem length_erase_old {V : Type*} {l : List (ℕ × V)} (h : IsKeyed l) {k : ℕ} {v : V}
    (hk : (k, v) ∈ l) : (keyedErase l k).length + 1 = l.length := by
  rw [(perm_erase h hk).length_eq, List.length_cons]

/-! ## The ids at the nodes after one operation -/

/-- A new record is added at its two ends. -/
theorem idsOf_new {l : List (ℕ × Rec)} (h : IsKeyed l) {i : ℕ} (hi : ∀ r, (i, r) ∉ l) (r : Rec)
    (hr : r.1 ≠ r.2.1) : idsOf (keyedInsert l i r) =
      Function.update (Function.update (idsOf l) r.1
        ((idsOf l r.1).1, keyedInsert (idsOf l r.1).2 i ())) r.2.1
        (keyedInsert (idsOf l r.2.1).1 i (), (idsOf l r.2.1).2) := by
  have hk := isKeyed_insert h i r
  have hni : ∀ {j : ℕ} {r' : Rec}, (j, r') ∈ l → j ≠ i := fun hm e => hi _ (e ▸ hm)
  have e1 : ∀ y, inIds (keyedInsert l i r) y =
      if y = r.2.1 then keyedInsert (inIds l y) i () else inIds l y := by
    intro y
    split_ifs with hy
    · refine keyed_ext (keyed_inIds hk y) (isKeyed_insert (keyed_inIds h y) i ()) fun a => ?_
      rw [mem_inIds, mem_insert, mem_inIds]
      constructor
      · rintro ⟨r', hm, h2⟩
        rcases mem_insert.1 hm with e | ⟨hm, h3⟩
        · exact .inl (Prod.ext (show a.1 = i from congrArg (fun q : ℕ × Rec => q.1) e) rfl)
        · exact .inr ⟨⟨r', hm, h2⟩, h3⟩
      · rintro (rfl | ⟨⟨r', hm, h2⟩, h3⟩)
        · exact ⟨r, mem_insert.2 (.inl rfl), hy.symm⟩
        · exact ⟨r', mem_insert.2 (.inr ⟨hm, h3⟩), h2⟩
    · refine keyed_ext (keyed_inIds hk y) (keyed_inIds h y) fun a => ?_
      rw [mem_inIds, mem_inIds]
      constructor
      · rintro ⟨r', hm, h2⟩
        rcases mem_insert.1 hm with e | ⟨hm, h3⟩
        · have : r' = r := congrArg Prod.snd e
          exact absurd (this ▸ h2.symm) hy
        · exact ⟨r', hm, h2⟩
      · rintro ⟨r', hm, h2⟩
        exact ⟨r', mem_insert.2 (.inr ⟨hm, hni hm⟩), h2⟩
  have e2 : ∀ y, outIds (keyedInsert l i r) y =
      if y = r.1 then keyedInsert (outIds l y) i () else outIds l y := by
    intro y
    split_ifs with hy
    · refine keyed_ext (keyed_outIds hk y) (isKeyed_insert (keyed_outIds h y) i ()) fun a => ?_
      rw [mem_outIds, mem_insert, mem_outIds]
      constructor
      · rintro ⟨r', hm, h2⟩
        rcases mem_insert.1 hm with e | ⟨hm, h3⟩
        · exact .inl (Prod.ext (show a.1 = i from congrArg (fun q : ℕ × Rec => q.1) e) rfl)
        · exact .inr ⟨⟨r', hm, h2⟩, h3⟩
      · rintro (rfl | ⟨⟨r', hm, h2⟩, h3⟩)
        · exact ⟨r, mem_insert.2 (.inl rfl), hy.symm⟩
        · exact ⟨r', mem_insert.2 (.inr ⟨hm, h3⟩), h2⟩
    · refine keyed_ext (keyed_outIds hk y) (keyed_outIds h y) fun a => ?_
      rw [mem_outIds, mem_outIds]
      constructor
      · rintro ⟨r', hm, h2⟩
        rcases mem_insert.1 hm with e | ⟨hm, h3⟩
        · have : r' = r := congrArg Prod.snd e
          exact absurd (this ▸ h2.symm) hy
        · exact ⟨r', hm, h2⟩
      · rintro ⟨r', hm, h2⟩
        exact ⟨r', mem_insert.2 (.inr ⟨hm, hni hm⟩), h2⟩
  funext y
  change (inIds _ y, outIds _ y) = _
  rw [e1, e2]
  by_cases h1 : y = r.2.1
  · subst h1; simp [hr.symm, idsOf]
  · by_cases h2 : y = r.1
    · subst h2; simp [hr, idsOf]
    · simp [h1, h2, idsOf]

/-- A removed record is removed at its two ends. -/
theorem idsOf_erase {l : List (ℕ × Rec)} (h : IsKeyed l) {i : ℕ} {r : Rec} (hi : (i, r) ∈ l)
    (hr : r.1 ≠ r.2.1) : idsOf (keyedErase l i) =
      Function.update (Function.update (idsOf l) r.1
        ((idsOf l r.1).1, keyedErase (idsOf l r.1).2 i)) r.2.1
        (keyedErase (idsOf l r.2.1).1 i, (idsOf l r.2.1).2) := by
  have hk := isKeyed_erase h i
  have e1 : ∀ y, inIds (keyedErase l i) y =
      if y = r.2.1 then keyedErase (inIds l y) i else inIds l y := by
    intro y
    split_ifs with hy
    · refine keyed_ext (keyed_inIds hk y) (isKeyed_erase (keyed_inIds h y) i) fun a => ?_
      simp only [mem_inIds, mem_erase]
      exact ⟨fun ⟨r', hm, h2⟩ => ⟨⟨r', hm.1, h2⟩, hm.2⟩, fun ⟨⟨r', hm, h2⟩, h3⟩ => ⟨r', ⟨hm, h3⟩, h2⟩⟩
    · refine keyed_ext (keyed_inIds hk y) (keyed_inIds h y) fun a => ?_
      simp only [mem_inIds, mem_erase]
      refine ⟨fun ⟨r', hm, h2⟩ => ⟨r', hm.1, h2⟩, fun ⟨r', hm, h2⟩ => ⟨r', ⟨hm, fun e => hy ?_⟩, h2⟩⟩
      rw [← h2, keyed_eq_of_mem h (k := i) (v := r') (e ▸ hm) hi]
  have e2 : ∀ y, outIds (keyedErase l i) y =
      if y = r.1 then keyedErase (outIds l y) i else outIds l y := by
    intro y
    split_ifs with hy
    · refine keyed_ext (keyed_outIds hk y) (isKeyed_erase (keyed_outIds h y) i) fun a => ?_
      simp only [mem_outIds, mem_erase]
      exact ⟨fun ⟨r', hm, h2⟩ => ⟨⟨r', hm.1, h2⟩, hm.2⟩, fun ⟨⟨r', hm, h2⟩, h3⟩ => ⟨r', ⟨hm, h3⟩, h2⟩⟩
    · refine keyed_ext (keyed_outIds hk y) (keyed_outIds h y) fun a => ?_
      simp only [mem_outIds, mem_erase]
      refine ⟨fun ⟨r', hm, h2⟩ => ⟨r', hm.1, h2⟩, fun ⟨r', hm, h2⟩ => ⟨r', ⟨hm, fun e => hy ?_⟩, h2⟩⟩
      rw [← h2, keyed_eq_of_mem h (k := i) (v := r') (e ▸ hm) hi]
  funext y
  change (inIds _ y, outIds _ y) = _
  rw [e1, e2]
  by_cases h1 : y = r.2.1
  · subst h1; simp [hr.symm, idsOf]
  · by_cases h2 : y = r.1
    · subst h2; simp [hr, idsOf]
    · simp [h1, h2, idsOf]

/-- A change of the amount does not change the ids. -/
theorem idsOf_set {l : List (ℕ × Rec)} (h : IsKeyed l) {i : ℕ} {r : Rec} (hi : (i, r) ∈ l) (r' : Rec)
    (h1 : r'.1 = r.1) (h2 : r'.2.1 = r.2.1) : idsOf (keyedInsert l i r') = idsOf l := by
  have hk := isKeyed_insert h i r'
  funext y
  refine Prod.ext (keyed_ext (keyed_inIds hk y) (keyed_inIds h y) fun a => ?_)
    (keyed_ext (keyed_outIds hk y) (keyed_outIds h y) fun a => ?_)
  · change a ∈ inIds _ y ↔ a ∈ inIds _ y
    rw [mem_inIds, mem_inIds]
    constructor
    · rintro ⟨u, hm, hu⟩
      rcases mem_insert.1 hm with e | hm
      · have e1 : a.1 = i := congrArg Prod.fst e
        have e2 : u = r' := congrArg Prod.snd e
        exact ⟨r, e1 ▸ hi, by rw [← h2, ← e2, hu]⟩
      · exact ⟨u, hm.1, hu⟩
    · rintro ⟨u, hm, hu⟩
      by_cases e : a.1 = i
      · refine ⟨r', mem_insert.2 (.inl (Prod.ext e rfl)), ?_⟩
        rw [h2, ← keyed_eq_of_mem h (k := i) (v := u) (e ▸ hm) hi, hu]
      · exact ⟨u, mem_insert.2 (.inr ⟨hm, e⟩), hu⟩
  · change a ∈ outIds _ y ↔ a ∈ outIds _ y
    rw [mem_outIds, mem_outIds]
    constructor
    · rintro ⟨u, hm, hu⟩
      rcases mem_insert.1 hm with e | hm
      · have e1 : a.1 = i := congrArg Prod.fst e
        have e2 : u = r' := congrArg Prod.snd e
        exact ⟨r, e1 ▸ hi, by rw [← h1, ← e2, hu]⟩
      · exact ⟨u, hm.1, hu⟩
    · rintro ⟨u, hm, hu⟩
      by_cases e : a.1 = i
      · refine ⟨r', mem_insert.2 (.inl (Prod.ext e rfl)), ?_⟩
        rw [h1, ← keyed_eq_of_mem h (k := i) (v := u) (e ▸ hm) hi, hu]
      · exact ⟨u, mem_insert.2 (.inr ⟨hm, e⟩), hu⟩

/-! ## States -/

/-- A state of the elimination: the bound `s` on the number of bits, the number `N₀` of nodes that have to
be eliminated, and the records. The nodes are the numbers below `N₀`, and the terminals are larger. -/
abbrev St := ℕ × ℕ × List (ℕ × Rec)

/-- A state is stored as its records, together with the ids at every node and the heap. -/
noncomputable def stateL : Layout St :=
  ((treeL recL).prod graphL).comap fun st => (st.2.2, st.1, st.2.1, idsOf st.2.2)

/-- The bounds that hold for one record with its id. -/
structure RecOk (s : ℕ) (p : ℕ × Rec) : Prop where
  id_lt : p.1 < 2 ^ s
  tail_lt : p.2.1 < 2 ^ s
  head_lt : p.2.2.1 < 2 ^ s
  ne : p.2.1 ≠ p.2.2.1
  pos : 0 < p.2.2.2
  amount_lt : p.2.2.2 < 2 ^ (90 * (s + 1))

/-- What holds for all states that occur. -/
structure Ok (st : St) : Prop where
  keyed : IsKeyed st.2.2
  recs : ∀ p ∈ st.2.2, RecOk st.1 p
  le : st.2.1 ≤ 2 ^ st.1

theorem Ok.insert {st : St} (h : Ok st) {i : ℕ} {r : Rec} (hr : RecOk st.1 (i, r)) :
    Ok (st.1, st.2.1, keyedInsert st.2.2 i r) :=
  ⟨isKeyed_insert h.keyed i r, fun p hp => by
    rcases mem_insert.1 hp with rfl | hp
    · exact hr
    · exact h.recs p hp.1, h.le⟩

theorem Ok.erase {st : St} (h : Ok st) (i : ℕ) : Ok (st.1, st.2.1, keyedErase st.2.2 i) :=
  ⟨isKeyed_erase h.keyed i, fun p hp => h.recs p (mem_erase.1 hp).1, h.le⟩

theorem Ok.bits {st : St} (h : Ok st) : keyBits st.2.2 ≤ 1 * (st.1 + 1) := by
  rw [Nat.one_mul]
  exact keyed_keyBits_le h.keyed fun a ha => (h.recs a ha).id_lt

theorem Ok.in_lt {st : St} (h : Ok st) (x : ℕ) : ∀ a ∈ inIds st.2.2 x, a.1 < 2 ^ st.1 := fun a ha => by
  obtain ⟨r, hr, -⟩ := mem_inIds.1 ha
  exact (h.recs _ hr).id_lt

theorem Ok.out_lt {st : St} (h : Ok st) (x : ℕ) : ∀ a ∈ outIds st.2.2 x, a.1 < 2 ^ st.1 := fun a ha => by
  obtain ⟨r, hr, -⟩ := mem_outIds.1 ha
  exact (h.recs _ hr).id_lt

theorem Ok.deg_le {st : St} (h : Ok st) (x : ℕ) : deg (idsOf st.2.2 x) ≤ 2 ^ (st.1 + 1) := by
  have h1 := keyed_length_le (keyed_inIds h.keyed x) (h.in_lt x)
  have h2 := keyed_length_le (keyed_outIds h.keyed x) (h.out_lt x)
  unfold deg
  rw [pow_succ]
  change (inIds _ _).length + (outIds _ _).length ≤ _
  omega

theorem Ok.graph {st : St} (h : Ok st) : GraphOk (st.1, st.2.1, idsOf st.2.2) := ⟨h.le, h.deg_le⟩

section Programs

variable {A : Layout X} {dom : X → Prop} {size : X → ℕ} {F : X → St}

theorem stRecs (hF : TreeLog A stateL F dom size) :
    TreeLog A (treeL recL) (fun x => (F x).2.2) dom size :=
  fst (B := treeL recL) (C := graphL) (F := fun x => ((F x).2.2, (F x).1, (F x).2.1, idsOf (F x).2.2)) hF

theorem stGraph (hF : TreeLog A stateL F dom size) :
    TreeLog A graphL (fun x => ((F x).1, (F x).2.1, idsOf (F x).2.2)) dom size :=
  snd (B := treeL recL) (C := graphL) (F := fun x => ((F x).2.2, (F x).1, (F x).2.1, idsOf (F x).2.2)) hF

theorem stMk {s N : X → ℕ} {l : X → List (ℕ × Rec)} (h1 : TreeLog A (treeL recL) l dom size)
    (h2 : TreeLog A graphL (fun x => (s x, N x, idsOf (l x))) dom size) :
    TreeLog A stateL (fun x => (s x, N x, l x)) dom size :=
  pair h1 h2

/-- The records at a node. -/
theorem stNode {k : X → ℕ} (hF : TreeLog A stateL F dom size) (hk : TreeLog A .nat k dom size)
    (hs : ∀ x, dom x → (F x).1 = size x) : TreeLog A nodeL (fun x => idsOf (F x).2.2 (k x)) dom size :=
  graphGet (stGraph hF) hk hs

/-- The record with a given id. -/
theorem stFind {i : X → ℕ} (hF : TreeLog A stateL F dom size) (hi : TreeLog A .nat i dom size)
    (hs : ∀ x, dom x → (F x).1 = size x) (hok : ∀ x, dom x → Ok (F x))
    (h : ∀ x, dom x → ∃ r, (i x, r) ∈ (F x).2.2) :
    TreeLog A recL (fun x => (keyedFind (F x).2.2 (i x)).getD (0, 0, 0)) dom size :=
  getD _ (treeFind 1 (stRecs hF) hi (fun x hx => (hok x hx).keyed)
    fun x hx => hs x hx ▸ (hok x hx).bits) fun x hx => by
      obtain ⟨r, hr⟩ := h x hx
      rw [(find_eq_some (hok x hx).keyed).2 hr]; rfl

/-- Change the amount of a record. -/
theorem stSet {i : X → ℕ} {r : X → Rec} (hF : TreeLog A stateL F dom size)
    (hi : TreeLog A .nat i dom size) (hr : TreeLog A recL r dom size)
    (hs : ∀ x, dom x → (F x).1 = size x) (hok : ∀ x, dom x → Ok (F x))
    (h : ∀ x, dom x → ∃ r', (i x, r') ∈ (F x).2.2 ∧ (r x).1 = r'.1 ∧ (r x).2.1 = r'.2.1) :
    TreeLog A stateL (fun x => ((F x).1, (F x).2.1, keyedInsert (F x).2.2 (i x) (r x))) dom size :=
  stMk (treeInsert 1 (stRecs hF) hi hr (fun x hx => (hok x hx).keyed)
    fun x hx => hs x hx ▸ (hok x hx).bits) ((stGraph hF).mono (fun _ h => h) fun x hx => by
      obtain ⟨r', h1, h2, h3⟩ := h x hx
      rw [idsOf_set (hok x hx).keyed h1 _ h2 h3])

/-- Remove a record. -/
theorem stErase {i : X → ℕ} {r : X → Rec} (hF : TreeLog A stateL F dom size)
    (hi : TreeLog A .nat i dom size) (hr : TreeLog A recL r dom size)
    (hs : ∀ x, dom x → (F x).1 = size x) (hok : ∀ x, dom x → Ok (F x))
    (h : ∀ x, dom x → (i x, r x) ∈ (F x).2.2) :
    TreeLog A stateL (fun x => ((F x).1, (F x).2.1, keyedErase (F x).2.2 (i x))) dom size := by
  have hR := fun x hx => (hok x hx).recs _ (h x hx)
  have hkey : ∀ {l : Ids} {s : ℕ}, IsKeyed l → (∀ a ∈ l, a.1 < 2 ^ s) → keyBits l ≤ 1 * (s + 1) :=
    fun h1 h2 => by rw [Nat.one_mul]; exact keyed_keyBits_le h1 h2
  have ht : TreeLog A .nat (fun x => (r x).1) dom size := fst (B := .nat) (C := .prod .nat .nat) hr
  have hh : TreeLog A .nat (fun x => (r x).2.1) dom size :=
    fst (B := .nat) (C := .nat) (snd (B := .nat) (C := .prod .nat .nat) hr)
  have n1 := stNode hF ht hs
  have n2 := stNode hF hh hs
  have l1 : ∀ x, dom x → (keyedErase (outIds (F x).2.2 (r x).1) (i x)).length + 1 =
      (outIds (F x).2.2 (r x).1).length := fun x hx =>
    length_erase_old (v := ()) (keyed_outIds (hok x hx).keyed _) (mem_outIds.2 ⟨r x, h x hx, rfl⟩)
  have l2 : ∀ x, dom x → (keyedErase (inIds (F x).2.2 (r x).2.1) (i x)).length + 1 =
      (inIds (F x).2.2 (r x).2.1).length := fun x hx =>
    length_erase_old (v := ()) (keyed_inIds (hok x hx).keyed _) (mem_inIds.2 ⟨r x, h x hx, rfl⟩)
  have small : ∀ x, dom x → ∀ y, Small 2 (size x) (deg (idsOf (F x).2.2 y)) := fun x hx y =>
    small_of_lt (((hok x hx).deg_le y).trans_lt (by
      rw [hs x hx]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have one : ∀ s, Small 2 s 1 := fun s => small_of_lt (Nat.one_lt_two_pow (by omega))
  have m1 : TreeLog A nodeL (fun x => ((idsOf (F x).2.2 (r x).1).1,
      keyedErase (idsOf (F x).2.2 (r x).1).2 (i x))) dom size :=
    nodeMk (nodeIn n1) (treeErase 1 (nodeOut n1) hi (fun x hx => keyed_outIds (hok x hx).keyed _)
      fun x hx => hs x hx ▸ hkey (keyed_outIds (hok x hx).keyed _) ((hok x hx).out_lt _))
      (sub 2 (nodeDeg n1) (const 1) (fun x hx => small x hx _) fun x _ => one _) fun x hx => by
        have := l1 x hx
        change (inIds _ _).length + (outIds _ _).length - 1 =
          (inIds _ _).length + (keyedErase (outIds _ _) _).length
        omega
  have m2 : TreeLog A nodeL (fun x => (keyedErase (idsOf (F x).2.2 (r x).2.1).1 (i x),
      (idsOf (F x).2.2 (r x).2.1).2)) dom size :=
    nodeMk (treeErase 1 (nodeIn n2) hi (fun x hx => keyed_inIds (hok x hx).keyed _)
      fun x hx => hs x hx ▸ hkey (keyed_inIds (hok x hx).keyed _) ((hok x hx).in_lt _)) (nodeOut n2)
      (sub 2 (nodeDeg n2) (const 1) (fun x hx => small x hx _) fun x _ => one _) fun x hx => by
        have := l2 x hx
        change (inIds _ _).length + (outIds _ _).length - 1 =
          (keyedErase (inIds _ _) _).length + (outIds _ _).length
        omega
  have d1 : ∀ x, dom x → deg ((idsOf (F x).2.2 (r x).1).1, keyedErase (idsOf (F x).2.2 (r x).1).2 (i x)) ≤
      2 ^ (size x + 1) := fun x hx => by
    have g1 := l1 x hx
    have g2 := (hok x hx).deg_le (r x).1
    rw [hs x hx] at g2
    refine le_trans ?_ g2
    change (inIds _ _).length + _ ≤ (inIds _ _).length + (outIds _ _).length
    change _ + (keyedErase (outIds _ _) _).length ≤ _
    omega
  have d2 : ∀ x, dom x → deg (keyedErase (idsOf (F x).2.2 (r x).2.1).1 (i x),
      (idsOf (F x).2.2 (r x).2.1).2) ≤ 2 ^ (size x + 1) := fun x hx => by
    have g1 := l2 x hx
    have g2 := (hok x hx).deg_le (r x).2.1
    rw [hs x hx] at g2
    refine le_trans ?_ g2
    change (keyedErase (inIds _ _) _).length + (outIds _ _).length ≤
      (inIds _ _).length + (outIds _ _).length
    omega
  have p1 := graphPut (stGraph hF) ht m1 hs (fun x hx => (hok x hx).graph)
    (fun x hx => hs x hx ▸ (hR x hx).tail_lt) d1
  have p2 := graphPut p1 hh m2 hs (fun x hx => (hok x hx).graph.put _ (hs x hx ▸ d1 x hx))
    (fun x hx => hs x hx ▸ (hR x hx).head_lt) d2
  exact stMk (treeErase 1 (stRecs hF) hi (fun x hx => (hok x hx).keyed)
    fun x hx => hs x hx ▸ (hok x hx).bits) (p2.mono (fun _ h => h) fun x hx => by
      rw [idsOf_erase (hok x hx).keyed (h x hx) (hR x hx).ne]; rfl)

/-- Add a record with a new id. -/
theorem stNew {i : X → ℕ} {r : X → Rec} (hF : TreeLog A stateL F dom size)
    (hi : TreeLog A .nat i dom size) (hr : TreeLog A recL r dom size)
    (hs : ∀ x, dom x → (F x).1 = size x) (hok : ∀ x, dom x → Ok (F x))
    (h : ∀ x, dom x → ∀ r', (i x, r') ∉ (F x).2.2) (hR : ∀ x, dom x → RecOk (F x).1 (i x, r x)) :
    TreeLog A stateL (fun x => ((F x).1, (F x).2.1, keyedInsert (F x).2.2 (i x) (r x))) dom size := by
  have hkey : ∀ {l : Ids} {s : ℕ}, IsKeyed l → (∀ a ∈ l, a.1 < 2 ^ s) → keyBits l ≤ 1 * (s + 1) :=
    fun h1 h2 => by rw [Nat.one_mul]; exact keyed_keyBits_le h1 h2
  have ht : TreeLog A .nat (fun x => (r x).1) dom size := fst (B := .nat) (C := .prod .nat .nat) hr
  have hh : TreeLog A .nat (fun x => (r x).2.1) dom size :=
    fst (B := .nat) (C := .nat) (snd (B := .nat) (C := .prod .nat .nat) hr)
  have n1 := stNode hF ht hs
  have n2 := stNode hF hh hs
  have l1 : ∀ x, dom x → (keyedInsert (outIds (F x).2.2 (r x).1) (i x) ()).length =
      (outIds (F x).2.2 (r x).1).length + 1 := fun x hx =>
    length_insert_new (keyed_outIds (hok x hx).keyed _) () fun _ hm => by
      obtain ⟨r', h1, -⟩ := mem_outIds.1 hm; exact h x hx r' h1
  have l2 : ∀ x, dom x → (keyedInsert (inIds (F x).2.2 (r x).2.1) (i x) ()).length =
      (inIds (F x).2.2 (r x).2.1).length + 1 := fun x hx =>
    length_insert_new (keyed_inIds (hok x hx).keyed _) () fun _ hm => by
      obtain ⟨r', h1, -⟩ := mem_inIds.1 hm; exact h x hx r' h1
  have small : ∀ x, dom x → ∀ y, Small 2 (size x) (deg (idsOf (F x).2.2 y)) := fun x hx y =>
    small_of_lt (((hok x hx).deg_le y).trans_lt (by
      rw [hs x hx]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have one : ∀ s, Small 2 s 1 := fun s => small_of_lt (Nat.one_lt_two_pow (by omega))
  have m1 : TreeLog A nodeL (fun x => ((idsOf (F x).2.2 (r x).1).1,
      keyedInsert (idsOf (F x).2.2 (r x).1).2 (i x) ())) dom size :=
    nodeMk (nodeIn n1) (treeInsert 1 (nodeOut n1) hi unitL
      (fun x hx => keyed_outIds (hok x hx).keyed _)
      fun x hx => hs x hx ▸ hkey (keyed_outIds (hok x hx).keyed _) ((hok x hx).out_lt _))
      (add 2 (nodeDeg n1) (const 1) (fun x hx => small x hx _) fun x _ => one _) fun x hx => by
        have := l1 x hx
        change (inIds _ _).length + (outIds _ _).length + 1 = (inIds _ _).length + _
        change _ = _ + (keyedInsert (outIds _ _) _ _).length
        omega
  have m2 : TreeLog A nodeL (fun x => (keyedInsert (idsOf (F x).2.2 (r x).2.1).1 (i x) (),
      (idsOf (F x).2.2 (r x).2.1).2)) dom size :=
    nodeMk (treeInsert 1 (nodeIn n2) hi unitL (fun x hx => keyed_inIds (hok x hx).keyed _)
      fun x hx => hs x hx ▸ hkey (keyed_inIds (hok x hx).keyed _) ((hok x hx).in_lt _)) (nodeOut n2)
      (add 2 (nodeDeg n2) (const 1) (fun x hx => small x hx _) fun x _ => one _) fun x hx => by
        have := l2 x hx
        change (inIds _ _).length + (outIds _ _).length + 1 = _ + (outIds _ _).length
        change _ = (keyedInsert (inIds _ _) _ _).length + _
        omega
  -- The new state is a state with bounded ids. This bounds the number of records at the two ends.
  have hok' := fun x hx => (hok x hx).insert (hR x hx)
  have e1 : ∀ x, dom x → ((idsOf (F x).2.2 (r x).1).1, keyedInsert (idsOf (F x).2.2 (r x).1).2 (i x) ()) =
      idsOf (keyedInsert (F x).2.2 (i x) (r x)) (r x).1 := fun x hx => by
    rw [idsOf_new (hok x hx).keyed (h x hx) _ (hR x hx).ne, Function.update_of_ne (hR x hx).ne,
      Function.update_self]
  have e2 : ∀ x, dom x → (keyedInsert (idsOf (F x).2.2 (r x).2.1).1 (i x) (),
      (idsOf (F x).2.2 (r x).2.1).2) = idsOf (keyedInsert (F x).2.2 (i x) (r x)) (r x).2.1 :=
    fun x hx => by
      rw [idsOf_new (hok x hx).keyed (h x hx) _ (hR x hx).ne, Function.update_self]
  have d1 : ∀ x, dom x → deg ((idsOf (F x).2.2 (r x).1).1,
      keyedInsert (idsOf (F x).2.2 (r x).1).2 (i x) ()) ≤ 2 ^ (size x + 1) := fun x hx => by
    rw [e1 x hx, ← hs x hx]; exact (hok' x hx).deg_le _
  have d2 : ∀ x, dom x → deg (keyedInsert (idsOf (F x).2.2 (r x).2.1).1 (i x) (),
      (idsOf (F x).2.2 (r x).2.1).2) ≤ 2 ^ (size x + 1) := fun x hx => by
    rw [e2 x hx, ← hs x hx]; exact (hok' x hx).deg_le _
  have p1 := graphPut (stGraph hF) ht m1 hs (fun x hx => (hok x hx).graph)
    (fun x hx => hs x hx ▸ (hR x hx).tail_lt) d1
  have p2 := graphPut p1 hh m2 hs (fun x hx => (hok x hx).graph.put _ (hs x hx ▸ d1 x hx))
    (fun x hx => hs x hx ▸ (hR x hx).head_lt) d2
  exact stMk (treeInsert 1 (stRecs hF) hi hr (fun x hx => (hok x hx).keyed)
    fun x hx => hs x hx ▸ (hok x hx).bits) (p2.mono (fun _ h => h) fun x hx => by
      rw [idsOf_new (hok x hx).keyed (h x hx) _ (hR x hx).ne]; rfl)

/-- The state without records. -/
theorem stEmpty {s N : X → ℕ} (hs : TreeLog A .nat s dom size) (hN : TreeLog A .nat N dom size) :
    TreeLog A stateL (fun x => (s x, N x, [])) dom size :=
  stMk treeEmpty (graphEmpty hs hN)

end Programs

end PairProgram

end MinCostFlowRandomizedNearLinear
