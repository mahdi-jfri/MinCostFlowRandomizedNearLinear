module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Tools

/-!
# How the pairing stores its data

* `mapL` stores a function on the numbers below `2^s`, with a default value, in a search tree.
* `graphL` stores for every node the ids of its incoming and of its outgoing records, and a heap of the
  nodes below `N₀` that have records. The heap is sorted by the number of records.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

variable {X Y Z V : Type*}

/-! ## Search trees -/

/-- Sorted lists with keys, stored as search trees. -/
noncomputable def treeL (B : Layout V) : Layout (List (ℕ × V)) := (exists_searchTree B).choose

section Ops

variable {A : Layout X} {B : Layout V} {dom : X → Prop} {size : X → ℕ}

theorem unitL : TreeLog A .unit (fun _ => ()) dom size :=
  (Computes.rewire (B := .unit) size Fin.elim0 fun _ _ _ _ _ => trivial).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => Nat.zero_le _

theorem treeEmpty : TreeLog A (treeL B) (fun _ => []) dom size :=
  op 0 (exists_searchTree B).choose_spec.1 (unitL (A := A)) (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem treeFind (K : ℕ) {F : X → List (ℕ × V)} {k : X → ℕ} (hF : TreeLog A (treeL B) F dom size)
    (hk : TreeLog A .nat k dom size) (h : ∀ x, dom x → IsKeyed (F x))
    (hb : ∀ x, dom x → keyBits (F x) ≤ K * (size x + 1)) :
    TreeLog A B.option (fun x => keyedFind (F x) (k x)) dom size :=
  op K (exists_searchTree B).choose_spec.2.1 (pair hF hk) h hb hb

theorem treeInsert (K : ℕ) {F : X → List (ℕ × V)} {k : X → ℕ} {v : X → V}
    (hF : TreeLog A (treeL B) F dom size) (hk : TreeLog A .nat k dom size) (hv : TreeLog A B v dom size)
    (h : ∀ x, dom x → IsKeyed (F x)) (hb : ∀ x, dom x → keyBits (F x) ≤ K * (size x + 1)) :
    TreeLog A (treeL B) (fun x => keyedInsert (F x) (k x) (v x)) dom size :=
  op K (exists_searchTree B).choose_spec.2.2.1 (pair hF (pair hk hv)) h hb hb

theorem treeErase (K : ℕ) {F : X → List (ℕ × V)} {k : X → ℕ} (hF : TreeLog A (treeL B) F dom size)
    (hk : TreeLog A .nat k dom size) (h : ∀ x, dom x → IsKeyed (F x))
    (hb : ∀ x, dom x → keyBits (F x) ≤ K * (size x + 1)) :
    TreeLog A (treeL B) (fun x => keyedErase (F x) (k x)) dom size :=
  op K (exists_searchTree B).choose_spec.2.2.2.1 (pair hF hk) h hb hb

theorem treeHead (K : ℕ) {F : X → List (ℕ × V)} (hF : TreeLog A (treeL B) F dom size)
    (h : ∀ x, dom x → IsKeyed (F x)) (hb : ∀ x, dom x → keyBits (F x) ≤ K * (size x + 1)) :
    TreeLog A (Layout.prod .nat B).option (fun x => (F x).head?) dom size :=
  op K (exists_searchTree B).choose_spec.2.2.2.2.1 hF h hb hb

/-- All entries of a search tree. -/
theorem treeList (B : Layout V) :
    Computes (treeL B) (Layout.prod .nat B).list (fun l => l) IsKeyed keyBits List.length :=
  (exists_searchTree B).choose_spec.2.2.2.2.2

end Ops

/-! ## Functions with a default value -/

/-- The pair `(s, f)` stands for a function `f` that has the value `y₀` outside the numbers below `2^s`. It
is stored as a search tree. The number `s` is not stored. -/
noncomputable def mapL (B : Layout V) (y₀ : V) : Layout (ℕ × (ℕ → V)) where
  words := (treeL B).words
  Holds x v s := ∃ l, (IsKeyed l ∧ (∀ a ∈ l, a.1 < 2 ^ x.1) ∧ ∀ k, (keyedFind l k).getD y₀ = x.2 k) ∧
    (treeL B).Holds l v s
  mono := fun ⟨l, h, h'⟩ hs => ⟨l, h, (treeL B).mono h' hs⟩

section Maps

variable {A : Layout X} {B : Layout V} {y₀ : V} {dom : X → Prop} {size : X → ℕ}

theorem mapEmpty (s : X → ℕ) : TreeLog A (mapL B y₀) (fun x => (s x, fun _ => y₀)) dom size := by
  have h : ∀ (sz : X → ℕ), Computes (A.prod (treeL B)) (mapL B y₀) (fun x => (s x.1, fun _ => y₀))
      (fun x => x.2 = []) (fun x => sz x.1) fun _ => 0 := fun sz =>
    Computes.rewire _ (fun i => Fin.natAdd A.words i) (by
      rintro ⟨x, l⟩ v m hl ⟨-, h⟩
      change l = [] at hl
      subst hl
      exact ⟨[], ⟨List.Pairwise.nil, by simp, fun k => rfl⟩, h⟩)
  exact op 0 (h fun _ => 0) (pair self treeEmpty) (fun _ _ => rfl) (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

/-- The value at `k`. -/
theorem mapGet {F : X → ℕ × (ℕ → V)} {k : X → ℕ} (hF : TreeLog A (mapL B y₀) F dom size)
    (hk : TreeLog A .nat k dom size)
    (h0 : ∀ dom, TreeLog ((treeL B).prod .nat) B (fun _ => y₀) dom fun x => keyBits x.1)
    (hs : ∀ x, dom x → (F x).1 = size x) : TreeLog A B (fun x => (F x).2 (k x)) dom size := by
  have h1 : TreeLog ((treeL B).prod .nat) B (fun x => (keyedFind x.1 x.2).getD y₀)
      (fun x => IsKeyed x.1) (fun x => keyBits x.1) := by
    have hf : TreeLog ((treeL B).prod .nat) B.option (fun x => keyedFind x.1 x.2) (fun x => IsKeyed x.1)
        (fun x => keyBits x.1) := (exists_searchTree B).choose_spec.2.1
    refine (ite (isSome hf) (getD y₀ (TreeLog.mono hf (fun _ h => h.1) fun _ _ => rfl) fun _ h => h.2)
      (h0 _)).mono (fun _ h => h) fun x _ => ?_
    cases keyedFind x.1 x.2 <;> simp
  have h2 : Computes ((mapL B y₀).prod .nat) B (fun x => x.1.2 x.2) (fun _ => True)
      (fun x => x.1.1 + 1) fun x => x.1.1 + 1 := by
    refine h1.of_repr (A' := (mapL B y₀).prod .nat) rfl
      (fun x x' => IsKeyed x.1 ∧ (∀ a ∈ x.1, a.1 < 2 ^ x'.1.1) ∧
        (∀ k, (keyedFind x.1 k).getD y₀ = x'.1.2 k) ∧ x.2 = x'.2) ?_ ?_
    · rintro ⟨x', k⟩ v s ⟨⟨l, ⟨h1, h2, h3⟩, h4⟩, h5⟩
      exact ⟨(l, k), ⟨h1, h2, h3, rfl⟩, h4, h5⟩
    · rintro ⟨l, k⟩ ⟨x', k'⟩ ⟨h1, h2, h3, h4⟩ -
      change k = k' at h4
      subst h4
      exact ⟨h1, (h3 k).symm, keyed_keyBits_le h1 h2, keyed_keyBits_le h1 h2⟩
  exact op 1 h2 (pair hF hk) (fun _ _ => trivial) (fun x hx => by dsimp only; rw [hs x hx]; omega)
    fun x hx => by dsimp only; rw [hs x hx]; omega

/-- A new value at `k`. -/
theorem mapPut {F : X → ℕ × (ℕ → V)} {k : X → ℕ} {v : X → V} (hF : TreeLog A (mapL B y₀) F dom size)
    (hk : TreeLog A .nat k dom size) (hv : TreeLog A B v dom size)
    (hs : ∀ x, dom x → (F x).1 = size x) (hlt : ∀ x, dom x → k x < 2 ^ size x) :
    TreeLog A (mapL B y₀) (fun x => ((F x).1, Function.update (F x).2 (k x) (v x))) dom size := by
  -- The search tree together with the function that it stores.
  let T : Layout (List (ℕ × V) × ℕ) := (treeL B).prod .treeGhost
  have h1 : Computes ((treeL B).prod (.prod .nat B)) (treeL B)
      (fun x => keyedInsert x.1 x.2.1 x.2.2) (fun x => IsKeyed x.1) (fun x => keyBits x.1)
      (fun x => keyBits x.1) := (exists_searchTree B).choose_spec.2.2.1
  obtain ⟨p, C, work, hp, hrun⟩ := h1
  have h2 : Computes ((mapL B y₀).prod (.prod .nat B)) (mapL B y₀)
      (fun x => (x.1.1, Function.update x.1.2 x.2.1 x.2.2)) (fun x => x.2.1 < 2 ^ x.1.1)
      (fun x => x.1.1 + 1) fun x => x.1.1 + 1 := by
    have hroom : ∀ a b w s, a ≤ b → Room C b b w s → Room C a a w s := fun a b w s hab hr =>
      ⟨(Nat.mul_le_mul_left C (Nat.succ_le_succ hab)).trans hr.1,
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.succ_le_succ hab)) _) hr.2⟩
    refine ⟨p, C, work, hp.consequence ?_ fun _ _ => le_rfl, ?_⟩
    · rintro w u s _ _ ⟨⟨⟨s₀, f⟩, k, y⟩, hx, ⟨⟨l, ⟨h1, h2, h3⟩, h4⟩, h5⟩, hr⟩
      exact ⟨(l, k, y), h1, ⟨h4, h5⟩, hroom _ _ w s (keyed_keyBits_le h1 h2) hr⟩
    · rintro ⟨⟨s₀, f⟩, k, y⟩ u s w hx ⟨⟨l, ⟨h1, h2, h3⟩, h4⟩, h5⟩ hr hu hw
      have hb := keyed_keyBits_le h1 h2
      obtain ⟨g1, g2, g3, g4, g5⟩ := hrun (l, k, y) u s w h1 ⟨h4, h5⟩ (hroom _ _ w s hb hr) hu hw
      have hC := Nat.mul_le_mul_left C (Nat.succ_le_succ hb)
      refine ⟨g1, ⟨_, ⟨isKeyed_insert h1 k y, ?_, ?_⟩, g2⟩, g3, g4.trans (Nat.add_le_add_left hC _),
        g5.trans hC⟩
      · intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · exact hx
        · exact h2 a ha.1
      · intro k'
        rw [find_insert h1]
        by_cases hk : k' = k
        · subst hk; simp
        · simp only [hk, ite_false, h3 k', ne_eq, not_false_eq_true, Function.update_of_ne]
  exact op 1 h2 (pair hF (pair hk hv)) (fun x hx => by dsimp only; rw [hs x hx]; exact hlt x hx)
    (fun x hx => by dsimp only; rw [hs x hx]; omega) fun x hx => by dsimp only; rw [hs x hx]; omega

end Maps

/-! ## The records at the nodes, and the heap of the nodes -/

/-- A set of ids. -/
abbrev Ids := List (ℕ × Unit)

/-- The number of records at a node, from the ids of the incoming and of the outgoing records. -/
def deg (p : Ids × Ids) : ℕ := p.1.length + p.2.length

/-- A node stores the ids of its incoming and outgoing records, and their number. -/
noncomputable def nodeL : Layout (Ids × Ids) :=
  ((treeL .unit).prod ((treeL .unit).prod .nat)).comap fun p => (p.1, p.2, deg p)

/-- The number `s`, a number `N₀ ≤ 2^s`, and for every node its records. -/
abbrev Graph := ℕ × ℕ × (ℕ → Ids × Ids)

/-- The heap `h` has the nodes below `N₀` that have records. The key of `x` is `2^s` times its number of
records, plus `x`. -/
def IsHeap (G : Graph) (h : List (ℕ × ℕ)) : Prop :=
  IsKeyed h ∧ ∀ a, a ∈ h ↔ a.2 < G.2.1 ∧ 0 < deg (G.2.2 a.2) ∧ a.1 = deg (G.2.2 a.2) * 2 ^ G.1 + a.2

open scoped Classical in
/-- The heap of a graph. -/
noncomputable def heapOf (G : Graph) : List (ℕ × ℕ) := if h : ∃ l, IsHeap G l then h.choose else []

theorem heapOf_eq {G : Graph} {h : List (ℕ × ℕ)} (hh : IsHeap G h) : heapOf G = h := by
  have h' : ∃ l, IsHeap G l := ⟨h, hh⟩
  rw [heapOf, dite_eq_left h']
  exact keyed_ext h'.choose_spec.1 hh.1 fun a => (h'.choose_spec.2 a).trans (hh.2 a).symm

/-- The parts of a graph as they are stored. -/
abbrev GraphParts := ℕ × ℕ × (ℕ × (ℕ → Ids × Ids)) × List (ℕ × ℕ)

/-- The parts of a graph. -/
noncomputable def parts (G : Graph) : GraphParts := (G.1, G.2.1, (G.1, G.2.2), heapOf G)

/-- How the parts are stored. -/
noncomputable def partsL : Layout GraphParts :=
  .prod .nat (.prod .nat ((mapL nodeL ([], [])).prod (treeL .nat)))

/-- How a graph is stored. -/
noncomputable def graphL : Layout Graph where
  words := partsL.words
  Holds G v s := IsHeap G (heapOf G) ∧ partsL.Holds (parts G) v s
  mono h hs := ⟨h.1, partsL.mono h.2 hs⟩

/-- The bounds that hold for all graphs that occur. -/
def GraphOk (G : Graph) : Prop := G.2.1 ≤ 2 ^ G.1 ∧ ∀ x, deg (G.2.2 x) ≤ 2 ^ (G.1 + 1)

theorem key_inj {s d d' x x' : ℕ} (hx : x < 2 ^ s) (hx' : x' < 2 ^ s)
    (h : d * 2 ^ s + x = d' * 2 ^ s + x') : x = x' := by
  have := congrArg (· % 2 ^ s) h
  simpa [Nat.add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] using this

/-- The bound on the keys in the heap. -/
theorem heap_key_lt {G : Graph} (hG : GraphOk G) {h : List (ℕ × ℕ)} (hh : IsHeap G h) :
    ∀ a ∈ h, a.1 < 2 ^ (2 * G.1 + 2) := by
  intro a ha
  obtain ⟨h1, -, h3⟩ := (hh.2 a).1 ha
  have h4 := Nat.mul_le_mul_right (2 ^ G.1) (hG.2 a.2)
  have h5 := hG.1
  have e1 : 2 ^ (2 * G.1 + 2) = 4 * (2 ^ G.1 * 2 ^ G.1) := by ring
  have e2 : 2 ^ (G.1 + 1) * 2 ^ G.1 = 2 * (2 ^ G.1 * 2 ^ G.1) := by ring
  have h6 : 2 ^ G.1 ≤ 2 ^ G.1 * 2 ^ G.1 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

/-- Take the node `x` with `d` records out of the heap. -/
def heapOut (N₀ s x d : ℕ) (h : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if decide (x < N₀) && decide (0 < d) then keyedErase h (d * 2 ^ s + x) else h

/-- Put the node `x` with `d` records into the heap. -/
def heapIn (N₀ s x d : ℕ) (h : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if decide (x < N₀) && decide (0 < d) then keyedInsert h (d * 2 ^ s + x) x else h

theorem mem_heapOut {G : Graph} (hG : G.2.1 ≤ 2 ^ G.1) {h : List (ℕ × ℕ)} (hh : IsHeap G h) (x : ℕ)
    (a : ℕ × ℕ) : a ∈ heapOut G.2.1 G.1 x (deg (G.2.2 x)) h ↔ a ∈ h ∧ a.2 ≠ x := by
  unfold heapOut
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [mem_erase]
    refine and_congr_right fun ha => ?_
    obtain ⟨h1, -, h3⟩ := (hh.2 a).1 ha
    rw [not_iff_not, h3]
    constructor
    · exact key_inj (h1.trans_le hG) (hc.1.trans_le hG)
    · intro e; rw [e]
  · refine ⟨fun ha => ⟨ha, fun e => hc ?_⟩, And.left⟩
    obtain ⟨h1, h2, -⟩ := (hh.2 a).1 ha
    rw [e] at h1 h2
    simp [h1, h2]

/-- The heap after the records of `x` have changed. -/
theorem isHeap_update {G : Graph} (hG : G.2.1 ≤ 2 ^ G.1) {h : List (ℕ × ℕ)} (hh : IsHeap G h) (x : ℕ)
    (p : Ids × Ids) : IsHeap (G.1, G.2.1, Function.update G.2.2 x p)
      (heapIn G.2.1 G.1 x (deg p) (heapOut G.2.1 G.1 x (deg (G.2.2 x)) h)) := by
  have hk : IsKeyed (heapOut G.2.1 G.1 x (deg (G.2.2 x)) h) := by
    unfold heapOut; split_ifs
    · exact isKeyed_erase hh.1 _
    · exact hh.1
  refine ⟨?_, fun a => ?_⟩
  · unfold heapIn; split_ifs
    · exact isKeyed_insert hk _ _
    · exact hk
  have hold : a ∈ heapOut G.2.1 G.1 x (deg (G.2.2 x)) h ↔ a.2 ≠ x ∧ a.2 < G.2.1 ∧
      0 < deg (G.2.2 a.2) ∧ a.1 = deg (G.2.2 a.2) * 2 ^ G.1 + a.2 := by
    rw [mem_heapOut hG hh, hh.2, and_comm]
  dsimp only
  by_cases hax : a.2 = x
  · have hno : a ∉ heapOut G.2.1 G.1 x (deg (G.2.2 x)) h := fun h => (hold.1 h).1 hax
    rw [hax, Function.update_self]
    unfold heapIn
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [mem_insert]
      constructor
      · rintro (e | e)
        · exact ⟨hc.1, hc.2, congrArg Prod.fst e⟩
        · exact absurd e.1 hno
      · rintro ⟨-, -, e⟩
        exact .inl (Prod.ext e hax)
    · refine ⟨fun h => absurd h hno, fun h => absurd ?_ hc⟩
      simp [h.1, h.2.1]
  · rw [Function.update_of_ne hax]
    have : a ∈ heapIn G.2.1 G.1 x (deg p) (heapOut G.2.1 G.1 x (deg (G.2.2 x)) h) ↔
        a ∈ heapOut G.2.1 G.1 x (deg (G.2.2 x)) h := by
      unfold heapIn
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [mem_insert]
        constructor
        · rintro (e | e)
          · exact absurd (congrArg Prod.snd e) hax
          · exact e.1
        · intro e
          refine .inr ⟨e, fun ek => hax ?_⟩
          obtain ⟨-, h1, -, h3⟩ := hold.1 e
          exact key_inj (h1.trans_le hG) (hc.1.trans_le hG) (h3 ▸ ek)
      · rfl
    rw [this, hold]
    simp [hax]

/-- Change the records of one node. -/
noncomputable def Graph.put (G : Graph) (x : ℕ) (p : Ids × Ids) : Graph :=
  (G.1, G.2.1, Function.update G.2.2 x p)

theorem GraphOk.put {G : Graph} (hG : GraphOk G) (x : ℕ) {p : Ids × Ids} (hp : deg p ≤ 2 ^ (G.1 + 1)) :
    GraphOk (G.put x p) := by
  refine ⟨hG.1, fun y => ?_⟩
  change deg (Function.update G.2.2 x p y) ≤ _
  by_cases h : y = x
  · subst h; rw [Function.update_self]; exact hp
  · rw [Function.update_of_ne h]; exact hG.2 y

/-- A graph without records has an empty heap. -/
theorem isHeap_empty (s N₀ : ℕ) : IsHeap (s, N₀, fun _ => ([], [])) [] :=
  ⟨List.Pairwise.nil, fun a => by simp [deg]⟩

section GraphOps

variable {A : Layout X} {dom : X → Prop} {size : X → ℕ}

theorem unpack {F : X → Graph} (hF : TreeLog A graphL F dom size) :
    TreeLog A partsL (fun x => parts (F x)) dom size :=
  op 0 (Computes.rewire (A := graphL) (B := partsL) (F := parts) (dom := fun _ => True) (fun _ => 0)
    (fun i => i) fun _ _ _ _ h => h.2) hF (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

theorem partS {F : X → Graph} (hF : TreeLog A graphL F dom size) :
    TreeLog A .nat (fun x => (F x).1) dom size :=
  fst (F := fun x => parts (F x)) (unpack hF)

theorem partN {F : X → Graph} (hF : TreeLog A graphL F dom size) :
    TreeLog A .nat (fun x => (F x).2.1) dom size :=
  fst (F := fun x => (parts (F x)).2) (snd (F := fun x => parts (F x)) (unpack hF))

theorem partM {F : X → Graph} (hF : TreeLog A graphL F dom size) :
    TreeLog A (mapL nodeL ([], [])) (fun x => ((F x).1, (F x).2.2)) dom size :=
  fst (F := fun x => (parts (F x)).2.2) (snd (F := fun x => (parts (F x)).2)
    (snd (F := fun x => parts (F x)) (unpack hF)))

theorem partH {F : X → Graph} (hF : TreeLog A graphL F dom size) :
    TreeLog A (treeL .nat) (fun x => heapOf (F x)) dom size :=
  snd (F := fun x => (parts (F x)).2.2) (snd (F := fun x => (parts (F x)).2)
    (snd (F := fun x => parts (F x)) (unpack hF)))

/-- Only graphs with a heap are stored. So a program may use that the heap exists. -/
theorem of_heap {B : Layout Y} {F : Graph × X → Y} {dom : Graph × X → Prop} {size : Graph × X → ℕ}
    (h : TreeLog (graphL.prod A) B F (fun x => dom x ∧ IsHeap x.1 (heapOf x.1)) size) :
    TreeLog (graphL.prod A) B F dom size :=
  h.of_repr rfl (fun x x' => x = x' ∧ IsHeap x.1 (heapOf x.1)) (fun x _ _ h => ⟨x, ⟨rfl, h.1.1⟩, h⟩)
    fun x x' ⟨h1, h2⟩ h3 => by subst h1; exact ⟨⟨h3, h2⟩, rfl, le_rfl, le_rfl⟩

theorem pack {s N : X → ℕ} {g : X → ℕ → Ids × Ids} {h : X → List (ℕ × ℕ)}
    (hF : TreeLog A partsL (fun x => (s x, N x, (s x, g x), h x)) dom size)
    (hh : ∀ x, dom x → IsHeap (s x, N x, g x) (h x)) :
    TreeLog A graphL (fun x => (s x, N x, g x)) dom size :=
  op 0 (Computes.rewire (A := partsL) (B := graphL) (F := fun p => (p.1, p.2.1, p.2.2.1.2))
    (dom := fun p => p.2.2.1.1 = p.1 ∧ IsHeap (p.1, p.2.1, p.2.2.1.2) p.2.2.2) (fun _ => 0)
    (fun i => i) (by
      rintro ⟨s, N, ⟨s', g⟩, h⟩ v m ⟨h1, h2⟩ h3
      change s' = s at h1
      subst h1
      have e : heapOf (s', N, g) = h := heapOf_eq h2
      refine ⟨by rw [e]; exact h2, ?_⟩
      unfold parts
      rw [e]
      exact h3)) hF (fun x hx => ⟨rfl, hh x hx⟩) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem graphEmpty {s N : X → ℕ} (hs : TreeLog A .nat s dom size) (hN : TreeLog A .nat N dom size) :
    TreeLog A graphL (fun x => (s x, N x, fun _ => ([], []))) dom size :=
  pack (pair hs (pair hN (pair (mapEmpty s) treeEmpty))) fun x _ => isHeap_empty (s x) (N x)

theorem nodeIn {F : X → Ids × Ids} (hF : TreeLog A nodeL F dom size) :
    TreeLog A (treeL .unit) (fun x => (F x).1) dom size :=
  fst (B := treeL .unit) (C := (treeL .unit).prod .nat) (F := fun x => ((F x).1, (F x).2, deg (F x))) hF

theorem nodeOut {F : X → Ids × Ids} (hF : TreeLog A nodeL F dom size) :
    TreeLog A (treeL .unit) (fun x => (F x).2) dom size :=
  fst (B := treeL .unit) (C := .nat) (snd (B := treeL .unit) (C := (treeL .unit).prod .nat)
    (F := fun x => ((F x).1, (F x).2, deg (F x))) hF)

theorem nodeDeg {F : X → Ids × Ids} (hF : TreeLog A nodeL F dom size) :
    TreeLog A .nat (fun x => deg (F x)) dom size :=
  snd (B := treeL .unit) (C := .nat) (snd (B := treeL .unit) (C := (treeL .unit).prod .nat)
    (F := fun x => ((F x).1, (F x).2, deg (F x))) hF)

theorem nodeMk {I O : X → Ids} {d : X → ℕ} (hI : TreeLog A (treeL .unit) I dom size)
    (hO : TreeLog A (treeL .unit) O dom size) (hd : TreeLog A .nat d dom size)
    (h : ∀ x, dom x → d x = deg (I x, O x)) : TreeLog A nodeL (fun x => (I x, O x)) dom size :=
  (pair hI (pair hO hd)).mono (F' := fun x => (I x, O x, deg (I x, O x))) (fun _ h => h)
    fun x hx => by rw [h x hx]

/-- The records of a node. -/
theorem graphGet {F : X → Graph} {k : X → ℕ} (hF : TreeLog A graphL F dom size)
    (hk : TreeLog A .nat k dom size) (hs : ∀ x, dom x → (F x).1 = size x) :
    TreeLog A nodeL (fun x => (F x).2.2 (k x)) dom size :=
  mapGet (F := fun x => ((F x).1, (F x).2.2)) (partM hF) hk
    (fun _ => nodeMk treeEmpty treeEmpty (const 0) fun _ _ => rfl) hs

/-- Change the records of a node. -/
theorem graphPut {F : X → Graph} {k : X → ℕ} {p : X → Ids × Ids} (hF : TreeLog A graphL F dom size)
    (hk : TreeLog A .nat k dom size) (hp : TreeLog A nodeL p dom size)
    (hs : ∀ x, dom x → (F x).1 = size x) (hok : ∀ x, dom x → GraphOk (F x))
    (hlt : ∀ x, dom x → k x < 2 ^ size x) (hdeg : ∀ x, dom x → deg (p x) ≤ 2 ^ (size x + 1)) :
    TreeLog A graphL (fun x => (F x).put (k x) (p x)) dom size := by
  -- It is enough to do this for the three parts as inputs.
  suffices h : TreeLog (graphL.prod (.prod .nat nodeL)) graphL (fun x => x.1.put x.2.1 x.2.2)
      (fun x => GraphOk x.1 ∧ x.2.1 < 2 ^ x.1.1 ∧ deg x.2.2 ≤ 2 ^ (x.1.1 + 1)) (fun x => x.1.1) from
    op 1 h (pair hF (pair hk hp)) (fun x hx => ⟨hok x hx, by dsimp only; rw [hs x hx]; exact hlt x hx,
      by dsimp only; rw [hs x hx]; exact hdeg x hx⟩)
      (fun x hx => by dsimp only; rw [hs x hx]; omega) fun x hx => by dsimp only; rw [hs x hx]; omega
  refine of_heap ?_
  let D : Graph × ℕ × (Ids × Ids) → Prop := fun x =>
    (GraphOk x.1 ∧ x.2.1 < 2 ^ x.1.1 ∧ deg x.2.2 ≤ 2 ^ (x.1.1 + 1)) ∧ IsHeap x.1 (heapOf x.1)
  have hdegS : ∀ {d s : ℕ}, d ≤ 2 ^ (s + 1) → Small 2 s d := fun h => small_of_lt
    (h.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hkeyS : ∀ {d s : ℕ}, d ≤ 2 ^ (s + 1) → Small 3 s (d * 2 ^ s) := fun {d s} h => small_of_lt
    ((Nat.mul_le_mul_right _ h).trans_lt (by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)))
  -- The parts of the input, on any smaller set of inputs.
  have base : ∀ D' : Graph × ℕ × (Ids × Ids) → Prop, (∀ x, D' x → D x) →
      TreeLog (graphL.prod (.prod .nat nodeL)) graphL (fun x => x.1) D' (fun x => x.1.1) ∧
      TreeLog (graphL.prod (.prod .nat nodeL)) .nat (fun x => x.2.1) D' (fun x => x.1.1) ∧
      TreeLog (graphL.prod (.prod .nat nodeL)) nodeL (fun x => x.2.2) D' (fun x => x.1.1) ∧
      TreeLog (graphL.prod (.prod .nat nodeL)) nodeL (fun x => x.1.2.2 x.2.1) D' (fun x => x.1.1) ∧
      ∀ {d : Graph × ℕ × (Ids × Ids) → ℕ},
        TreeLog (graphL.prod (.prod .nat nodeL)) .nat d D' (fun x => x.1.1) →
        (∀ x, D' x → d x ≤ 2 ^ (x.1.1 + 1)) →
        TreeLog (graphL.prod (.prod .nat nodeL)) .nat (fun x => d x * 2 ^ x.1.1 + x.2.1) D'
          (fun x => x.1.1) := by
    intro D' hD'
    have b1 : TreeLog (graphL.prod (.prod .nat nodeL)) graphL (fun x => x.1) D' (fun x => x.1.1) :=
      fst self
    have b2 : TreeLog (graphL.prod (.prod .nat nodeL)) .nat (fun x => x.2.1) D' (fun x => x.1.1) :=
      fst (snd self)
    refine ⟨b1, b2, snd (snd self), graphGet b1 b2 fun _ _ => rfl, fun hd hb => ?_⟩
    exact add 3 (shift 2 hd (partS b1) (fun x hx => hdegS (hb x hx)) fun x _ => by omega) b2
      (fun x hx => hkeyS (hb x hx)) fun x hx =>
        small_of_lt ((hD' x hx).1.2.1.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  obtain ⟨b1, b2, b3, b4, -⟩ := base D fun _ h => h
  have bits : ∀ {G : Graph} {h : List (ℕ × ℕ)}, IsKeyed h → (∀ a ∈ h, a.1 < 2 ^ (2 * G.1 + 2)) →
      keyBits h ≤ 3 * (G.1 + 1) := fun h1 h2 => (keyed_keyBits_le h1 h2).trans (by omega)
  -- The heap without the node.
  have c1 : TreeLog (graphL.prod (.prod .nat nodeL)) (treeL .nat)
      (fun x => heapOut x.1.2.1 x.1.1 x.2.1 (deg (x.1.2.2 x.2.1)) (heapOf x.1)) D (fun x => x.1.1) := by
    refine ite (and (lt b2 (partN b1)) (lt (const 0) (nodeDeg b4))) ?_ ?_
    · obtain ⟨d1, d2, d3, d4, d5⟩ := base (fun x => D x ∧ (decide (x.2.1 < x.1.2.1) &&
        decide (0 < deg (x.1.2.2 x.2.1))) = true) fun _ h => h.1
      exact treeErase 3 (partH d1) (d5 (nodeDeg d4) fun x hx => hx.1.1.1.2 _)
        (fun x hx => hx.1.2.1) fun x hx => bits hx.1.2.1 (heap_key_lt hx.1.1.1 hx.1.2)
    · exact partH (fst self)
  have hout : ∀ x : Graph × ℕ × (Ids × Ids), D x →
      IsKeyed (heapOut x.1.2.1 x.1.1 x.2.1 (deg (x.1.2.2 x.2.1)) (heapOf x.1)) ∧
      ∀ a ∈ heapOut x.1.2.1 x.1.1 x.2.1 (deg (x.1.2.2 x.2.1)) (heapOf x.1),
        a.1 < 2 ^ (2 * x.1.1 + 2) := by
    intro x hx
    refine ⟨?_, fun a ha => heap_key_lt hx.1.1 hx.2 a ((mem_heapOut hx.1.1.1 hx.2 _ a).1 ha).1⟩
    unfold heapOut; split_ifs
    · exact isKeyed_erase hx.2.1 _
    · exact hx.2.1
  have c2 : TreeLog (graphL.prod (.prod .nat nodeL)) (treeL .nat)
      (fun x => heapIn x.1.2.1 x.1.1 x.2.1 (deg x.2.2)
        (heapOut x.1.2.1 x.1.1 x.2.1 (deg (x.1.2.2 x.2.1)) (heapOf x.1))) D (fun x => x.1.1) := by
    refine ite (and (lt b2 (partN b1)) (lt (const 0) (nodeDeg b3))) ?_ ?_
    · obtain ⟨d1, d2, d3, d4, d5⟩ := base (fun x => D x ∧ (decide (x.2.1 < x.1.2.1) &&
        decide (0 < deg x.2.2)) = true) fun _ h => h.1
      exact treeInsert 3 (c1.mono (fun _ h => h.1) fun _ _ => rfl) (d5 (nodeDeg d3) fun x hx => hx.1.1.2.2)
        d2 (fun x hx => (hout x hx.1).1) fun x hx => bits (hout x hx.1).1 (hout x hx.1).2
    · exact c1.mono (fun _ h => h.1) fun _ _ => rfl
  have c3 := mapPut (F := fun x : Graph × ℕ × (Ids × Ids) => (x.1.1, x.1.2.2)) (partM b1) b2 b3
    (fun _ _ => rfl) fun x hx => hx.1.2.1
  exact pack (g := fun x : Graph × ℕ × (Ids × Ids) => Function.update x.1.2.2 x.2.1 x.2.2)
    (pair (partS b1) (pair (partN b1) (pair c3 c2))) fun x hx => isHeap_update hx.1.1.1 hx.2 _ _

/-- The first entry of the heap. -/
theorem graphHead {F : X → Graph} (hF : TreeLog A graphL F dom size)
    (hs : ∀ x, dom x → (F x).1 = size x) (hok : ∀ x, dom x → GraphOk (F x)) :
    TreeLog A (Layout.prod .nat .nat).option (fun x => (heapOf (F x)).head?) dom size := by
  have h : TreeLog (graphL.prod .unit) (Layout.prod .nat .nat).option (fun x => (heapOf x.1).head?)
      (fun x => GraphOk x.1) (fun x => x.1.1) :=
    of_heap (treeHead 3 (partH (fst self)) (fun x hx => hx.2.1) fun x hx =>
      (keyed_keyBits_le hx.2.1 (heap_key_lt hx.1 hx.2)).trans (by omega))
  exact op 1 h (pair hF unitL) hok (fun x hx => by dsimp only; rw [hs x hx]; omega)
    fun x hx => by dsimp only; rw [hs x hx]; omega

end GraphOps

end PairProgram

end MinCostFlowRandomizedNearLinear
