module

public import MinCostFlowRandomizedNearLinear.Program.Arithmetic
public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Listing

/-!
# Balanced search trees and heaps

Section 3.3 of the paper: "For heaps and balanced search trees we use the standard bounds [CLRS 2022,
Chapters 6 and 13]: an operation on a structure with `q` keys takes `O(log q)` comparisons and pointer
changes."

A structure with keys that are words is described by the list of its keys and values, sorted by the keys.
`exists_searchTree` says that this list can be stored so that every operation is fast. A heap is a search
tree of which we use the least key. The operations return a new structure and leave the old one intact.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V : Type*}

/-- A list of keys with values, with increasing keys. -/
def IsKeyed (l : List (ℕ × V)) : Prop :=
  l.Pairwise fun a b => a.1 < b.1

/-- The value of the key `k`. -/
def keyedFind (l : List (ℕ × V)) (k : ℕ) : Option V :=
  (l.find? fun a => a.1 == k).map Prod.snd

/-- Give the key `k` the value `v`. -/
def keyedInsert (l : List (ℕ × V)) (k : ℕ) (v : V) : List (ℕ × V) :=
  l.filter (fun a => a.1 < k) ++ (k, v) :: l.filter fun a => k < a.1

/-- Remove the key `k`. -/
def keyedErase (l : List (ℕ × V)) (k : ℕ) : List (ℕ × V) :=
  l.filter fun a => a.1 ≠ k

/-- The logarithm of the number of keys. -/
def keyBits (l : List (ℕ × V)) : ℕ := Nat.size l.length

/-! ## The proof: AVL trees -/

section Proof

variable {X X' Y : Type*}

/-- A program that works on every stored form `x` of an input `x'` computes a function of `x'`. The relation
`R` says which `x` are stored forms of `x'`. -/
theorem Computes.of_repr {A : Layout X} {C : Layout Y} {G : X → Y} {dom : X → Prop} {size time : X → ℕ}
    (h : Computes A C G dom size time) {A' : Layout X'} (e : A'.words = A.words) (R : X → X' → Prop)
    (hA : ∀ x' v s, A'.Holds x' v s → ∃ x, R x x' ∧ A.Holds x (v ∘ Fin.cast e.symm) s) {F : X' → Y}
    {dom' : X' → Prop} {size' time' : X' → ℕ} (hR : ∀ x x', R x x' → dom' x' →
      dom x ∧ F x' = G x ∧ size x ≤ size' x' ∧ time x ≤ time' x') :
    Computes A' C F dom' size' time' := by
  obtain ⟨n', H', m'⟩ := A'
  change n' = A.words at e
  subst e
  obtain ⟨p, K, work, hp, hrun⟩ := h
  have hroom : ∀ a b a' b' w s, a ≤ a' → b ≤ b' → Room K a' b' w s → Room K a b w s :=
    fun a b a' b' w s ha hb hr =>
      ⟨(Nat.mul_le_mul_left K (Nat.succ_le_succ ha)).trans hr.1,
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left K (Nat.succ_le_succ hb)) _) hr.2⟩
  refine ⟨p, K, work, hp.consequence ?_ fun _ _ => le_rfl, ?_⟩
  · rintro w v s _ _ ⟨x', hx', hs, hr⟩
    obtain ⟨x, hx, hs'⟩ := hA x' v s hs
    obtain ⟨h1, -, h3, h4⟩ := hR x x' hx hx'
    exact ⟨x, h1, hs', hroom _ _ _ _ w s h3 h4 hr⟩
  · intro x' v s w hx' hs hr hv hw
    obtain ⟨x, hx, hs'⟩ := hA x' v s hs
    obtain ⟨h1, h2, h3, h4⟩ := hR x x' hx hx'
    obtain ⟨g1, g2, g3, g4, g5⟩ := hrun x v s w h1 hs' (hroom _ _ _ _ w s h3 h4 hr) hv hw
    have := Nat.mul_le_mul_left K (Nat.succ_le_succ h4)
    exact ⟨g1, h2 ▸ g2, g3, g4.trans (Nat.add_le_add_left this _), g5.trans this⟩

/-- A sorted list is stored as an AVL tree with these keys and values. -/
def Layout.keyed (B : Layout V) : Layout (List (ℕ × V)) where
  words := 2
  Holds l v s := ∃ t : AvlTree V, t.Avl ∧ t.toList = l ∧ B.avlTree.Holds t v s
  mono := fun ⟨t, h1, h2, h3⟩ hs => ⟨t, h1, h2, B.avlTree.mono h3 hs⟩

/-- A program that returns an AVL tree returns a sorted list. -/
theorem Computes.keyed {A : Layout X} {B : Layout V} {G : X → AvlTree V} {dom : X → Prop}
    {size time : X → ℕ} (h : Computes A B.avlTree G dom size time) (hG : ∀ x, dom x → (G x).Avl) :
    Computes A (Layout.keyed B) (fun x => (G x).toList) dom size time :=
  (Computes.comp (B := B.avlTree) (C := Layout.keyed B) (G := AvlTree.toList) (dom' := AvlTree.Avl)
    (size' := fun _ => 0) (Computes.rewire _ id fun t v s ht hs => ⟨t, ht, rfl, hs⟩) h hG
    fun _ _ => Nat.zero_le _).weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- The height of an AVL tree is at most twice the logarithm of the number of its keys. -/
theorem AvlTree.ht_le_keyBits {t : AvlTree V} {l : List (ℕ × V)} (ht : t.Avl) (hl : t.toList = l) :
    t.ht ≤ 2 * (keyBits l + 1) := by
  have := ht.ht_le
  rw [hl] at this
  unfold keyBits
  omega

/-- From AVL trees to sorted lists: an operation with one more input. -/
theorem Computes.of_tree₂ {B : Layout V} {E : Layout X} {C : Layout Y} {G : AvlTree V × X → Y}
    (h : TreeLog (B.avlTree.prod E) C G (fun x => x.1.Avl ∧ IsKeyed x.1.toList) fun x => x.1.ht)
    {F : List (ℕ × V) × X → Y}
    (hF : ∀ t e, t.Avl → IsKeyed t.toList → F (t.toList, e) = G (t, e)) :
    Computes ((Layout.keyed B).prod E) C F (fun x => IsKeyed x.1) (fun x => keyBits x.1)
      fun x => keyBits x.1 := by
  have h1 := h.of_repr (A' := (Layout.keyed B).prod E) (F := F) (dom' := fun x => IsKeyed x.1)
    (size' := fun x => 2 * (keyBits x.1 + 1)) (time' := fun x => 2 * (keyBits x.1 + 1)) rfl
    (fun x x' => x.1.Avl ∧ x.1.toList = x'.1 ∧ x.2 = x'.2)
    (fun x' v s hs => by
      obtain ⟨⟨t, h1, h2, h3⟩, h4⟩ := hs
      exact ⟨(t, x'.2), ⟨h1, h2, rfl⟩, h3, h4⟩) ?_
  · exact h1.weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_rfl) fun _ _ => le_rfl
  · rintro ⟨t, e⟩ ⟨l, e'⟩ ⟨h1, h2, h3⟩ hk
    dsimp only at h1 h2 h3 hk
    subst h2 h3
    exact ⟨⟨h1, hk⟩, hF t e h1 hk, AvlTree.ht_le_keyBits h1 rfl, AvlTree.ht_le_keyBits h1 rfl⟩

/-- From AVL trees to sorted lists. -/
theorem Computes.of_tree {B : Layout V} {C : Layout Y} {G : AvlTree V → Y} {time : AvlTree V → ℕ}
    (h : Computes B.avlTree C G AvlTree.Avl AvlTree.ht time) {F : List (ℕ × V) → Y}
    {time' : List (ℕ × V) → ℕ}
    (hF : ∀ t, t.Avl → F t.toList = G t ∧ time t ≤ 2 * (time' t.toList + 1)) :
    Computes (Layout.keyed B) C F IsKeyed keyBits time' := by
  have h1 := h.of_repr (A' := Layout.keyed B) (F := F) (dom' := IsKeyed)
    (size' := fun l => 2 * (keyBits l + 1)) (time' := fun l => 2 * (time' l + 1)) rfl
    (fun t l => t.Avl ∧ t.toList = l)
    (fun l v s hs => by
      obtain ⟨t, h1, h2, h3⟩ := hs
      exact ⟨t, ⟨h1, h2⟩, h3⟩) ?_
  · exact h1.weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_rfl) fun _ _ => le_rfl
  · rintro t l ⟨h1, h2⟩ -
    subst h2
    exact ⟨h1, (hF t h1).1, AvlTree.ht_le_keyBits h1 rfl, (hF t h1).2⟩

/-- An object that is not stored, because there is only one. -/
def Layout.nothing (Y : Type*) : Layout Y where
  words := 0
  Holds _ _ _ := True
  mono _ _ := trivial

/-- Nothing has to be computed for an object that is not stored. -/
theorem Computes.nothing {A : Layout X} (F : X → Y) (dom : X → Prop) (size time : X → ℕ) :
    Computes A (Layout.nothing Y) F dom size time :=
  (Computes.rewire (B := Layout.nothing Y) size Fin.elim0 fun _ _ _ _ _ => trivial).weaken 1
    (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => Nat.zero_le _

/-- If there are no values, then every list is empty, and nothing has to be stored. -/
theorem exists_searchTree_of_isEmpty [IsEmpty V] (B : Layout V) : ∃ D : Layout (List (ℕ × V)),
    Computes .unit D (fun _ => []) (fun _ => True) (fun _ => 0) (fun _ => 0) ∧
    Computes (D.prod .nat) B.option (fun x => keyedFind x.1 x.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) (fun x => keyBits x.1) ∧
    Computes (D.prod (.prod .nat B)) D (fun x => keyedInsert x.1 x.2.1 x.2.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) (fun x => keyBits x.1) ∧
    Computes (D.prod .nat) D (fun x => keyedErase x.1 x.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) (fun x => keyBits x.1) ∧
    Computes D (Layout.prod .nat B).option List.head? IsKeyed keyBits keyBits ∧
    Computes D (Layout.prod .nat B).list (fun l => l) IsKeyed keyBits List.length := by
  have hl : ∀ l : List (ℕ × V), l = [] := fun l => by
    cases l with
    | nil => rfl
    | cons a => exact isEmptyElim a.2
  refine ⟨Layout.nothing _, .nothing _ _ _ _, ?_, .nothing _ _ _ _, .nothing _ _ _ _, ?_, ?_⟩
  · exact (TreeFast.none (C := B) (size := fun x => keyBits x.1)).weaken 1 (fun _ h => h) (fun x _ => by
        rw [hl x.1]; rfl)
      (fun _ _ => by omega) fun _ _ => Nat.zero_le _
  · exact (TreeFast.none (C := Layout.prod .nat B) (size := keyBits)).weaken 1 (fun _ h => h) (fun x _ =>
        by rw [hl x]; rfl)
      (fun _ _ => by omega) fun _ _ => Nat.zero_le _
  · exact (Computes.const (B := (Layout.prod .nat B).list) [] (fun _ => 0)
      (fun s => ⟨rfl, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩) IsKeyed keyBits).weaken 1
      (fun _ h => h) (fun x _ => hl x) (fun _ _ => by omega) fun _ _ => Nat.zero_le _

end Proof

/-- **Balanced search trees and heaps.** For values stored as `B` says there is a way `D` to store sorted
lists of keys with values such that the empty structure, finding a key, inserting, removing, and finding
the least key take `O(log q)` word operations for `q` keys, and listing all keys takes `O(q)`. -/
theorem exists_searchTree (B : Layout V) : ∃ D : Layout (List (ℕ × V)),
    Computes .unit D (fun _ => []) (fun _ => True) (fun _ => 0) (fun _ => 0) ∧
    Computes (D.prod .nat) B.option (fun x => keyedFind x.1 x.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) (fun x => keyBits x.1) ∧
    Computes (D.prod (.prod .nat B)) D (fun x => keyedInsert x.1 x.2.1 x.2.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) (fun x => keyBits x.1) ∧
    Computes (D.prod .nat) D (fun x => keyedErase x.1 x.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) (fun x => keyBits x.1) ∧
    Computes D (Layout.prod .nat B).option List.head? IsKeyed keyBits keyBits ∧
    Computes D (Layout.prod .nat B).list (fun l => l) IsKeyed keyBits List.length := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact exists_searchTree_of_isEmpty B
  have : Inhabited V := ⟨v₀⟩
  refine ⟨Layout.keyed B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Computes.keyed (G := fun _ => AvlTree.nil) TreeFast.nil fun _ _ => trivial
  · exact Computes.of_tree₂ (TreeLog.find (TreeFast.id _ _ _).fst (TreeFast.id _ _ _).snd fun _ h =>
        ⟨h.1, le_rfl⟩)
      fun t k _ hk => AvlTree.find_spec k hk
  · exact Computes.of_tree₂ (Computes.keyed (TreeLog.insert (TreeFast.id _ _ _).fst (TreeFast.id _ _
        _).snd.fst
      (TreeFast.id _ _ _).snd.snd fun _ h => ⟨h.1, le_rfl⟩) fun x h => (AvlTree.insert_spec _ _ h.1 h.2).1)
      fun t e ht hk => (AvlTree.insert_spec e.1 e.2 ht hk).2.symm
  · exact Computes.of_tree₂ (Computes.keyed (TreeLog.erase (TreeFast.id _ _ _).fst (TreeFast.id _ _ _).snd
      fun _ h => ⟨h.1, le_rfl⟩) fun x h => (AvlTree.erase_spec _ h.1 h.2).1)
      fun t k ht hk => (AvlTree.erase_spec k ht hk).2.symm
  · exact Computes.of_tree (TreeLog.head (TreeFast.id _ _ _) fun _ h => ⟨h, le_rfl⟩)
      fun t ht => ⟨AvlTree.head_spec t, AvlTree.ht_le_keyBits ht rfl⟩
  · exact Computes.of_tree (AvlTree.computes_toList B) fun t _ => ⟨rfl, by omega⟩

end MinCostFlowRandomizedNearLinear
