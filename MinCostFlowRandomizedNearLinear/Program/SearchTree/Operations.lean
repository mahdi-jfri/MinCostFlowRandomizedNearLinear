module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Avl

/-!
# Helpers for search trees: the operations on AVL trees

Insert, remove, find and list all keys, as functions on trees, with the proofs that they do the right thing
to the list of the keys.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear
namespace AvlTree

variable {V : Type*}

/-! ## The operations -/

/-- The value at the root, if there is a root. -/
def rootVal : AvlTree V → Option V
  | nil => none
  | node _ _ _ v _ => some v

/-- The key and the value at the root, if there is a root. -/
def rootPair : AvlTree V → Option (ℕ × V)
  | nil => none
  | node _ _ k v _ => some (k, v)

variable [Inhabited V]

/-- Put the key `k` with the value `v` at the root of the tree at which the walk down ended. -/
def setRoot (t : AvlTree V) (k : ℕ) (v : V) : AvlTree V :=
  if t.isNil then mk nil k v nil else node t.left t.ht k v t.right

/-- Insert a key. -/
def insert (t : AvlTree V) (k : ℕ) (v : V) : AvlTree V :=
  zip (descend k nil t).1 (setRoot (descend k nil t).2 k v)

/-- Remove the root. The least key on its right takes its place. -/
def eraseRoot (t : AvlTree V) : AvlTree V :=
  if t.right.isNil then t.left
  else balance t.left (descendMin nil t.right).2.key (descendMin nil t.right).2.val
    (zip (descendMin nil t.right).1 (descendMin nil t.right).2.right)

/-- Remove a key. -/
def erase (t : AvlTree V) (k : ℕ) : AvlTree V :=
  zip (descend k nil t).1 (eraseRoot (descend k nil t).2)

/-! ## The new trees are balanced -/

omit [Inhabited V] in
theorem Avl.left {t : AvlTree V} (ht : t.Avl) : t.left.Avl := by
  cases t with
  | nil => trivial
  | node => exact ht.1

omit [Inhabited V] in
theorem Avl.right {t : AvlTree V} (ht : t.Avl) : t.right.Avl := by
  cases t with
  | nil => trivial
  | node => exact ht.2.1

omit [Inhabited V] in
theorem setRoot_spec {t : AvlTree V} (k : ℕ) (v : V) (ht : t.Avl) : (setRoot t k v).Avl ∧
    (setRoot t k v).ht ≤ t.ht + 1 ∧ t.ht ≤ (setRoot t k v).ht + 1 ∧
    (setRoot t k v).toList = t.left.toList ++ (k, v) :: t.right.toList := by
  cases t with
  | nil => exact ⟨avl_mk trivial trivial (Nat.zero_le _) (Nat.zero_le _), le_rfl, Nat.zero_le _, rfl⟩
  | node l h k' v' r => exact ⟨ht, Nat.le_succ _, Nat.le_succ _, rfl⟩

/-- Remove the least key of a nonempty tree. -/
theorem zip_descendMin {r : AvlTree V} (hr : r.Avl) (h0 : r ≠ nil) :
    let p := descendMin nil r
    p.2 ≠ nil ∧ p.2.right.Avl ∧ p.1.Ctx p.2.ht ∧ p.1.top p.2.ht = r.ht ∧ p.2.ht = p.2.right.ht + 1 ∧
      r.toList = (p.2.key, p.2.val) :: (zip p.1 p.2.right).toList ∧ (zip p.1 p.2.right).Avl ∧
      (zip p.1 p.2.right).ht ≤ r.ht + 1 ∧ r.ht ≤ (zip p.1 p.2.right).ht + 1 := by
  intro p
  obtain ⟨hlo, h, k, v, r', hp⟩ := descendMin_place nil r h0
  have hw := descendMin_walk nil r
  obtain ⟨ha, hc⟩ := hw.avl hr trivial
  have htop := hw.top hr
  have hlist := hw.toList
  change p.1.lo = _ at hlo
  change p.2 = _ at hp
  change p.2.Avl at ha
  change p.1.Ctx p.2.ht at hc
  change p.1.top p.2.ht = _ at htop
  change p.1.lo ++ (p.2.toList ++ p.1.hi) = _ at hlist
  rw [hlo] at hlist
  rw [hp] at ha hc htop hlist ⊢
  obtain ⟨-, hr', hh, -, -⟩ := ha
  have hh' : h = r'.ht + 1 := by rw [hh, ht_nil, Nat.zero_max]
  obtain ⟨g1, g2, g3, g4⟩ := zip_spec p.1 hc hr' (by rw [ht_node]; omega) (by rw [ht_node]; omega)
  rw [htop] at g3 g4
  refine ⟨by simp, hr', hc, htop, hh', ?_, g2, g3, g4⟩
  change r.toList = (k, v) :: (zip p.1 r').toList
  rw [g1, hlo]
  simpa [lo, hi, toList] using hlist.symm

theorem eraseRoot_spec {t : AvlTree V} (ht : t.Avl) : (eraseRoot t).Avl ∧
    (eraseRoot t).ht ≤ t.ht + 1 ∧ t.ht ≤ (eraseRoot t).ht + 1 ∧
    (eraseRoot t).toList = t.left.toList ++ t.right.toList := by
  cases t with
  | nil => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | node l h k v r =>
    obtain ⟨hl, hr, hh, h1, h2⟩ := ht
    by_cases hn : r = nil
    · subst hn
      change l.Avl ∧ l.ht ≤ h + 1 ∧ h ≤ l.ht + 1 ∧ l.toList = l.toList ++ []
      rw [ht_nil] at *
      exact ⟨hl, by omega, by omega, (List.append_nil _).symm⟩
    · obtain ⟨-, -, -, -, -, g1, g2, g3, g4⟩ := zip_descendMin hr hn
      obtain ⟨e1, e2, e3, e4, e5⟩ := balance_spec (descendMin nil r).2.key (descendMin nil r).2.val hl g2
        (by omega) (by omega)
      have he : eraseRoot (node l h k v r) = balance l (descendMin nil r).2.key (descendMin nil r).2.val
          (zip (descendMin nil r).1 (descendMin nil r).2.right) := by
        cases r with
        | nil => exact absurd rfl hn
        | node => rfl
      rw [he, ht_node]
      exact ⟨e2, by omega, by omega, by rw [e1, ← g1]; rfl⟩

/-! ## Lists of keys with increasing keys -/

omit [Inhabited V] in
/-- The three functions of a list, at the place of the key `k`. The middle part `m` is empty or it has the
key `k` only. -/
theorem filter_place {a b m : List (ℕ × V)} {k : ℕ} (ha : ∀ x ∈ a, x.1 < k) (hb : ∀ x ∈ b, k < x.1)
    (hm : ∀ x ∈ m, x.1 = k) :
    (a ++ (m ++ b)).filter (fun x => x.1 < k) = a ∧ (a ++ (m ++ b)).filter (fun x => k < x.1) = b ∧
      (a ++ (m ++ b)).filter (fun x => x.1 ≠ k) = a ++ b ∧
      (a ++ (m ++ b)).find? (fun x => x.1 == k) = m.head? := by
  have e1 : a.filter (fun x => x.1 < k) = a := List.filter_eq_self.2 fun x hx => by simpa using ha x hx
  have e2 : m.filter (fun x => x.1 < k) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hm x hx]
  have e3 : b.filter (fun x => x.1 < k) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by have := hb x hx; simp; omega
  have f1 : a.filter (fun x => k < x.1) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by have := ha x hx; simp; omega
  have f2 : m.filter (fun x => k < x.1) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hm x hx]
  have f3 : b.filter (fun x => k < x.1) = b := List.filter_eq_self.2 fun x hx => by simpa using hb x hx
  have g1 : a.filter (fun x => x.1 ≠ k) = a :=
    List.filter_eq_self.2 fun x hx => by have := ha x hx; simp; omega
  have g2 : m.filter (fun x => x.1 ≠ k) = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [hm x hx]
  have g3 : b.filter (fun x => x.1 ≠ k) = b :=
    List.filter_eq_self.2 fun x hx => by have := hb x hx; simp; omega
  refine ⟨by simp only [List.filter_append, e1, e2, e3, List.append_nil],
    by simp only [List.filter_append, f1, f2, f3, List.nil_append],
    by simp only [List.filter_append, g1, g2, g3, List.nil_append], ?_⟩
  have h1 : a.find? (fun x => x.1 == k) = none :=
    List.find?_eq_none.2 fun x hx => by have := ha x hx; simp; omega
  have h2 : b.find? (fun x => x.1 == k) = none :=
    List.find?_eq_none.2 fun x hx => by have := hb x hx; simp; omega
  rw [List.find?_append, List.find?_append, h1, h2]
  cases m with
  | nil => rfl
  | cons x m => simp [hm x List.mem_cons_self]

omit [Inhabited V] in
/-- Where the walk down to the key `k` ends, and how the list of all keys splits there. -/
theorem descend_split {t : AvlTree V} (k : ℕ) (hk : t.toList.Pairwise fun a b => a.1 < b.1) :
    let p := descend k nil t
    ∃ m : List (ℕ × V), (∀ x ∈ m, x.1 = k) ∧ m.head?.map Prod.snd = p.2.rootVal ∧
      t.toList = (p.1.lo ++ p.2.left.toList) ++ (m ++ (p.2.right.toList ++ p.1.hi)) ∧
      (∀ x ∈ p.1.lo ++ p.2.left.toList, x.1 < k) ∧ ∀ x ∈ p.2.right.toList ++ p.1.hi, k < x.1 := by
  intro p
  have hw := (descend_walk k nil t).toList
  obtain ⟨h1, h2, h3⟩ := descend_place k nil t (by simpa [lo, hi] using hk) (by simp [lo]) (by simp [hi])
  change p.1.lo ++ (p.2.toList ++ p.1.hi) = _ at hw
  change ∀ a ∈ p.1.lo, _ at h1
  change ∀ a ∈ p.1.hi, _ at h2
  change p.2 = nil ∨ ∃ l h v r, p.2 = _ at h3
  have hw' : t.toList = p.1.lo ++ (p.2.toList ++ p.1.hi) := by simpa [lo, hi] using hw.symm
  rcases h3 with h3 | ⟨l, h, v, r, h3⟩
  · refine ⟨[], by simp, by rw [h3]; rfl, ?_, ?_, ?_⟩
    · rw [hw', h3]
      simp [toList, left, right]
    · simpa [h3, left, toList] using h1
    · simpa [h3, right, toList] using h2
  · rw [hw', h3] at hk
    have hk' := (List.pairwise_append.1 (List.pairwise_append.1 hk).2.1).1
    obtain ⟨-, k2, k3⟩ := List.pairwise_append.1 hk'
    have k4 := (List.pairwise_cons.1 k2).1
    refine ⟨[(k, v)], by simp, by rw [h3]; rfl, ?_, ?_, ?_⟩
    · rw [hw', h3]
      simp [toList, left, right]
    · intro x hx
      rw [h3] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h1 x hx
      · exact k3 x hx (k, v) List.mem_cons_self
    · intro x hx
      rw [h3] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact k4 x hx
      · exact h2 x hx

omit [Inhabited V] in
theorem descend_ctx {t : AvlTree V} (k : ℕ) (ht : t.Avl) : (descend k nil t).2.Avl ∧
    (descend k nil t).1.Ctx (descend k nil t).2.ht ∧
    (descend k nil t).1.top (descend k nil t).2.ht = t.ht := by
  have hw := descend_walk k nil t
  exact ⟨(hw.avl ht trivial).1, (hw.avl ht trivial).2, hw.top ht⟩

theorem insert_spec {t : AvlTree V} (k : ℕ) (v : V) (ht : t.Avl)
    (hk : t.toList.Pairwise fun a b => a.1 < b.1) : (insert t k v).Avl ∧ (insert t k v).toList =
      t.toList.filter (fun a => a.1 < k) ++ (k, v) :: t.toList.filter fun a => k < a.1 := by
  obtain ⟨h1, h2, -⟩ := descend_ctx k ht
  obtain ⟨g1, g2, g3, g4⟩ := setRoot_spec k v h1
  obtain ⟨e1, e2, -, -⟩ := zip_spec _ h2 g1 g2 g3
  obtain ⟨m, hm, -, hl, ha, hb⟩ := descend_split k hk
  obtain ⟨f1, f2, -, -⟩ := filter_place ha hb hm
  refine ⟨e2, ?_⟩
  rw [hl, f1, f2, insert, e1, g4]
  simp

theorem erase_spec {t : AvlTree V} (k : ℕ) (ht : t.Avl) (hk : t.toList.Pairwise fun a b => a.1 < b.1) :
    (erase t k).Avl ∧ (erase t k).toList = t.toList.filter fun a => a.1 ≠ k := by
  obtain ⟨h1, h2, -⟩ := descend_ctx k ht
  obtain ⟨g1, g2, g3, g4⟩ := eraseRoot_spec h1
  obtain ⟨e1, e2, -, -⟩ := zip_spec _ h2 g1 g2 g3
  obtain ⟨m, hm, -, hl, ha, hb⟩ := descend_split k hk
  obtain ⟨-, -, f3, -⟩ := filter_place ha hb hm
  refine ⟨e2, ?_⟩
  rw [hl, f3, erase, e1, g4]
  simp

omit [Inhabited V] in
theorem find_spec {t : AvlTree V} (k : ℕ) (hk : t.toList.Pairwise fun a b => a.1 < b.1) :
    (t.toList.find? fun a => a.1 == k).map Prod.snd = (descend k nil t).2.rootVal := by
  obtain ⟨m, hm, hv, hl, ha, hb⟩ := descend_split k hk
  rw [hl, (filter_place ha hb hm).2.2.2, hv]

omit [Inhabited V] in
theorem head_spec (t : AvlTree V) : t.toList.head? = (descendMin nil t).2.rootPair := by
  by_cases h0 : t = nil
  · subst h0
    rfl
  · have hw := (descendMin_walk nil t).toList
    obtain ⟨hlo, h, k, v, r, hp⟩ := descendMin_place nil t h0
    have : t.toList = (nil : AvlTree V).lo ++ (t.toList ++ (nil : AvlTree V).hi) := by simp [lo, hi]
    rw [this, ← hw, hlo, hp]
    rfl

/-! ## Listing all keys

A list of trees is refined in passes. The pass with the number `g` replaces every tree of height `g` by its
left child, its root, and its right child. A root is kept as a tree with the height `0`, so that no later
pass changes it. The passes go from the full height down to `1`. A node of height `h` takes part in `h`
passes. The heights of all nodes together are at most linear in the number of nodes, so the total length of
the lists is linear. -/

/-- One tree in the pass with the number `g`. -/
def expand (g : ℕ) (t : AvlTree V) : List (AvlTree V) :=
  if t.isNil then [t]
  else if decide (t.ht = g) then [t.left, node nil 0 t.key t.val nil, t.right] else [t]

/-- The passes with the numbers `g, …, 1`. -/
def passes : ℕ → List (AvlTree V) → List (AvlTree V)
  | 0, l => l
  | g + 1, l => passes g (l.flatMap (expand (g + 1)))

/-- The total length of all lists that occur. -/
def passCost : ℕ → List (AvlTree V) → ℕ
  | 0, l => l.length
  | g + 1, l => l.length + passCost g (l.flatMap (expand (g + 1)))

theorem passes_append (g : ℕ) (a b : List (AvlTree V)) : passes g (a ++ b) = passes g a ++ passes g b := by
  induction g generalizing a b with
  | zero => rfl
  | succ g ih => simp only [passes, List.flatMap_append, ih]

theorem passCost_append (g : ℕ) (a b : List (AvlTree V)) :
    passCost g (a ++ b) = passCost g a + passCost g b := by
  induction g generalizing a b with
  | zero => simp [passCost]
  | succ g ih =>
    simp only [passCost, List.flatMap_append, ih, List.length_append]
    omega

/-- A root that is kept stays as it is. -/
theorem passes_kept (g k : ℕ) (v : V) : passes g [node nil 0 k v nil] = [node nil 0 k v nil] ∧
    passCost g [node nil 0 k v nil] = g + 1 := by
  induction g with
  | zero => exact ⟨rfl, rfl⟩
  | succ g ih =>
    have h : [node nil 0 k v nil].flatMap (expand (g + 1)) = [node nil 0 k v nil] := by
      simp [expand, isNil, ht_node]
    simp only [passes, passCost, h, ih]
    exact ⟨trivial, by simp; omega⟩

theorem passes_spec (g : ℕ) {t : AvlTree V} (ht : t.Avl) (hg : t.ht ≤ g) :
    (passes g [t]).filterMap rootPair = t.toList ∧
      passCost g [t] + 2 * t.ht ≤ g + 1 + 6 * t.toList.length := by
  induction g generalizing t with
  | zero =>
    cases t with
    | nil => exact ⟨rfl, le_rfl⟩
    | node l h k v r =>
      have := ht.2.2.1
      rw [ht_node] at hg
      omega
  | succ g ih =>
    by_cases hc : t.isNil = false ∧ t.ht = g + 1
    · cases t with
      | nil => simp [isNil] at hc
      | node l h k v r =>
        obtain ⟨hl, hr, hh, h1, h2⟩ := ht
        rw [ht_node] at hc hg
        obtain ⟨a1, a2⟩ := ih hl (by omega)
        obtain ⟨b1, b2⟩ := ih hr (by omega)
        obtain ⟨c1, c2⟩ := passes_kept g k v
        have h3 : [node l h k v r].flatMap (expand (g + 1)) = [l] ++ ([node nil 0 k v nil] ++ [r]) := by
          simp [expand, isNil, ht_node, hc.2, left, right, key, val]
        simp only [passes, passCost, h3, passes_append, passCost_append, List.filterMap_append, a1, b1, c1,
          c2, toList, List.length_append, List.length_cons, List.length_nil, ht_node]
        refine ⟨rfl, ?_⟩
        omega
    · have h3 : [t].flatMap (expand (g + 1)) = [t] := by
        cases t with
        | nil => rfl
        | node l h k v r =>
          have : ¬h = g + 1 := fun h => hc ⟨rfl, h⟩
          simp [expand, isNil, ht_node, this]
      have h4 : t.ht ≤ g := by
        cases t with
        | nil => exact Nat.zero_le _
        | node l h k v r =>
          have : ¬h = g + 1 := fun h => hc ⟨rfl, h⟩
          rw [ht_node] at hg ⊢
          omega
      obtain ⟨a1, a2⟩ := ih ht h4
      simp only [passes, passCost, h3, a1, List.length_cons, List.length_nil]
      exact ⟨trivial, by omega⟩

/-- All passes together take linear time. -/
theorem passCost_le {t : AvlTree V} (ht : t.Avl) : passCost t.ht [t] ≤ 6 * t.toList.length + 1 := by
  have := (passes_spec t.ht ht le_rfl).2
  omega

end AvlTree
end MinCostFlowRandomizedNearLinear
