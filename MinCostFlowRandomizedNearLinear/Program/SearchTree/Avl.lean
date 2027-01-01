module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Ring

/-!
# Helpers for search trees: AVL trees

This file is about trees as mathematical objects. A node stores its height, and the heights of its two
children differ by at most one. An operation walks down and collects the way back in a stack. Then it walks
back up and rebuilds the nodes on the way.

The stack is a tree too, which saves a second data type. Its node `node s d k v r` means: the way above is
`s`, the last node had the key `k` with the value `v`, we went to the left child if `d = 0` and to the right
child if not, and `r` is the other child.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-- Binary trees with a number, a key and a value at every node. The number is the height. -/
inductive AvlTree (V : Type*) where
  /-- The empty tree. -/
  | nil : AvlTree V
  /-- A left child, a height, a key, a value, and a right child. -/
  | node (l : AvlTree V) (h k : ℕ) (v : V) (r : AvlTree V) : AvlTree V

namespace AvlTree

variable {V : Type*}

/-! ## The parts of a tree -/

/-- The height that is stored at the root. -/
def ht : AvlTree V → ℕ
  | nil => 0
  | node _ h _ _ _ => h

theorem ht_nil : (nil : AvlTree V).ht = 0 := rfl

theorem ht_node (l : AvlTree V) (h k : ℕ) (v : V) (r : AvlTree V) : (node l h k v r).ht = h := rfl

/-- The left child. -/
def left : AvlTree V → AvlTree V
  | nil => nil
  | node l _ _ _ _ => l

/-- The right child. -/
def right : AvlTree V → AvlTree V
  | nil => nil
  | node _ _ _ _ r => r

/-- The key at the root. -/
def key : AvlTree V → ℕ
  | nil => 0
  | node _ _ k _ _ => k

/-- The value at the root. -/
def val [Inhabited V] : AvlTree V → V
  | nil => default
  | node _ _ _ v _ => v

/-- Is the tree empty? -/
def isNil : AvlTree V → Bool
  | nil => true
  | node _ _ _ _ _ => false

/-- The keys and values from left to right. -/
def toList : AvlTree V → List (ℕ × V)
  | nil => []
  | node l _ k v r => l.toList ++ (k, v) :: r.toList

/-- The heights are right, and the heights of two siblings differ by at most one. -/
def Avl : AvlTree V → Prop
  | nil => True
  | node l h _ _ r => Avl l ∧ Avl r ∧ h = max l.ht r.ht + 1 ∧ l.ht ≤ r.ht + 1 ∧ r.ht ≤ l.ht + 1

/-- The height is at most twice the number of binary digits of the number of keys: two levels down, the
number of keys is at most half. -/
theorem Avl.ht_le {t : AvlTree V} (ht : t.Avl) : t.ht ≤ 2 * Nat.size t.toList.length := by
  induction t with
  | nil => exact Nat.zero_le _
  | node l h k v r ihl ihr =>
    obtain ⟨hl, hr, hh, h1, h2⟩ := ht
    have ihl := ihl hl
    have ihr := ihr hr
    let m := min l.toList.length r.toList.length
    have hm : h ≤ 2 * Nat.size m + 2 := by
      rcases min_choice l.toList.length r.toList.length with e | e <;>
        · simp only [m, e]
          omega
    have hsize : Nat.size m + 1 ≤ Nat.size (node l h k v r).toList.length := by
      have h3 : 2 ^ Nat.size m ≤ 2 * m + 1 := by
        by_cases h0 : m = 0
        · simp [h0]
        · have h4 : 0 < Nat.size m := Nat.size_pos.2 (Nat.pos_of_ne_zero h0)
          have h5 : 2 ^ (Nat.size m - 1) ≤ m := Nat.lt_size.1 (by omega)
          have h6 : 2 ^ Nat.size m = 2 * 2 ^ (Nat.size m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel h4]
          omega
      refine Nat.lt_size.2 (h3.trans ?_)
      have := min_le_left l.toList.length r.toList.length
      have := min_le_right l.toList.length r.toList.length
      simp only [toList, List.length_append, List.length_cons]
      omega
    change h ≤ _
    omega

/-! ## Rebuilding a node -/

/-- A node with the right height. -/
def mk (l : AvlTree V) (k : ℕ) (v : V) (r : AvlTree V) : AvlTree V :=
  node l ((if decide (l.ht < r.ht) then r.ht else l.ht) + 1) k v r

theorem ht_mk (l : AvlTree V) (k : ℕ) (v : V) (r : AvlTree V) : (mk l k v r).ht = max l.ht r.ht + 1 := by
  simp only [mk, ht_node, decide_eq_true_eq]
  split_ifs <;> omega

theorem toList_mk (l : AvlTree V) (k : ℕ) (v : V) (r : AvlTree V) :
    (mk l k v r).toList = l.toList ++ (k, v) :: r.toList := rfl

theorem avl_mk {l r : AvlTree V} {k : ℕ} {v : V} (hl : l.Avl) (hr : r.Avl) (h1 : l.ht ≤ r.ht + 1)
    (h2 : r.ht ≤ l.ht + 1) : (mk l k v r).Avl :=
  ⟨hl, hr, ht_mk l k v r, h1, h2⟩

variable [Inhabited V]

/-- The left child `l` is too high: rotate to the right, once or twice. -/
def rotR (l : AvlTree V) (k : ℕ) (v : V) (r : AvlTree V) : AvlTree V :=
  if decide (l.left.ht < l.right.ht) then
    mk (mk l.left l.key l.val l.right.left) l.right.key l.right.val (mk l.right.right k v r)
  else mk l.left l.key l.val (mk l.right k v r)

/-- The right child `r` is too high: rotate to the left, once or twice. -/
def rotL (l : AvlTree V) (k : ℕ) (v : V) (r : AvlTree V) : AvlTree V :=
  if decide (r.right.ht < r.left.ht) then
    mk (mk l k v r.left.left) r.left.key r.left.val (mk r.left.right r.key r.val r.right)
  else mk (mk l k v r.left) r.key r.val r.right

/-- A balanced node, if the heights of `l` and `r` differ by at most two. -/
def balance (l : AvlTree V) (k : ℕ) (v : V) (r : AvlTree V) : AvlTree V :=
  if decide (r.ht + 1 < l.ht) then rotR l k v r
  else if decide (l.ht + 1 < r.ht) then rotL l k v r else mk l k v r

/-- What `balance` does for the order and for the heights. -/
structure BalanceSpec (l : AvlTree V) (k : ℕ) (v : V) (r t : AvlTree V) : Prop where
  toList : t.toList = l.toList ++ (k, v) :: r.toList
  avl : t.Avl
  le_ht : max l.ht r.ht ≤ t.ht
  ht_le : t.ht ≤ max l.ht r.ht + 1
  ht_eq : l.ht ≤ r.ht + 1 → r.ht ≤ l.ht + 1 → t.ht = max l.ht r.ht + 1

theorem rotR_spec {l r : AvlTree V} (k : ℕ) (v : V) (hl : l.Avl) (hr : r.Avl) (h : l.ht = r.ht + 2) :
    BalanceSpec l k v r (rotR l k v r) := by
  obtain _ | ⟨a, h1, k1, v1, b⟩ := l
  · simp [ht_nil] at h
  obtain ⟨ha, hb, hh, h3, h4⟩ := hl
  simp only [ht_node] at h
  unfold rotR
  simp only [decide_eq_true_eq]
  split_ifs with hc <;> simp only [left, right] at hc
  · obtain _ | ⟨c, h2, k2, v2, d⟩ := b
    · simp [ht_nil] at hc
    obtain ⟨hc', hd, hh', h5, h6⟩ := hb
    simp only [ht_node, left, right] at *
    refine ⟨by simp [toList_mk, toList, key, val], ?_, ?_, ?_, ?_⟩
    · refine avl_mk (avl_mk ha hc' ?_ ?_) (avl_mk hd hr ?_ ?_) ?_ ?_ <;> (try simp only [ht_mk]) <;> omega
    all_goals
      simp only [ht_mk, ht_node]
      omega
  · refine ⟨by simp [toList_mk, toList, left, right, key, val], ?_, ?_, ?_, ?_⟩
    · refine avl_mk ha (avl_mk hb hr ?_ ?_) ?_ ?_ <;> simp only [ht_mk, left, right] <;> omega
    all_goals
      simp only [ht_mk, ht_node, left, right]
      omega

theorem rotL_spec {l r : AvlTree V} (k : ℕ) (v : V) (hl : l.Avl) (hr : r.Avl) (h : r.ht = l.ht + 2) :
    BalanceSpec l k v r (rotL l k v r) := by
  obtain _ | ⟨a, h1, k1, v1, b⟩ := r
  · simp [ht_nil] at h
  obtain ⟨ha, hb, hh, h3, h4⟩ := hr
  simp only [ht_node] at h
  unfold rotL
  simp only [decide_eq_true_eq]
  split_ifs with hc <;> simp only [left, right] at hc
  · obtain _ | ⟨c, h2, k2, v2, d⟩ := a
    · simp [ht_nil] at hc
    obtain ⟨hc', hd, hh', h5, h6⟩ := ha
    simp only [ht_node, left, right] at *
    refine ⟨by simp [toList_mk, toList, key, val], ?_, ?_, ?_, ?_⟩
    · refine avl_mk (avl_mk hl hc' ?_ ?_) (avl_mk hd hb ?_ ?_) ?_ ?_ <;> (try simp only [ht_mk]) <;> omega
    all_goals
      simp only [ht_mk, ht_node]
      omega
  · refine ⟨by simp [toList_mk, toList, left, right, key, val], ?_, ?_, ?_, ?_⟩
    · refine avl_mk (avl_mk hl ha ?_ ?_) hb ?_ ?_ <;> simp only [ht_mk, left, right] <;> omega
    all_goals
      simp only [ht_mk, ht_node, left, right]
      omega

theorem balance_spec {l r : AvlTree V} (k : ℕ) (v : V) (hl : l.Avl) (hr : r.Avl) (h1 : l.ht ≤ r.ht + 2)
    (h2 : r.ht ≤ l.ht + 2) : BalanceSpec l k v r (balance l k v r) := by
  unfold balance
  simp only [decide_eq_true_eq]
  split_ifs with h3 h4
  · exact rotR_spec k v hl hr (by omega)
  · exact rotL_spec k v hl hr (by omega)
  · refine ⟨toList_mk .., avl_mk hl hr (by omega) (by omega), ?_, (ht_mk ..).le,
      fun _ _ => ht_mk ..⟩
    rw [ht_mk]
    omega

/-! ## The way back up -/

/-- Put the tree `t` back below the stack `s`, and rebuild the nodes on the way up. -/
def zip : AvlTree V → AvlTree V → AvlTree V
  | nil, t => t
  | node s d k v r, t => zip s (if decide (d = 0) then balance t k v r else balance r k v t)

omit [Inhabited V] in
/-- The number of nodes on the stack. -/
def len : AvlTree V → ℕ
  | nil => 0
  | node s _ _ _ _ => s.len + 1

/-- The keys to the left of the place that the stack describes. -/
def lo : AvlTree V → List (ℕ × V)
  | nil => []
  | node s d k v r => if d = 0 then s.lo else s.lo ++ (r.toList ++ [(k, v)])

/-- The keys to the right of the place that the stack describes. -/
def hi : AvlTree V → List (ℕ × V)
  | nil => []
  | node s d k v r => if d = 0 then (k, v) :: (r.toList ++ s.hi) else s.hi

/-- The stack fits a tree of height `H` at its lower end. -/
def Ctx : AvlTree V → ℕ → Prop
  | nil, _ => True
  | node s _ _ _ r, H => r.Avl ∧ H ≤ r.ht + 1 ∧ r.ht ≤ H + 1 ∧ Ctx s (max H r.ht + 1)

/-- The height of the whole tree if a tree of height `H` is at the lower end of the stack. -/
def top : AvlTree V → ℕ → ℕ
  | nil, H => H
  | node s _ _ _ r, H => top s (max H r.ht + 1)

omit [Inhabited V] in
theorem len_add_le_top (s : AvlTree V) (H : ℕ) : s.len + H ≤ s.top H := by
  induction s generalizing H with
  | nil => simp [len, top]
  | node s d k v r ih _ =>
    have := ih (max H r.ht + 1)
    simp only [len, top]
    omega

/-- One step up. -/
theorem step_spec {t r : AvlTree V} {H : ℕ} (d k : ℕ) (v : V) (ht : t.Avl) (hr : r.Avl)
    (h1 : t.ht ≤ H + 1) (h2 : H ≤ t.ht + 1) (h3 : H ≤ r.ht + 1) (h4 : r.ht ≤ H + 1) :
    let t' := if decide (d = 0) then balance t k v r else balance r k v t
    t'.toList = (if d = 0 then t.toList ++ (k, v) :: r.toList else r.toList ++ (k, v) :: t.toList) ∧
      t'.Avl ∧ t'.ht ≤ max H r.ht + 1 + 1 ∧ max H r.ht + 1 ≤ t'.ht + 1 := by
  simp only [decide_eq_true_eq]
  split_ifs with hd
  · obtain ⟨g1, g2, g3, g4, g5⟩ := balance_spec k v ht hr (by omega) (by omega)
    exact ⟨g1, g2, by omega, by omega⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := balance_spec k v hr ht (by omega) (by omega)
    exact ⟨g1, g2, by omega, by omega⟩

/-- The new tree is balanced, and it has the keys that it should have. -/
theorem zip_spec (s : AvlTree V) {t : AvlTree V} {H : ℕ} (hs : s.Ctx H) (ht : t.Avl) (h1 : t.ht ≤ H + 1)
    (h2 : H ≤ t.ht + 1) : (zip s t).toList = s.lo ++ (t.toList ++ s.hi) ∧ (zip s t).Avl ∧
      (zip s t).ht ≤ s.top H + 1 ∧ s.top H ≤ (zip s t).ht + 1 := by
  induction s generalizing t H with
  | nil => exact ⟨by simp [zip, lo, hi], ht, h1, h2⟩
  | node s d k v r ih _ =>
    obtain ⟨hr, h3, h4, hs⟩ := hs
    obtain ⟨g1, g2, g3, g4⟩ := step_spec d k v ht hr h1 h2 h3 h4
    obtain ⟨e1, e2, e3, e4⟩ := ih hs g2 g3 g4
    refine ⟨?_, e2, e3, e4⟩
    simp only [zip, lo, hi]
    rw [e1, g1]
    split_ifs <;> simp

/-! ## The way down -/

omit [Inhabited V]

/-- Walk down to the key `x`, and put the way on the stack. -/
def descend (x : ℕ) : AvlTree V → AvlTree V → AvlTree V × AvlTree V
  | s, nil => (s, nil)
  | s, node l h k v r =>
    if x < k then descend x (node s 0 k v r) l
    else if k < x then descend x (node s 1 k v l) r else (s, node l h k v r)

/-- What a walk from `(s, t)` to `(s', t')` keeps. -/
structure Walk (s t s' t' : AvlTree V) : Prop where
  toList : s'.lo ++ (t'.toList ++ s'.hi) = s.lo ++ (t.toList ++ s.hi)
  avl : t.Avl → s.Ctx t.ht → t'.Avl ∧ s'.Ctx t'.ht
  top : t.Avl → s'.top t'.ht = s.top t.ht

theorem Walk.refl (s t : AvlTree V) : Walk s t s t := ⟨rfl, fun h h' => ⟨h, h'⟩, fun _ => rfl⟩

theorem Walk.left {s l r s' t' : AvlTree V} {h k : ℕ} {v : V} (hw : Walk (node s 0 k v r) l s' t') :
    Walk s (node l h k v r) s' t' := by
  refine ⟨hw.toList.trans (by simp [lo, hi, AvlTree.toList]), ?_, ?_⟩
  · rintro ⟨hl, hr, hh, h1, h2⟩ hs
    exact hw.avl hl ⟨hr, h1, h2, hh ▸ hs⟩
  · rintro ⟨hl, hr, hh, h1, h2⟩
    rw [hw.top hl, AvlTree.top, ht, hh]

theorem Walk.right {s l r s' t' : AvlTree V} {h k : ℕ} {v : V} (hw : Walk (node s 1 k v l) r s' t') :
    Walk s (node l h k v r) s' t' := by
  refine ⟨hw.toList.trans (by simp [lo, hi, AvlTree.toList]), ?_, ?_⟩
  · rintro ⟨hl, hr, hh, h1, h2⟩ hs
    rw [ht, hh, max_comm] at hs
    exact hw.avl hr ⟨hl, h2, h1, hs⟩
  · rintro ⟨hl, hr, hh, h1, h2⟩
    rw [hw.top hr, AvlTree.top, ht, hh, max_comm]

theorem descend_walk (x : ℕ) (s t : AvlTree V) : Walk s t (descend x s t).1 (descend x s t).2 := by
  induction t generalizing s with
  | nil => exact .refl _ _
  | node l h k v r ihl ihr =>
    unfold descend
    split_ifs
    · exact (ihl _).left
    · exact (ihr _).right
    · exact .refl _ _

/-- The walk ends at the key `x`, or at the empty place where `x` belongs. -/
theorem descend_place (x : ℕ) (s t : AvlTree V)
    (hk : (s.lo ++ (t.toList ++ s.hi)).Pairwise fun a b => a.1 < b.1)
    (hlo : ∀ a ∈ s.lo, a.1 < x) (hhi : ∀ a ∈ s.hi, x < a.1) :
    (∀ a ∈ (descend x s t).1.lo, a.1 < x) ∧ (∀ a ∈ (descend x s t).1.hi, x < a.1) ∧
      ((descend x s t).2 = nil ∨ ∃ l h v r, (descend x s t).2 = node l h x v r) := by
  induction t generalizing s with
  | nil => exact ⟨hlo, hhi, .inl rfl⟩
  | node l h k v r ihl ihr =>
    have hk' := (List.pairwise_append.1 (List.pairwise_append.1 hk).2.1).1
    obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 hk'
    have h4 := (List.pairwise_cons.1 h2).1
    unfold descend
    split_ifs with c1 c2
    · refine ihl _ (by simpa [lo, hi, toList] using hk) (by simpa [lo] using hlo) ?_
      simp only [hi, ite_true, List.mem_cons, List.mem_append]
      rintro a (rfl | ha | ha)
      · exact c1
      · exact c1.trans (h4 a ha)
      · exact hhi a ha
    · refine ihr _ (by simpa [lo, hi, toList] using hk) ?_ (by simpa [hi] using hhi)
      simp only [lo, one_ne_zero, ite_false, List.mem_append, List.mem_singleton]
      rintro a (ha | ha | rfl)
      · exact hlo a ha
      · exact (h3 a ha (k, v) List.mem_cons_self).trans c2
      · exact c2
    · obtain rfl : k = x := by omega
      exact ⟨hlo, hhi, .inr ⟨l, h, v, r, rfl⟩⟩

/-- Walk down to the least key, and put the way on the stack. -/
def descendMin : AvlTree V → AvlTree V → AvlTree V × AvlTree V
  | s, nil => (s, nil)
  | s, node l h k v r => if l.isNil then (s, node l h k v r) else descendMin (node s 0 k v r) l

theorem descendMin_walk (s t : AvlTree V) : Walk s t (descendMin s t).1 (descendMin s t).2 := by
  induction t generalizing s with
  | nil => exact .refl _ _
  | node l h k v r ihl _ =>
    unfold descendMin
    split_ifs
    · exact .refl _ _
    · exact (ihl _).left

/-- The walk to the least key ends at a node without a left child, and nothing is to its left. -/
theorem descendMin_place (s t : AvlTree V) (ht : t ≠ nil) : (descendMin s t).1.lo = s.lo ∧
    ∃ h k v r, (descendMin s t).2 = node nil h k v r := by
  induction t generalizing s with
  | nil => exact absurd rfl ht
  | node l h k v r ihl _ =>
    unfold descendMin
    split_ifs with hl
    · cases l with
      | nil => exact ⟨rfl, h, k, v, r, rfl⟩
      | node _ _ _ _ _ => simp [isNil] at hl
    · obtain ⟨h1, h2⟩ := ihl (node s 0 k v r) (by rintro rfl; exact hl rfl)
      exact ⟨h1.trans (by simp [lo]), h2⟩

end AvlTree
end MinCostFlowRandomizedNearLinear
