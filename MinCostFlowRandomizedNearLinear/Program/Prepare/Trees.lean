module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree

/-!
# The preparation of Algorithm 2: the search trees

The first tree groups the parallel arcs. The second one gives the number of a group for its key. The third
one holds the numbers `δ_v` of Definition 4.4. This file describes the trees as sorted lists. Nothing here is
about programs.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PrepareProgram

open Cslib.WordRAM

variable {V : Type*}

/-! ## Sorted lists -/

theorem mem_insert {l : List (ℕ × V)} {k k' : ℕ} {v v' : V} :
    (k', v') ∈ keyedInsert l k v ↔ (k' = k ∧ v' = v) ∨ (k' ≠ k ∧ (k', v') ∈ l) := by
  unfold keyedInsert
  simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩)
    · exact .inr ⟨h2.ne, h1⟩
    · exact .inl h
    · exact .inr ⟨h2.ne', h1⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .inr (.inl h)
    · rcases Nat.lt_or_gt_of_ne h1 with h | h
      · exact .inl ⟨h2, h⟩
      · exact .inr (.inr ⟨h2, h⟩)

theorem keyed_insert {l : List (ℕ × V)} (h : IsKeyed l) (k : ℕ) (v : V) :
    IsKeyed (keyedInsert l k v) := by
  unfold keyedInsert IsKeyed
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨fun a ha => ?_, h.filter _⟩, fun a ha b hb => ?_⟩
  · simpa using (List.mem_filter.1 ha).2
  · have h1 : a.1 < k := by simpa using (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · have h2 : k < b.1 := by simpa using (List.mem_filter.1 hb).2
      exact h1.trans h2

theorem keyed_nodup {l : List (ℕ × V)} (h : IsKeyed l) : l.Nodup :=
  h.imp fun {a b} hab he => by rw [he] at hab; exact lt_irrefl _ hab

theorem keyed_keys {l : List (ℕ × V)} (h : IsKeyed l) : (l.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact h.imp fun hab => hab.ne

theorem keyed_unique {l : List (ℕ × V)} (h : IsKeyed l) {k : ℕ} {v v' : V} (h1 : (k, v) ∈ l)
    (h2 : (k, v') ∈ l) : v = v' := by
  have := List.inj_on_of_nodup_map (keyed_keys h) h1 h2 rfl
  exact (Prod.mk.inj this).2

/-- Sorted lists with the same entries are equal. -/
theorem keyed_ext {l l' : List (ℕ × V)} (h : IsKeyed l) (h' : IsKeyed l')
    (hm : ∀ k v, (k, v) ∈ l ↔ (k, v) ∈ l') : l = l' := by
  refine List.Perm.eq_of_pairwise (le := fun a b : ℕ × V => a.1 < b.1) ?_ h h'
    ((List.perm_ext_iff_of_nodup (keyed_nodup h) (keyed_nodup h')).2 fun a => hm a.1 a.2)
  intro a b _ _ h1 h2
  exact absurd (h1.trans h2) (lt_irrefl _)

theorem length_insert_le {l : List (ℕ × V)} (h : IsKeyed l) (k : ℕ) (v : V) :
    (keyedInsert l k v).length ≤ l.length + 1 := by
  have h1 := (List.subperm_of_subset (keyed_keys (keyed_insert h k v))
    (l₂ := k :: l.map Prod.fst) fun a ha => ?_).length_le
  · simpa using h1
  · obtain ⟨⟨k', v'⟩, h2, rfl⟩ := List.mem_map.1 ha
    rcases mem_insert.1 h2 with h3 | h3
    · exact List.mem_cons.2 (.inl h3.1)
    · exact List.mem_cons.2 (.inr (List.mem_map.2 ⟨_, h3.2, rfl⟩))

theorem find_eq_some {l : List (ℕ × V)} (h : IsKeyed l) {k : ℕ} {v : V} :
    keyedFind l k = some v ↔ (k, v) ∈ l := by
  unfold keyedFind
  constructor
  · intro h1
    obtain ⟨⟨k', v'⟩, h2, h3⟩ := Option.map_eq_some_iff.1 h1
    have h4 : k' = k := by simpa using List.find?_some h2
    dsimp only at h3
    subst h3 h4
    exact List.mem_of_find?_eq_some h2
  · intro h1
    cases h2 : l.find? fun a => a.1 == k with
    | none => exact absurd (by simp) (List.find?_eq_none.1 h2 _ h1)
    | some a =>
      obtain ⟨k', v'⟩ := a
      have h4 : k' = k := by simpa using List.find?_some h2
      subst h4
      rw [keyed_unique h h1 (List.mem_of_find?_eq_some h2)]
      rfl

theorem find_eq_none {l : List (ℕ × V)} {k : ℕ} (h : ∀ v, (k, v) ∉ l) : keyedFind l k = none := by
  unfold keyedFind
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  rintro ⟨k', v⟩ h1 h2
  have : k' = k := by simpa using h2
  subst this
  exact h v h1

/-! ## The groups -/

/-- An arc as it is stored: tail, head, capacity and cost. -/
abbrev Arc : Type := ℕ × ℕ × ℕ × ℤ

/-- The key of an arc: one word made of cost, tail and head. -/
def key (s : ℕ) (a : Arc) : ℕ := (Signed.encode a.2.2.2 * 2 ^ s + a.1) * 2 ^ s + a.2.1

theorem encode_inj {a b : ℤ} (h : Signed.encode a = Signed.encode b) : a = b := by
  unfold Signed.encode at h
  split_ifs at h <;> omega

theorem key_inj {s : ℕ} {a b : Arc} (ha : a.1 < 2 ^ s ∧ a.2.1 < 2 ^ s) (hb : b.1 < 2 ^ s ∧ b.2.1 < 2 ^ s)
    (h : key s a = key s b) : a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.2 = b.2.2.2 := by
  have split : ∀ {x x' y y' : ℕ}, y < 2 ^ s → y' < 2 ^ s → x * 2 ^ s + y = x' * 2 ^ s + y' →
      x = x' ∧ y = y' := by
    intro x x' y y' hy hy' he
    have h1 := congrArg (· / 2 ^ s) he
    have h2 := congrArg (· % 2 ^ s) he
    have h3 : 0 < 2 ^ s := Nat.two_pow_pos s
    simp only [Nat.mul_comm _ (2 ^ s), Nat.mul_add_div h3,
      Nat.mul_add_mod, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hy', Nat.mod_eq_of_lt hy,
      Nat.mod_eq_of_lt hy', Nat.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := split ha.2 hb.2 h
  obtain ⟨h3, h4⟩ := split ha.1 hb.1 h1
  exact ⟨h4, h2, encode_inj h3⟩

/-- Add an arc to the tree of the groups. The value of a key is the grouped arc. -/
def groupStep (s : ℕ) (T : List (ℕ × Arc)) (a : Arc) : List (ℕ × Arc) :=
  if decide (0 < a.2.2.1) then
    keyedInsert T (key s a) (a.1, a.2.1, (keyedFind T (key s a)).elim 0 (fun b => b.2.2.1) + a.2.2.1,
      a.2.2.2)
  else T

/-- The tree of the groups. -/
def groupTree (s : ℕ) (l : List Arc) : List (ℕ × Arc) := l.foldl (groupStep s) []

/-- The sum of the capacities of the arcs with the key `k`. -/
def capSum (s : ℕ) (l : List Arc) (k : ℕ) : ℕ :=
  (l.map fun a => if key s a = k then a.2.2.1 else 0).sum

/-- The arcs of an instance whose vertices are less than `2^s`. -/
def Valid (s : ℕ) (l : List Arc) : Prop := ∀ a ∈ l, a.1 < 2 ^ s ∧ a.2.1 < 2 ^ s

theorem capSum_eq_zero {s : ℕ} {l : List Arc} {k : ℕ} (h : ∀ a ∈ l, 0 < a.2.2.1 → key s a ≠ k) :
    capSum s l k = 0 := by
  unfold capSum
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  split_ifs with h1
  · by_contra h2
    exact h a ha (Nat.pos_of_ne_zero h2) h1
  · rfl

theorem groupTree_spec (s : ℕ) (l : List Arc) (hl : Valid s l) : IsKeyed (groupTree s l) ∧
    ∀ k v, (k, v) ∈ groupTree s l ↔
      ∃ a ∈ l, 0 < a.2.2.1 ∧ key s a = k ∧ v = (a.1, a.2.1, capSum s l k, a.2.2.2) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨List.Pairwise.nil, fun k v => by simp [groupTree]⟩
  | append_singleton l a ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb => hl b (List.mem_append_left _ hb)
    have e : groupTree s (l ++ [a]) = groupStep s (groupTree s l) a := by
      unfold groupTree
      rw [List.foldl_append]
      rfl
    have hsum : ∀ k, capSum s (l ++ [a]) k = capSum s l k + if key s a = k then a.2.2.1 else 0 := by
      intro k
      simp [capSum]
    rw [e, groupStep]
    by_cases hc : 0 < a.2.2.1
    · rw [ite_eq_left (by simpa using hc)]
      refine ⟨keyed_insert h1 _ _, fun k v => ?_⟩
      have hold : (keyedFind (groupTree s l) (key s a)).elim 0 (fun b => b.2.2.1) =
          capSum s l (key s a) := by
        by_cases h3 : ∃ b ∈ l, 0 < b.2.2.1 ∧ key s b = key s a
        · obtain ⟨b, hb, h4, h5⟩ := h3
          rw [(find_eq_some h1).2 ((h2 _ _).2 ⟨b, hb, h4, h5, rfl⟩)]
          rfl
        · rw [find_eq_none fun v hv => by
            obtain ⟨b, hb, h4, h5, -⟩ := (h2 _ _).1 hv
            exact h3 ⟨b, hb, h4, h5⟩]
          exact (capSum_eq_zero fun b hb h4 h5 => h3 ⟨b, hb, h4, h5⟩).symm
      rw [mem_insert, hold, h2]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨h3, b, hb, h4, h5, rfl⟩)
        · exact ⟨a, by simp, hc, rfl, by rw [hsum, ite_eq_left rfl]⟩
        · exact ⟨b, by simp [hb], h4, h5, by rw [hsum, ite_eq_right (Ne.symm h3), Nat.add_zero]⟩
      · rintro ⟨b, hb, h4, h5, rfl⟩
        by_cases h3 : k = key s a
        · refine .inl ⟨h3, ?_⟩
          obtain ⟨g1, g2, g3⟩ := key_inj (hl b hb) (hl a (by simp)) (h5.trans h3)
          rw [hsum, ite_eq_left h3.symm, g1, g2, g3, h3]
        · refine .inr ⟨h3, b, ?_, h4, h5, by rw [hsum, ite_eq_right (Ne.symm h3), Nat.add_zero]⟩
          rcases List.mem_append.1 hb with hb | hb
          · exact hb
          · rw [List.mem_singleton.1 hb] at h5
            exact absurd h5.symm h3
    · rw [ite_eq_right (by simpa using hc)]
      refine ⟨h1, fun k v => ?_⟩
      have h0 : a.2.2.1 = 0 := by omega
      have h3 : capSum s (l ++ [a]) k = capSum s l k := by rw [hsum, h0]; simp
      rw [h2, h3]
      constructor
      · rintro ⟨b, hb, h⟩
        exact ⟨b, by simp [hb], h⟩
      · rintro ⟨b, hb, h4, h⟩
        refine ⟨b, ?_, h4, h⟩
        rcases List.mem_append.1 hb with hb | hb
        · exact hb
        · rw [List.mem_singleton.1 hb] at h4
          exact absurd h4 hc

theorem capSum_le (s : ℕ) (l : List Arc) (k : ℕ) : capSum s l k ≤ (l.map fun a => a.2.2.1).sum := by
  refine List.sum_le_sum fun a _ => ?_
  split_ifs <;> omega

/-- More arcs give at least as many groups. -/
theorem length_groupTree_le {s : ℕ} {p l : List Arc} (h : Valid s (p ++ l)) :
    (groupTree s p).length ≤ (groupTree s (p ++ l)).length := by
  obtain ⟨h1, h2⟩ := groupTree_spec s p fun a ha => h a (List.mem_append_left _ ha)
  obtain ⟨h3, h4⟩ := groupTree_spec s _ h
  have h5 := (List.subperm_of_subset (keyed_keys h1)
    (l₂ := (groupTree s (p ++ l)).map Prod.fst) fun a ha => ?_).length_le
  · simpa using h5
  · obtain ⟨⟨k, v⟩, h6, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b, hb, h7, h8, -⟩ := (h2 _ _).1 h6
    exact List.mem_map.2 ⟨(k, _), (h4 _ _).2 ⟨b, List.mem_append_left _ hb, h7, h8, rfl⟩, rfl⟩

theorem length_groupTree_le_length {s : ℕ} {l : List Arc} (h : Valid s l) :
    (groupTree s l).length ≤ l.length := by
  obtain ⟨h1, h2⟩ := groupTree_spec s l h
  have h5 := (List.subperm_of_subset (keyed_keys h1) (l₂ := l.map (key s)) fun a ha => ?_).length_le
  · simpa using h5
  · obtain ⟨⟨k, v⟩, h6, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b, hb, -, h8, -⟩ := (h2 _ _).1 h6
    exact List.mem_map.2 ⟨b, hb, h8⟩

/-! ## The numbers of the groups -/

/-- Give the next number to a key. -/
def indexStep (S : List (ℕ × ℕ) × ℕ) (e : ℕ × Arc) : List (ℕ × ℕ) × ℕ :=
  (keyedInsert S.1 e.1 S.2, S.2 + 1)

/-- The tree that gives every key of `T` its position in `T`. -/
def indexTree (T : List (ℕ × Arc)) : List (ℕ × ℕ) := (T.foldl indexStep ([], 0)).1

theorem indexTree_spec (T : List (ℕ × Arc)) (hT : IsKeyed T) :
    (T.foldl indexStep ([], 0)).2 = T.length ∧ IsKeyed (indexTree T) ∧
      ∀ k j, (k, j) ∈ indexTree T ↔ ∃ v, T[j]? = some (k, v) := by
  induction T using List.reverseRecOn with
  | nil => exact ⟨rfl, List.Pairwise.nil, fun k j => by simp [indexTree]⟩
  | append_singleton T e ih =>
    obtain ⟨g1, g2⟩ : IsKeyed T ∧ ∀ a ∈ T, a.1 < e.1 := by
      have := List.pairwise_append.1 hT
      exact ⟨this.1, fun a ha => this.2.2 a ha e (by simp)⟩
    obtain ⟨h1, h2, h3⟩ := ih g1
    have e1 : (T ++ [e]).foldl indexStep ([], 0) = indexStep (T.foldl indexStep ([], 0)) e := by
      rw [List.foldl_append]
      rfl
    unfold indexTree at h2 h3 ⊢
    rw [e1, indexStep, h1]
    refine ⟨by simp, keyed_insert h2 _ _, fun k j => ?_⟩
    rw [mem_insert, h3]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨-, v, h4⟩)
      · exact ⟨e.2, by simp⟩
      · refine ⟨v, ?_⟩
        obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 h4
        rw [List.getElem?_append_left hj, h4]
    · rintro ⟨v, h4⟩
      rcases Nat.lt_or_ge j T.length with hj | hj
      · rw [List.getElem?_append_left hj] at h4
        exact .inr ⟨(g2 _ (List.mem_of_getElem? h4)).ne, v, h4⟩
      · obtain ⟨hj', h5⟩ := List.getElem?_eq_some_iff.1 h4
        have hj'' : j = T.length := by simp at hj'; omega
        subst hj''
        have : e = (k, v) := by simpa using h5
        exact .inl ⟨by rw [this], rfl⟩

/-- The number of the group of an arc. -/
def groupOf (s : ℕ) (I : List (ℕ × ℕ)) (a : Arc) : ℕ :=
  if decide (0 < a.2.2.1) then (keyedFind I (key s a)).elim 0 id else 0

/-! ## The numbers of the vertices -/

/-- The function `f` on `0, …, n - 1` as a sorted list. -/
def table (n : ℕ) (f : ℕ → ℤ) : List (ℕ × ℤ) := (List.range n).map fun v => (v, f v)

theorem mem_table {n : ℕ} {f : ℕ → ℤ} {k : ℕ} {z : ℤ} : (k, z) ∈ table n f ↔ k < n ∧ z = f k := by
  unfold table
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨v, h1, rfl, rfl⟩
    exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨k, h1, rfl, rfl⟩

theorem keyed_table (n : ℕ) (f : ℕ → ℤ) : IsKeyed (table n f) := by
  unfold table IsKeyed
  rw [List.pairwise_map]
  exact List.pairwise_lt_range

@[simp] theorem length_table (n : ℕ) (f : ℕ → ℤ) : (table n f).length = n := by simp [table]

theorem find_table {n : ℕ} (f : ℕ → ℤ) {v : ℕ} (hv : v < n) : keyedFind (table n f) v = some (f v) :=
  (find_eq_some (keyed_table n f)).2 (mem_table.2 ⟨hv, rfl⟩)

theorem insert_table {n : ℕ} (f : ℕ → ℤ) {v : ℕ} (hv : v < n) (z : ℤ) :
    keyedInsert (table n f) v z = table n (Function.update f v z) := by
  refine keyed_ext (keyed_insert (keyed_table _ _) _ _) (keyed_table _ _) fun k y => ?_
  rw [mem_insert, mem_table, mem_table]
  by_cases h : k = v
  · subst h
    simp [hv]
  · simp [h]

theorem insert_table_succ {i : ℕ} (f : ℕ → ℤ) :
    keyedInsert (table i f) i (f i) = table (i + 1) f := by
  refine keyed_ext (keyed_insert (keyed_table _ _) _ _) (keyed_table _ _) fun k y => ?_
  rw [mem_insert, mem_table, mem_table]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨-, h1, h2⟩)
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases h : k = i
    · subst h
      exact .inl ⟨rfl, h2⟩
    · exact .inr ⟨h, by omega, h2⟩

/-- Store twice the next net inflow. -/
def startStep (S : List (ℕ × ℤ) × ℕ) (b : ℤ) : List (ℕ × ℤ) × ℕ := (keyedInsert S.1 S.2 (b + b), S.2 + 1)

theorem start_spec (f : ℕ → ℤ) (l : List ℤ) (hl : ∀ i (hi : i < l.length), f i = 2 * l[i]) :
    l.foldl startStep ([], 0) = (table l.length f, l.length) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.foldl_append, ih fun i hi => by
      rw [hl i (by simp; omega), List.getElem_append_left hi]]
    have h1 := hl l.length (by simp)
    rw [List.getElem_append_right le_rfl] at h1
    simp only [Nat.sub_self, List.getElem_singleton] at h1
    simp only [List.foldl_cons, List.foldl_nil, startStep, List.length_append, List.length_singleton]
    rw [show b + b = f l.length by omega, insert_table_succ]

/-- Add `z` to the number of the vertex `v`. -/
def addAt (T : List (ℕ × ℤ)) (v : ℕ) (z : ℤ) : List (ℕ × ℤ) :=
  keyedInsert T v ((keyedFind T v).elim 0 id + z)

theorem addAt_table {n : ℕ} (f : ℕ → ℤ) {v : ℕ} (hv : v < n) (z : ℤ) :
    addAt (table n f) v z = table n fun x => f x + if v = x then z else 0 := by
  unfold addAt
  rw [find_table f hv]
  refine (insert_table f hv _).trans (congrArg _ (funext fun x => ?_))
  by_cases h : x = v
  · subst h
    simp
  · rw [Function.update_of_ne h, ite_eq_right (Ne.symm h), Int.add_zero]

/-- A grouped arc changes the numbers of its two ends. -/
def excessStep (T : List (ℕ × ℤ)) (e : ℕ × Arc) : List (ℕ × ℤ) :=
  addAt (addAt T e.2.1 e.2.2.2.1) e.2.2.1 (-(e.2.2.2.1 : ℤ))

/-- What a grouped arc adds to the number of the vertex `x`. -/
def contrib (x : ℕ) (e : ℕ × Arc) : ℤ :=
  (if e.2.1 = x then (e.2.2.2.1 : ℤ) else 0) + if e.2.2.1 = x then -(e.2.2.2.1 : ℤ) else 0

theorem excessStep_table {n : ℕ} (f : ℕ → ℤ) {e : ℕ × Arc} (h : e.2.1 < n ∧ e.2.2.1 < n) :
    excessStep (table n f) e = table n fun x => f x + contrib x e := by
  unfold excessStep contrib
  rw [addAt_table f h.1, addAt_table _ h.2]
  exact congrArg _ (funext fun x => Int.add_assoc _ _ _)

theorem excess_spec {n : ℕ} (l : List (ℕ × Arc)) (h : ∀ e ∈ l, e.2.1 < n ∧ e.2.2.1 < n) :
    ∀ f : ℕ → ℤ, l.foldl excessStep (table n f) = table n fun x => f x + (l.map (contrib x)).sum := by
  induction l with
  | nil => intro f; simp
  | cons e l ih =>
    intro f
    rw [List.foldl_cons, excessStep_table f (h e (by simp)), ih fun e he => h e (by simp [he])]
    refine congrArg _ (funext fun x => ?_)
    rw [List.map_cons, List.sum_cons]
    exact Int.add_assoc _ _ _

theorem natAbs_contrib_le (x : ℕ) (e : ℕ × Arc) : (contrib x e).natAbs ≤ e.2.2.2.1 := by
  unfold contrib
  split_ifs <;> omega

end PrepareProgram

end MinCostFlowRandomizedNearLinear
