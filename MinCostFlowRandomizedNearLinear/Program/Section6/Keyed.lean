module

public import Mathlib.Data.List.Pairwise
public import MinCostFlowRandomizedNearLinear.Program.SearchTree

/-!
# Lemma 5.6(b): facts about sorted lists of keys
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {V : Type*} {l : List (ℕ × V)} {k k' : ℕ} {v : V}

theorem isKeyed_nil : IsKeyed ([] : List (ℕ × V)) := List.Pairwise.nil

theorem mem_insert {a : ℕ × V} :
    a ∈ keyedInsert l k v ↔ a = (k, v) ∨ a ∈ l ∧ a.1 ≠ k := by
  simp only [keyedInsert, List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq]
  constructor
  · rintro (⟨h, h'⟩ | h | ⟨h, h'⟩)
    · exact .inr ⟨h, h'.ne⟩
    · exact .inl h
    · exact .inr ⟨h, h'.ne'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact .inr (.inl h)
    · rcases lt_or_gt_of_ne h' with h' | h'
      · exact .inl ⟨h, h'⟩
      · exact .inr (.inr ⟨h, h'⟩)

theorem mem_erase {a : ℕ × V} : a ∈ keyedErase l k ↔ a ∈ l ∧ a.1 ≠ k := by
  simp [keyedErase]

theorem isKeyed_erase (h : IsKeyed l) : IsKeyed (keyedErase l k) := h.filter _

theorem isKeyed_insert (h : IsKeyed l) : IsKeyed (keyedInsert l k v) := by
  unfold IsKeyed keyedInsert
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨fun a ha => ?_, h.filter _⟩, fun a ha b hb => ?_⟩
  · simpa using (List.mem_filter.1 ha).2
  · have h1 : a.1 < k := by simpa using (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · have h2 : k < b.1 := by simpa using (List.mem_filter.1 hb).2
      exact h1.trans h2

/-- A key has only one value. -/
theorem keyed_unique (h : IsKeyed l) {a b : ℕ × V} (ha : a ∈ l) (hb : b ∈ l) (hab : a.1 = b.1) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · rw [ha'] at hab
      exact absurd hab (h1 b hb').ne
    · rw [hb'] at hab
      exact absurd hab (h1 a ha').ne'
    · exact ih h2 ha' hb'

theorem find_eq_some (h : IsKeyed l) : keyedFind l k = some v ↔ (k, v) ∈ l := by
  unfold keyedFind
  constructor
  · intro h1
    obtain ⟨⟨a, b⟩, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
    have h3 := List.find?_some h2
    have h4 := List.mem_of_find?_eq_some h2
    simp only [beq_iff_eq] at h3
    rw [← h3]
    exact h4
  · intro h1
    cases h2 : l.find? fun a => a.1 == k with
    | none =>
      rw [List.find?_eq_none] at h2
      exact absurd (by simp) (h2 _ h1)
    | some a =>
      have h3 := List.find?_some h2
      have h4 := List.mem_of_find?_eq_some h2
      simp only [beq_iff_eq] at h3
      rw [keyed_unique h h4 h1 h3]
      rfl

theorem find_eq_none : keyedFind l k = none ↔ ∀ a ∈ l, a.1 ≠ k := by
  simp [keyedFind]

theorem find_insert_self (h : IsKeyed l) : keyedFind (keyedInsert l k v) k = some v :=
  (find_eq_some (isKeyed_insert h)).2 (mem_insert.2 (.inl rfl))

theorem find_insert_ne (h : IsKeyed l) (hk : k' ≠ k) :
    keyedFind (keyedInsert l k v) k' = keyedFind l k' := by
  cases h1 : keyedFind l k' with
  | none =>
    rw [find_eq_none] at h1 ⊢
    intro a ha
    rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
    · exact hk.symm
    · exact h1 a ha
  | some v' =>
    rw [find_eq_some h] at h1
    exact (find_eq_some (isKeyed_insert h)).2 (mem_insert.2 (.inr ⟨h1, hk⟩))

/-- The first key is the least one. -/
theorem head_le (h : IsKeyed l) {a : ℕ × V} (ha : l.head? = some a) {b : ℕ × V} (hb : b ∈ l) :
    a.1 ≤ b.1 := by
  cases l with
  | nil => cases ha
  | cons c l =>
    cases ha
    rcases List.mem_cons.1 hb with rfl | hb
    · exact le_rfl
    · exact ((List.pairwise_cons.1 h).1 b hb).le

/-- A sorted list with keys that have at most `m` digits. -/
def KeyOk (m : ℕ) (l : List (ℕ × V)) : Prop := IsKeyed l ∧ ∀ a ∈ l, a.1 < 2 ^ m

theorem KeyOk.keyBits_le {m : ℕ} (h : KeyOk m l) : keyBits l ≤ m + 1 := by
  have h1 : (l.map Prod.fst).Nodup := by
    have h2 : (l.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.2 h.1
    exact h2.imp fun h => h.ne
  have h2 : (l.map Prod.fst) ⊆ List.range (2 ^ m) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (h.2 a ha)
  have h3 := (List.subperm_of_subset h1 h2).length_le
  rw [List.length_map, List.length_range] at h3
  refine Nat.size_le.2 ?_
  rw [pow_succ]
  have := Nat.two_pow_pos m
  omega

theorem KeyOk.insert {m : ℕ} (h : KeyOk m l) (hk : k < 2 ^ m) : KeyOk m (keyedInsert l k v) := by
  refine ⟨isKeyed_insert h.1, fun a ha => ?_⟩
  rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
  · exact hk
  · exact h.2 a ha

theorem KeyOk.erase {m : ℕ} (h : KeyOk m l) : KeyOk m (keyedErase l k) :=
  ⟨isKeyed_erase h.1, fun a ha => h.2 a (mem_erase.1 ha).1⟩

theorem keyOk_nil (m : ℕ) : KeyOk m ([] : List (ℕ × V)) := ⟨isKeyed_nil, fun _ h => by cases h⟩

/-- The programs of `exists_searchTree`. -/
structure TreeOps (D : Layout (List (ℕ × V))) (B : Layout V) : Prop where
  nil : Computes .unit D (fun _ => []) (fun _ => True) (fun _ => 0) (fun _ => 0)
  find : Computes (D.prod .nat) B.option (fun x => keyedFind x.1 x.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) (fun x => keyBits x.1)
  insert : Computes (D.prod (.prod .nat B)) D (fun x => keyedInsert x.1 x.2.1 x.2.2)
    (fun x => IsKeyed x.1) (fun x => keyBits x.1) (fun x => keyBits x.1)
  erase : Computes (D.prod .nat) D (fun x => keyedErase x.1 x.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) (fun x => keyBits x.1)
  head : Computes D (Layout.prod .nat B).option List.head? IsKeyed keyBits keyBits

theorem exists_treeOps (B : Layout V) : ∃ D : Layout (List (ℕ × V)), TreeOps D B := by
  obtain ⟨D, h1, h2, h3, h4, h5, -⟩ := exists_searchTree B
  exact ⟨D, h1, h2, h3, h4, h5⟩

end CalcProgram

end MinCostFlowRandomizedNearLinear
