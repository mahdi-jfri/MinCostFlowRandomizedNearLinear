module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeRulesOfPrograms

/-!
# Helpers for Lemma 8.29: sorted lists with keys

Facts about the lists that a search tree stores. In the proof of Lemma 8.29 the paper uses bucket sort where
we use search trees.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

variable {V : Type*}

/-! ## Sorted lists with keys -/

theorem find_filter {l : List (ℕ × V)} {p : ℕ × V → Bool} {k : ℕ} (h : ∀ a, a.1 = k → p a = true) :
    (l.filter p).find? (fun a => a.1 == k) = l.find? fun a => a.1 == k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 = k
    · simp [h a ha, ha]
    · have hk : (a.1 == k) = false := by simpa using ha
      by_cases hp : p a = true
      · simp [hp, hk, ih]
      · simp [hp, hk, ih]

theorem find_filter_none {l : List (ℕ × V)} {p : ℕ × V → Bool} {k : ℕ} (h : ∀ a, a.1 = k → p a = false) :
    (l.filter p).find? (fun a => a.1 == k) = none := by
  rw [List.find?_eq_none]
  intro a ha hk
  have := (List.mem_filter.mp ha).2
  rw [h a (by simpa using hk)] at this
  exact absurd this (by simp)

theorem keyedFind_insert (l : List (ℕ × V)) (k k' : ℕ) (v : V) :
    keyedFind (keyedInsert l k v) k' = if k' = k then some v else keyedFind l k' := by
  unfold keyedFind keyedInsert
  rw [List.find?_append]
  rcases lt_trichotomy k' k with h | rfl | h
  · rw [find_filter (by rintro a rfl; simpa using h), ite_eq_right h.ne, List.find?_cons_of_neg
      (by simpa using h.ne'), find_filter_none (by rintro a rfl; simpa using h.le)]
    simp
  · rw [find_filter_none (by rintro a rfl; simp)]
    simp
  · rw [find_filter_none (by rintro a rfl; simpa using h.le), ite_eq_right h.ne', List.find?_cons_of_neg
      (by simpa using h.ne), find_filter (by rintro a rfl; simpa using h)]
    simp

theorem isKeyed_insert {l : List (ℕ × V)} (h : IsKeyed l) (k : ℕ) (v : V) :
    IsKeyed (keyedInsert l k v) := by
  unfold IsKeyed keyedInsert
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨fun a ha => by simpa using (List.mem_filter.mp ha).2, h.filter _⟩, ?_⟩
  intro a ha b hb
  have h1 : a.1 < k := by simpa using (List.mem_filter.mp ha).2
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h1
  · have h2 : k < b.1 := by simpa using (List.mem_filter.mp hb).2
    exact h1.trans h2

theorem length_insert (l : List (ℕ × V)) (k : ℕ) (v : V) :
    (keyedInsert l k v).length ≤ l.length + 1 := by
  have h : (l.filter fun a => decide (a.1 < k)).length + (l.filter fun a => decide (k < a.1)).length ≤
      l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rcases lt_trichotomy a.1 k with h | h | h
      · simp only [List.filter_cons, h, not_lt.mpr h.le, decide_true, decide_false, ite_true,
          List.length_cons]
        simp only [Bool.false_eq_true, ite_false]
        omega
      · simp only [List.filter_cons, h, lt_irrefl, decide_false, Bool.false_eq_true, ite_false,
          List.length_cons]
        omega
      · simp only [List.filter_cons, h, not_lt.mpr h.le, decide_true, decide_false, ite_true,
          List.length_cons, Bool.false_eq_true, ite_false]
        omega
  simp only [keyedInsert, List.length_append, List.length_cons]
  omega

theorem mem_keys_insert (l : List (ℕ × V)) (k k' : ℕ) (v : V) :
    k' ∈ (keyedInsert l k v).map Prod.fst ↔ k' = k ∨ k' ∈ l.map Prod.fst := by
  simp only [keyedInsert, List.map_append, List.map_cons, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨a, ⟨h, -⟩, rfl⟩ | rfl | ⟨a, ⟨h, -⟩, rfl⟩)
    · exact .inr ⟨a, h, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨a, h, rfl⟩
  · rintro (rfl | ⟨a, h, rfl⟩)
    · exact .inr (.inl rfl)
    · rcases lt_trichotomy a.1 k with h' | h' | h'
      · exact .inl ⟨a, ⟨h, h'⟩, rfl⟩
      · exact .inr (.inl h')
      · exact .inr (.inr ⟨a, ⟨h, h'⟩, rfl⟩)

/-- The part of `0, …, n - 1` before the entry `y`. -/
theorem range_split {n y : ℕ} {l₁ l₂ : List ℕ} (h : List.range n = l₁ ++ y :: l₂) :
    l₁ = List.range y ∧ y < n := by
  have hlen := congrArg List.length h
  simp only [List.length_range, List.length_append, List.length_cons] at hlen
  have hy : l₁.length = y := by
    have := congrArg (fun l => l[l₁.length]?) h
    simp only [List.getElem?_range (show l₁.length < n by omega)] at this
    simpa using this
  refine ⟨?_, by omega⟩
  have := congrArg (List.take l₁.length) h
  rw [List.take_left, List.take_range, Nat.min_eq_left (by omega), hy] at this
  exact this.symm

/-- The program that makes an empty search tree, for any input. -/
theorem emptyTree {X : Type*} {A : Layout X} {D : Layout (List (ℕ × V))} {dom : X → Prop} {size T : X → ℕ}
    (h : Computes .unit D (fun _ => []) (fun _ => True) (fun _ => 0) fun _ => 0) :
    Computes A D (fun _ => []) dom size T :=
  app (F := fun _ => ()) 0 h (ofFast (Computes.const (B := .unit) () Fin.elim0 (fun _ => trivial) _ _))
    (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

end TreeProgram

end MinCostFlowRandomizedNearLinear
