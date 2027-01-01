module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Bucket
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 5.3: the connected components

A graph search with a stack. An entry `(v, c)` of the stack says that `v` gets the label `c` if it has none.
At the start the stack has the entry `(v, v)` for every vertex `v`. When a vertex gets a label, its
neighbors are put on the stack with the same label. At the end two vertices have the same label exactly if
they lie in the same component.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

/-- The entries that are put on the stack `s.1` in one step, for the labels `s.2`. -/
def pushes (adj : List (List ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if (keyedFind s.2 (s.1.headD (0, 0)).1).isSome then []
  else (adj.getD (s.1.headD (0, 0)).1 []).map fun u => (u, (s.1.headD (0, 0)).2)

/-- One step of the search. -/
def searchStep (adj : List (List ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    List (ℕ × ℕ) × List (ℕ × ℕ) :=
  if decide (0 < s.1.length) then
    ((pushes adj s).reverse ++ s.1.tail,
      if (keyedFind s.2 (s.1.headD (0, 0)).1).isSome then s.2
      else keyedInsert s.2 (s.1.headD (0, 0)).1 (s.1.headD (0, 0)).2)
  else s

/-- The stack at the start. -/
def searchStart (n : ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (((List.range n).map fun v => (v, v)).reverse ++ [], [])

/-- The state after the search. The number of steps is the number of entries that the stack ever has. -/
def search (n : ℕ) (adj : List (List ℕ)) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (List.range n ++ adj.flatten).foldl (fun s _ => searchStep adj s) (searchStart n)

/-- The label of every vertex. -/
def labels (n : ℕ) (adj : List (List ℕ)) : List ℕ :=
  (List.range n).map fun v => (keyedFind (search n adj).2 v).getD 0

/-! ## The number of steps -/

/-- The number of entries that the vertices without labels still put on the stack. -/
def future (n : ℕ) (adj : List (List ℕ)) (M : List (ℕ × ℕ)) : ℕ :=
  ∑ v ∈ Finset.range n, if (keyedFind M v).isSome then 0 else (adj.getD v []).length

theorem future_step (n : ℕ) (adj : List (List ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ))
    (h : ∀ a ∈ s.1, a.1 < n) (h0 : 0 < s.1.length) :
    future n adj (searchStep adj s).2 + (pushes adj s).length = future n adj s.2 := by
  obtain ⟨t, M⟩ := s
  cases t with
  | nil => simp at h0
  | cons a t =>
    obtain ⟨v, c⟩ := a
    have hv : v ∈ Finset.range n := Finset.mem_range.2 (h (v, c) (by simp))
    by_cases hf : (keyedFind M v).isSome
    · simp [searchStep, pushes, hf]
    · have e1 : (searchStep adj ((v, c) :: t, M)).2 = keyedInsert M v c := by
        simp [searchStep, hf]
      have e2 : (pushes adj ((v, c) :: t, M)).length = (adj.getD v []).length := by
        simp [pushes, hf]
      rw [e1, e2]
      unfold future
      rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hv]
      have e3 : ∀ u ∈ (Finset.range n).erase v,
          (if (keyedFind (keyedInsert M v c) u).isSome then 0 else (adj.getD u []).length) =
            if (keyedFind M u).isSome then 0 else (adj.getD u []).length := fun u hu => by
        rw [find_insert, ite_eq_right (Finset.ne_of_mem_erase hu)]
      rw [Finset.sum_congr rfl e3, find_insert]
      simp [hf]
      omega

theorem length_step (adj : List (List ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (h0 : 0 < s.1.length) :
    (searchStep adj s).1.length + 1 = s.1.length + (pushes adj s).length := by
  simp [searchStep, h0]
  omega

theorem future_nil (n : ℕ) (adj : List (List ℕ)) (h : adj.length = n) :
    future n adj [] = adj.flatten.length := by
  subst h
  have e : adj.map List.length = List.ofFn fun i : Fin adj.length => (adj.getD i []).length := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD]
  rw [List.length_flatten, e, List.sum_ofFn, future, Finset.sum_range]
  rfl

/-! ## The labels -/

/-- What holds after every step. The relation `R` is that two vertices lie in the same component. The stack
starts with the entries `front`, which all have the label `c`. Every neighbor without label of a vertex with
label is among them. -/
structure SearchInv (n : ℕ) (adj : List (List ℕ)) (R : ℕ → ℕ → Prop)
    (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (c : ℕ) (front roots : List (ℕ × ℕ)) : Prop where
  stack : s.1 = front ++ roots
  front_label : ∀ a ∈ front, a.2 = c
  roots_eq : ∀ a ∈ roots, a.1 = a.2
  entry : ∀ a ∈ s.1, a.1 < n ∧ a.2 < n ∧ R a.2 a.1
  label : ∀ v l, keyedFind s.2 v = some l → l < n ∧ R l v
  start : ∀ v < n, keyedFind s.2 v = none → (v, v) ∈ roots
  neighbor : ∀ v l, keyedFind s.2 v = some l → ∀ u ∈ adj.getD v [],
    keyedFind s.2 u = some l ∨ keyedFind s.2 u = none ∧ (u, c) ∈ front ∧ l = c

section Correct

variable {n : ℕ} {adj : List (List ℕ)} {R : ℕ → ℕ → Prop}
  (hlt : ∀ v, ∀ u ∈ adj.getD v [], u < n) (hsymm : ∀ v, ∀ u ∈ adj.getD v [], v ∈ adj.getD u [])
  (hR : Equivalence R) (hadj : ∀ v, ∀ u ∈ adj.getD v [], R v u)

include hlt hsymm hR hadj

theorem inv_step {s : List (ℕ × ℕ) × List (ℕ × ℕ)}
    (h : ∃ c front roots, SearchInv n adj R s c front roots) :
    ∃ c front roots, SearchInv n adj R (searchStep adj s) c front roots := by
  obtain ⟨c, front, roots, h⟩ := h
  obtain ⟨t, M⟩ := s
  cases t with
  | nil => exact ⟨c, front, roots, by simpa [searchStep] using h⟩
  | cons a t =>
    obtain ⟨v, l⟩ := a
    obtain ⟨hvn, hln, hlv⟩ := h.entry (v, l) (by simp)
    -- after the first entry is removed, the label `l` belongs to the front
    obtain ⟨front', roots', ht, hf', hr', hs', hn'⟩ : ∃ front' roots', t = front' ++ roots' ∧
        (∀ a ∈ front', a.2 = l) ∧ (∀ a ∈ roots', a.1 = a.2) ∧
        (∀ u < n, u ≠ v → keyedFind M u = none → (u, u) ∈ roots') ∧
        ∀ v' l', keyedFind M v' = some l' → ∀ u ∈ adj.getD v' [], keyedFind M u = some l' ∨
          keyedFind M u = none ∧ (u = v ∨ (u, l) ∈ front') ∧ l' = l := by
      cases front with
      | nil =>
        obtain rfl : (v, l) :: t = roots := h.stack
        refine ⟨[], t, rfl, by simp, fun a ha => h.roots_eq a (by simp [ha]), fun u hu huv hm => ?_,
          fun v' l' h1 u hu => ?_⟩
        · rcases List.mem_cons.1 (h.start u hu hm) with h1 | h1
          · exact absurd (congrArg Prod.fst h1) huv
          · exact h1
        · rcases h.neighbor v' l' h1 u hu with h2 | ⟨-, h2, -⟩
          · exact .inl h2
          · cases h2
      | cons b front =>
        obtain ⟨rfl, ht⟩ : (v, l) = b ∧ t = front ++ roots := by simpa using h.stack
        obtain rfl : l = c := h.front_label (v, l) (by simp)
        refine ⟨front, roots, ht, fun a ha => h.front_label a (by simp [ha]), h.roots_eq,
          fun u hu _ hm => h.start u hu hm, fun v' l' h1 u hu => ?_⟩
        rcases h.neighbor v' l' h1 u hu with h2 | ⟨h2, h3, h4⟩
        · exact .inl h2
        · refine .inr ⟨h2, ?_, h4⟩
          rcases List.mem_cons.1 h3 with h5 | h5
          · exact .inl (congrArg Prod.fst h5)
          · exact .inr h5
    have he : ∀ a ∈ t, a.1 < n ∧ a.2 < n ∧ R a.2 a.1 := fun a ha => h.entry a (by simp [ha])
    by_cases hm : (keyedFind M v).isSome
    · have e : searchStep adj ((v, l) :: t, M) = (t, M) := by simp [searchStep, pushes, hm]
      rw [e]
      obtain ⟨l₀, hl₀⟩ := Option.isSome_iff_exists.1 hm
      refine ⟨l, front', roots', ht, hf', hr', he, h.label, fun u hu hu' => ?_, fun v' l' h1 u hu => ?_⟩
      · refine hs' u hu ?_ hu'
        rintro rfl
        rw [hl₀] at hu'
        cases hu'
      · rcases hn' v' l' h1 u hu with h2 | ⟨h2, h3 | h3, h4⟩
        · exact .inl h2
        · subst h3
          rw [hl₀] at h2
          cases h2
        · exact .inr ⟨h2, h3, h4⟩
    · have hm' : keyedFind M v = none := by simpa using hm
      have e : searchStep adj ((v, l) :: t, M) =
          (((adj.getD v []).map fun u => (u, l)).reverse ++ t, keyedInsert M v l) := by
        simp [searchStep, pushes, hm']
      rw [e]
      refine ⟨l, ((adj.getD v []).map fun u => (u, l)).reverse ++ front', roots', ?_, ?_, hr', ?_, ?_, ?_,
        ?_⟩
      · rw [ht, List.append_assoc]
      · intro a ha
        rcases List.mem_append.1 ha with h1 | h1
        · obtain ⟨u, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h1)
          rfl
        · exact hf' a h1
      · intro a ha
        rcases List.mem_append.1 ha with h1 | h1
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h1)
          exact ⟨hlt v u hu, hln, hR.trans hlv (hadj v u hu)⟩
        · exact he a h1
      · intro u l' hu
        dsimp only at hu
        rw [find_insert] at hu
        split_ifs at hu with huv
        · obtain rfl : l = l' := by simpa using hu
          exact ⟨hln, huv ▸ hlv⟩
        · exact h.label u l' hu
      · intro u hu hu'
        dsimp only at hu'
        rw [find_insert] at hu'
        split_ifs at hu' with huv
        exact hs' u hu huv hu'
      · intro v' l' h1 u hu
        dsimp only at h1 ⊢
        rw [find_insert] at h1 ⊢
        split_ifs at h1 with hv'
        · -- the vertex with the new label
          obtain rfl : l = l' := by simpa using h1
          subst hv'
          split_ifs with huv
          · exact .inl rfl
          · cases hu' : keyedFind M u with
            | none => exact .inr ⟨rfl, List.mem_append_left _
                (List.mem_reverse.2 (List.mem_map.2 ⟨u, hu, rfl⟩)), rfl⟩
            | some l₁ =>
              rcases hn' u l₁ hu' v' (hsymm v' u hu) with h2 | ⟨-, -, h2⟩
              · rw [hm'] at h2
                cases h2
              · exact .inl (by rw [h2])
        · split_ifs with huv
          · subst huv
            rcases hn' v' l' h1 u hu with h2 | ⟨-, -, h2⟩
            · rw [hm'] at h2
              cases h2
            · exact .inl (by rw [h2])
          · rcases hn' v' l' h1 u hu with h2 | ⟨h2, h3 | h3, h4⟩
            · exact .inl h2
            · exact absurd h3 huv
            · exact .inr ⟨h2, List.mem_append_right _ h3, h4⟩

omit hlt hsymm hadj in
theorem inv_start : ∃ c front roots, SearchInv n adj R (searchStart n) c front roots := by
  refine ⟨0, [], (searchStart n).1, rfl, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, -, rfl⟩ : ∃ v, v < n ∧ (v, v) = a := by simpa [searchStart] using ha
    rfl
  · intro a ha
    obtain ⟨v, hv, rfl⟩ : ∃ v, v < n ∧ (v, v) = a := by simpa [searchStart] using ha
    exact ⟨hv, hv, hR.refl v⟩
  · intro v l h
    simp [searchStart, keyedFind] at h
  · intro v hv _
    simpa [searchStart] using hv
  · intro v l h
    simp [searchStart, keyedFind] at h

/-- After the search the stack is empty. -/
theorem inv_search (hn : adj.length = n) :
    (search n adj).1 = [] ∧ ∃ c front roots, SearchInv n adj R (search n adj) c front roots := by
  have h : ∀ (l : List ℕ) (s : List (ℕ × ℕ) × List (ℕ × ℕ)),
      (∃ c front roots, SearchInv n adj R s c front roots) → s.1.length + future n adj s.2 ≤ l.length →
      (l.foldl (fun s _ => searchStep adj s) s).1 = [] ∧ ∃ c front roots,
        SearchInv n adj R (l.foldl (fun s _ => searchStep adj s) s) c front roots := by
    intro l
    induction l with
    | nil =>
      intro s hs hl
      have hl : s.1.length + future n adj s.2 ≤ 0 := hl
      exact ⟨List.eq_nil_of_length_eq_zero (l := s.1) (by omega), hs⟩
    | cons x l ih =>
      intro s hs hl
      refine ih _ (inv_step hlt hsymm hR hadj hs) ?_
      change (searchStep adj s).1.length + future n adj (searchStep adj s).2 ≤ l.length
      by_cases h0 : 0 < s.1.length
      · obtain ⟨c, front, roots, h⟩ := hs
        have h1 := future_step n adj s (fun a ha => (h.entry a ha).1) h0
        have h2 := length_step adj s h0
        rw [List.length_cons] at hl
        omega
      · have e : searchStep adj s = s := by simp [searchStep, h0]
        have h1 : s.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain ⟨c, front, roots, h⟩ := hs
        have h2 : future n adj s.2 = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          cases hm : keyedFind s.2 v with
          | some l => rfl
          | none =>
            have h3 := h.start v (Finset.mem_range.1 hv) hm
            have h4 := h.stack
            rw [h1] at h4
            have h5 : roots = [] := (List.append_eq_nil_iff.1 h4.symm).2
            rw [h5] at h3
            cases h3
        rw [e, h1, h2]
        exact Nat.zero_le _
  refine h _ _ (inv_start hR) ?_
  change (searchStart n).1.length + future n adj [] ≤ _
  rw [future_nil n adj hn]
  simp [searchStart]

/-- A label is a vertex of the same component, and neighbors have the same label. -/
theorem labels_spec (hn : adj.length = n) {v : ℕ} (hv : v < n) :
    (labels n adj).getD v 0 < n ∧ R ((labels n adj).getD v 0) v ∧
      ∀ u ∈ adj.getD v [], (labels n adj).getD u 0 = (labels n adj).getD v 0 := by
  obtain ⟨h1, c, front, roots, h⟩ := inv_search hlt hsymm hR hadj hn
  have e : ∀ u < n, (labels n adj).getD u 0 = (keyedFind (search n adj).2 u).getD 0 := fun u hu => by
    simp [labels, List.getD_eq_getElem?_getD, hu]
  have h2 := h.stack
  rw [h1] at h2
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h2.symm
  obtain ⟨l, hl⟩ : ∃ l, keyedFind (search n adj).2 v = some l := by
    cases hm : keyedFind (search n adj).2 v with
    | some l => exact ⟨l, rfl⟩
    | none => exact absurd (h.start v hv hm) (by simp)
  rw [e v hv, hl]
  refine ⟨(h.label v l hl).1, (h.label v l hl).2, fun u hu => ?_⟩
  rw [e u (hlt v u hu)]
  rcases h.neighbor v l hl u hu with h3 | ⟨-, h3, -⟩
  · rw [h3]
  · cases h3

end Correct

end TestProgram

end MinCostFlowRandomizedNearLinear
