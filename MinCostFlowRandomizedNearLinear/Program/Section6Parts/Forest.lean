module

public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.Merge

/-!
# The program for the column trees: what stays true during the steps

`tau n` is the node with the number `n`: its column and its subtree. The program does not store it. The
structure `Inv` says what the heap and the finished entries know about these nodes.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace ColumnTrees

open RowTree Relation

variable {D C : ℕ}

/-- The row of a leaf. -/
def rowOf : RowTree (Fin D) → Option ℕ
  | leaf i => some i
  | node _ _ => none

/-- Column `j` of the matrix. -/
def colOf (A : Matrix (Fin D) (Fin C) ℝ) (j : Fin C) : Fin D → ℝ := fun i => A i j

/-- One leaf for each nonzero entry of column `j`. -/
noncomputable def start (A : Matrix (Fin D) (Fin C) ℝ) (j : Fin C) : Multiset (RowTree (Fin D)) :=
  (Finset.univ.filter fun i => colOf A j i ≠ 0).val.map leaf

/-- The nodes without a parent in column `j`. -/
def forest (tau : ℕ → Fin C × RowTree (Fin D)) (j : Fin C) (H : List (ℕ × Item)) :
    Multiset (RowTree (Fin D)) :=
  ((H.filter fun a => a.2.1 = (j : ℕ)).map fun a => (tau a.2.2.2.1).2 : List (RowTree (Fin D)))

/-- The heap entry `a` describes its node. -/
structure ItemOk (h : ℕ) (A : Matrix (Fin D) (Fin C) ℝ) (tau : ℕ → Fin C × RowTree (Fin D)) (c : ℕ)
    (a : Item) : Prop where
  num : a.2.2.1 < c
  col : a.1 = ((tau a.2.2.1).1 : ℕ)
  mass : (a.2.1 : ℝ) = (tau a.2.2.1).2.mass (colOf A (tau a.2.2.1).1) * 2 ^ (128 * h)
  row : a.2.2.2 = rowOf (tau a.2.2.1).2

/-- The finished entry `r` describes the node `n`. -/
structure RecOk (A : Matrix (Fin D) (Fin C) ℝ) (tau : ℕ → Fin C × RowTree (Fin D)) (c : ℕ)
    (n : ℕ) (r : Rec) : Prop where
  num : n < c
  col : r.1 = ((tau n).1 : ℕ)
  row : r.2.2.1 = rowOf (tau n).2
  expo : up √((tau n).2.mass (colOf A (tau n).1)) = (2 ^ r.2.2.2)⁻¹
  par : ∀ p, r.2.1 = some p → p < c ∧ n < p ∧ (tau p).1 = (tau n).1 ∧ (tau p).2.IsParent (tau n).2

/-- Column `j` is not finished, or it has the tree `T`. -/
def ColOk (A : Matrix (Fin D) (Fin C) ℝ) (tau : ℕ → Fin C × RowTree (Fin D)) (H : List (ℕ × Item))
    (O : List (ℕ × Rec)) (j : Fin C) : Prop :=
  (ReflTransGen (MergeStep (colOf A j)) (start A j) (forest tau j H) ∧
    ∀ a ∈ O, a.2.1 = (j : ℕ) → a.2.2.1 ≠ none) ∨
  ∃ T, ReflTransGen (MergeStep (colOf A j)) (start A j) {T} ∧ (∀ a ∈ H, a.2.1 ≠ (j : ℕ)) ∧
    (∃ a ∈ O, tau a.1 = (j, T)) ∧ ∀ a ∈ O, a.2.1 = (j : ℕ) → a.2.2.1 = none → (tau a.1).2 = T

/-- What stays true. -/
structure Inv (h : ℕ) (A : Matrix (Fin D) (Fin C) ℝ) (tau : ℕ → Fin C × RowTree (Fin D)) (s : State) :
    Prop where
  keyedH : IsKeyed s.1
  keyedO : IsKeyed s.2.1
  count : s.2.1.length + s.1.length = s.2.2
  key : ∀ a ∈ s.1, a.1 = key h a.2
  item : ∀ a ∈ s.1, ItemOk h A tau s.2.2 a.2
  rcd : ∀ a ∈ s.2.1, RecOk A tau s.2.2 a.1 a.2
  disj : ∀ a ∈ s.1, ∀ b ∈ s.2.1, b.1 ≠ a.2.2.2.1
  inj : ∀ n < s.2.2, ∀ n' < s.2.2, tau n = tau n' → n = n'
  kids : ∀ n < s.2.2, ∀ a b, (tau n).2 = node a b →
    (∃ r ∈ s.2.1, r.2.2.1 = some n ∧ tau r.1 = ((tau n).1, a)) ∧
    ∃ r ∈ s.2.1, r.2.2.1 = some n ∧ tau r.1 = ((tau n).1, b)
  cols : ∀ j, ColOk A tau s.1 s.2.1 j

/-! ## Nodes of a column during the process -/

section Reach

variable {A : Matrix (Fin D) (Fin C) ℝ} {j : Fin C} {s : Multiset (RowTree (Fin D))}

theorem reach_inv (hs : ReflTransGen (MergeStep (colOf A j)) (start A j) s) :
    Lemma6_3.Inv (colOf A j) s := by
  induction hs with
  | refl => exact Lemma6_3.inv_start _
  | tail _ h ih => exact Lemma6_3.inv_step ih h

/-- The mass of a node is positive. -/
theorem mass_pos (hs : ReflTransGen (MergeStep (colOf A j)) (start A j) s) {t : RowTree (Fin D)}
    (ht : t ∈ s) : 0 < t.mass (colOf A j) := by
  obtain ⟨i, hi⟩ := Lemma6_3.rows_nonempty t
  have h1 : i ∈ (Finset.univ.filter fun i => colOf A j i ≠ 0).val := by
    rw [← (reach_inv hs).leaves_eq]
    exact Multiset.mem_of_le (Multiset.single_le_sum (fun _ _ => Multiset.zero_le _) _
      (Multiset.mem_map_of_mem _ ht)) (Lemma6_3.mem_rows.1 hi)
  have h2 : colOf A j i ≠ 0 := by
    rw [Finset.mem_val, Finset.mem_filter] at h1
    exact h1.2
  exact lt_of_lt_of_le (by positivity) (Lemma6_3.sq_le_mass _ hi)

/-- Two nodes without a parent have no common leaf. -/
theorem disjoint_rows {a b : RowTree (Fin D)} {r : Multiset (RowTree (Fin D))}
    (hs : ReflTransGen (MergeStep (colOf A j)) (start A j) (a ::ₘ b ::ₘ r)) :
    Disjoint a.rows b.rows := by
  refine Lemma6_3.rows_disjoint ?_
  have h1 := (reach_inv hs).leaves_eq
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc] at h1
  have h2 : (Lemma6_3.leaves a + Lemma6_3.leaves b + (r.map Lemma6_3.leaves).sum).Nodup := by
    rw [h1]
    exact Finset.nodup _
  exact Multiset.nodup_of_le (Multiset.le_add_right _ _) h2

theorem reach_zero (hs : ReflTransGen (MergeStep (colOf A j)) (start A j) 0) : start A j = 0 := by
  rcases ReflTransGen.cases_tail hs with h | ⟨s', -, a, b, r, -, h, -⟩
  · exact h.symm
  · exact absurd h.symm (Multiset.cons_ne_zero)

theorem not_reach_of_zero (h0 : start A j = 0) {T : RowTree (Fin D)} :
    ¬ReflTransGen (MergeStep (colOf A j)) (start A j) {T} := by
  intro hs
  rw [h0] at hs
  rcases ReflTransGen.cases_head hs with h | ⟨s', ⟨a, b, r, h, -⟩, -⟩
  · exact Multiset.singleton_ne_zero T h.symm
  · exact Multiset.cons_ne_zero h.symm

/-- The columns have absolute sums at most `2^-16`, so all masses are less than one. -/
theorem mass_lt_one (hA : ∀ j, ∑ i, |A i j| ≤ (2 ^ 16)⁻¹) (j : Fin C) (t : RowTree (Fin D)) :
    t.mass (colOf A j) < 1 := by
  have h1 : t.mass (colOf A j) ≤ ∑ i, |A i j| := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      sq_nonneg _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h2 : |A i j| ≤ 1 := ((Finset.single_le_sum (f := fun i => |A i j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hA j)).trans (by norm_num)
    change A i j ^ 2 ≤ _
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_left (abs_nonneg _) h2
  exact (h1.trans (hA j)).trans_lt (by norm_num)

end Reach

/-! ## The heap -/

theorem forest_cons_of_eq (tau : ℕ → Fin C × RowTree (Fin D)) {j : Fin C} {p : ℕ × Item}
    (H : List (ℕ × Item)) (h : p.2.1 = (j : ℕ)) :
    forest tau j (p :: H) = (tau p.2.2.2.1).2 ::ₘ forest tau j H := by
  unfold forest
  rw [List.filter_cons_of_pos (by simpa using h)]
  rfl

theorem forest_cons_of_ne (tau : ℕ → Fin C × RowTree (Fin D)) {j : Fin C} {p : ℕ × Item}
    (H : List (ℕ × Item)) (h : p.2.1 ≠ (j : ℕ)) : forest tau j (p :: H) = forest tau j H := by
  unfold forest
  rw [List.filter_cons_of_neg (by simpa using h)]

theorem forest_perm (tau : ℕ → Fin C × RowTree (Fin D)) (j : Fin C) {H H' : List (ℕ × Item)}
    (h : H.Perm H') : forest tau j H = forest tau j H' :=
  Multiset.coe_eq_coe.2 ((h.filter _).map _)

theorem forest_congr {tau tau' : ℕ → Fin C × RowTree (Fin D)} (j : Fin C) {H : List (ℕ × Item)}
    (h : ∀ a ∈ H, tau' a.2.2.2.1 = tau a.2.2.2.1) : forest tau' j H = forest tau j H := by
  unfold forest
  congr 1
  exact List.map_congr_left fun a ha => by rw [h a (List.mem_filter.1 ha).1]

theorem mem_forest {tau : ℕ → Fin C × RowTree (Fin D)} {j : Fin C} {H : List (ℕ × Item)}
    {t : RowTree (Fin D)} : t ∈ forest tau j H ↔ ∃ a ∈ H, a.2.1 = (j : ℕ) ∧ (tau a.2.2.2.1).2 = t := by
  unfold forest
  simp only [Multiset.mem_coe, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

theorem forest_nil {tau : ℕ → Fin C × RowTree (Fin D)} {j : Fin C} {H : List (ℕ × Item)}
    (h : ∀ a ∈ H, a.2.1 ≠ (j : ℕ)) : forest tau j H = 0 :=
  Multiset.eq_zero_of_forall_notMem fun t ht => by
    obtain ⟨a, ha, h1, -⟩ := mem_forest.1 ht
    exact h a ha h1

section Mono

variable {h : ℕ} {A : Matrix (Fin D) (Fin C) ℝ} {tau tau' : ℕ → Fin C × RowTree (Fin D)} {c c' : ℕ}

theorem ItemOk.mono {a : Item} (ha : ItemOk h A tau c a) (hc : c ≤ c')
    (ht : ∀ n < c, tau' n = tau n) : ItemOk h A tau' c' a := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  have e := ht _ h1
  exact ⟨h1.trans_le hc, by rw [e]; exact h2, by rw [e]; exact h3, by rw [e]; exact h4⟩

theorem RecOk.mono {n : ℕ} {r : Rec} (hr : RecOk A tau c n r) (hc : c ≤ c')
    (ht : ∀ n < c, tau' n = tau n) : RecOk A tau' c' n r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have e := ht _ h1
  refine ⟨h1.trans_le hc, by rw [e]; exact h2, by rw [e]; exact h3, by rw [e]; exact h4, ?_⟩
  intro p hp
  obtain ⟨g1, g2, g3⟩ := h5 p hp
  rw [e, ht p g1]
  exact ⟨g1.trans_le hc, g2, g3⟩

end Mono

/-! ## Facts about a state -/

section Facts

variable {h : ℕ} {A : Matrix (Fin D) (Fin C) ℝ} {tau : ℕ → Fin C × RowTree (Fin D)} {s : State}

/-- The column of a node in the heap is not finished. -/
theorem Inv.live (hs : Inv h A tau s) {a : ℕ × Item} (ha : a ∈ s.1) {j : Fin C}
    (hj : a.2.1 = (j : ℕ)) :
    ReflTransGen (MergeStep (colOf A j)) (start A j) (forest tau j s.1) ∧
      ∀ a ∈ s.2.1, a.2.1 = (j : ℕ) → a.2.2.1 ≠ none := by
  rcases hs.cols j with h1 | ⟨T, -, h1, -⟩
  · exact h1
  · exact absurd hj (h1 a ha)

theorem Inv.item_col (hs : Inv h A tau s) {a : ℕ × Item} (ha : a ∈ s.1) {j : Fin C}
    (hj : a.2.1 = (j : ℕ)) : (tau a.2.2.2.1).1 = j :=
  Fin.ext ((hs.item a ha).col.symm.trans hj)

theorem Inv.item_pos (hs : Inv h A tau s) {a : ℕ × Item} (ha : a ∈ s.1) : 0 < a.2.2.1 := by
  have h1 := hs.item a ha
  have h2 := mass_pos (hs.live ha h1.col).1 (mem_forest.2 ⟨a, ha, h1.col, rfl⟩)
  have h3 : (0 : ℝ) < a.2.2.1 := by rw [h1.mass]; positivity
  exact_mod_cast h3

theorem ItemOk.lt {c : ℕ} (hA : ∀ j, ∑ i, |A i j| ≤ (2 ^ 16)⁻¹) {a : Item}
    (ha : ItemOk h A tau c a) : a.2.1 < 2 ^ (128 * h) := by
  have h1 : (a.2.1 : ℝ) < 2 ^ (128 * h) := by
    rw [ha.mass]
    exact mul_lt_of_lt_one_left (by positivity) (mass_lt_one hA _ _)
  exact_mod_cast h1

theorem ItemOk.small {c : ℕ} (hA : ∀ j, ∑ i, |A i j| ≤ (2 ^ 16)⁻¹) (hc : c ≤ 2 ^ (4 * h)) {a : Item}
    (ha : ItemOk h A tau c a) : Small h a :=
  ⟨ha.lt hA, ha.num.trans_le hc⟩

/-- The entry of the output for a node in the heap. -/
theorem Inv.recOk (hA : ∀ j, ∑ i, |A i j| ≤ (2 ^ 16)⁻¹) (hs : Inv h A tau s) {a : ℕ × Item}
    (ha : a ∈ s.1) (par : Option ℕ) (hpar : ∀ p, par = some p → p < s.2.2 ∧ a.2.2.2.1 < p ∧
      (tau p).1 = (tau a.2.2.2.1).1 ∧ (tau p).2.IsParent (tau a.2.2.2.1).2) :
    RecOk A tau s.2.2 a.2.2.2.1 (record h a.2 par) := by
  have h1 := hs.item a ha
  exact ⟨h1.num, h1.col, h1.row, up_sqrt_eq (hs.item_pos ha) (h1.lt hA) h1.mass, hpar⟩

end Facts

/-! ## The two kinds of steps -/

theorem step_merge {h : ℕ} {p q : ℕ × Item} {T : List (ℕ × Item)} {O : List (ℕ × Rec)} {c : ℕ}
    (hk : IsKeyed (p :: q :: T)) (hc : q.2.1 = p.2.1) :
    step h (p :: q :: T, O, c) =
      (keyedInsert T (key h (p.2.1, p.2.2.1 + q.2.2.1, c, none)) (p.2.1, p.2.2.1 + q.2.2.1, c, none),
        keyedInsert (keyedInsert O p.2.2.2.1 (record h p.2 (some c))) q.2.2.2.1
          (record h q.2 (some c)), c + 1) := by
  have h1 : rest (p :: q :: T) = q :: T := keyedErase_cons hk
  have h2 : rest (q :: T) = T := keyedErase_cons (keyed_tail hk)
  have h3 : top (p :: q :: T) = p := rfl
  have h4 : top (q :: T) = q := rfl
  have h5 : same (p :: q :: T) = true := by
    unfold same
    rw [h1, h3, h4]
    simpa using hc
  simp only [step, h5, ite_true, mergeTop, parent, h1, h2, h3, h4]

theorem step_pop {h : ℕ} {p : ℕ × Item} {T : List (ℕ × Item)} {O : List (ℕ × Rec)} {c : ℕ}
    (hk : IsKeyed (p :: T)) (hc : ∀ q ∈ T.head?, q.2.1 ≠ p.2.1) :
    step h (p :: T, O, c) = (T, keyedInsert O p.2.2.2.1 (record h p.2 none), c) := by
  have h1 : rest (p :: T) = T := keyedErase_cons hk
  have h3 : top (p :: T) = p := rfl
  have h5 : same (p :: T) = false := by
    unfold same
    rw [h1, h3]
    cases T with
    | nil => rfl
    | cons q T => exact decide_eq_false (hc q rfl)
  simp only [step, h5, popRoot, h1, h3]
  rfl

section Steps

variable {h : ℕ} {A : Matrix (Fin D) (Fin C) ℝ} {tau : ℕ → Fin C × RowTree (Fin D)}
  {p : ℕ × Item} {T : List (ℕ × Item)} {O : List (ℕ × Rec)} {c : ℕ}

/-- Two entries of the heap with the same number are the same. -/
theorem Inv.num_ne (hs : Inv h A tau (p :: T, O, c)) : ∀ a ∈ T, a.2.2.2.1 ≠ p.2.2.2.1 := by
  intro a ha he
  have hp := List.mem_cons_self (a := p) (l := T)
  have ha' : a ∈ p :: T := List.mem_cons_of_mem p ha
  have h1 := hs.item a ha'
  have h2 := hs.item p hp
  have e1 : a.2.1 = p.2.1 := by rw [h1.col, h2.col, he]
  have e2 : a.2.2.1 = p.2.2.1 := by
    have : (a.2.2.1 : ℝ) = p.2.2.1 := by rw [h1.mass, h2.mass, he]
    exact_mod_cast this
  have h3 := (List.pairwise_cons.1 hs.keyedH).1 a ha
  rw [hs.key a ha', hs.key p hp] at h3
  unfold ColumnTrees.key at h3
  rw [e1, e2, he] at h3
  exact lt_irrefl _ h3

/-- The step at a root. -/
theorem Inv.pop (hA : ∀ j, ∑ i, |A i j| ≤ (2 ^ 16)⁻¹) (hc : c ≤ 2 ^ (4 * h))
    (hs : Inv h A tau (p :: T, O, c)) (hq : ∀ q ∈ T.head?, q.2.1 ≠ p.2.1) :
    Inv h A tau (T, keyedInsert O p.2.2.2.1 (record h p.2 none), c) := by
  have hp := List.mem_cons_self (a := p) (l := T)
  have hT : ∀ a ∈ T, a ∈ p :: T := fun a ha => List.mem_cons_of_mem p ha
  have hO : ∀ a ∈ O, a.1 ≠ p.2.2.2.1 := hs.disj p hp
  have hmem : ∀ a ∈ O, a ∈ keyedInsert O p.2.2.2.1 (record h p.2 none) := fun a ha =>
    mem_insert.2 (.inr ⟨ha, hO a ha⟩)
  -- no other node of the heap is in this column
  have hne : ∀ a ∈ T, a.2.1 ≠ p.2.1 := by
    intro a ha he
    cases T with
    | nil => simp at ha
    | cons q T' =>
      refine hq q rfl ?_
      have hqm := hT q List.mem_cons_self
      have h1 := (List.pairwise_cons.1 hs.keyedH).1 q List.mem_cons_self
      have h2 : q.1 ≤ a.1 := by
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact le_rfl
        · exact ((List.pairwise_cons.1 (keyed_tail hs.keyedH)).1 a ha').le
      rw [hs.key p hp, hs.key q hqm] at h1
      rw [hs.key q hqm, hs.key a (hT a ha)] at h2
      have h3 := col_le ((hs.item q hqm).small hA hc) h1.le
      have h4 := col_le ((hs.item a (hT a ha)).small hA hc) h2
      omega
  refine ⟨keyed_tail hs.keyedH, keyed_insert hs.keyedO _ _, ?_, fun a ha => hs.key a (hT a ha),
    fun a ha => hs.item a (hT a ha), ?_, ?_, hs.inj, ?_, ?_⟩
  · have h1 := hs.count
    simp only [List.length_cons] at h1
    simp only [length_insert _ hO]
    omega
  · intro a ha
    rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
    · exact hs.recOk hA hp none fun _ h => by cases h
    · exact hs.rcd a ha
  · intro a ha b hb
    rcases mem_insert.1 hb with rfl | ⟨hb, -⟩
    · exact (hs.num_ne a ha).symm
    · exact hs.disj a (hT a ha) b hb
  · intro n hn a b hab
    obtain ⟨⟨r, hr, hr'⟩, r', hr₂, hr₂'⟩ := hs.kids n hn a b hab
    exact ⟨⟨r, hmem r hr, hr'⟩, r', hmem r' hr₂, hr₂'⟩
  · intro j
    by_cases hj : p.2.1 = (j : ℕ)
    · obtain ⟨h1, h2⟩ := hs.live hp hj
      have h3 : ∀ a ∈ T, a.2.1 ≠ (j : ℕ) := fun a ha => hj ▸ hne a ha
      refine .inr ⟨(tau p.2.2.2.1).2, ?_, h3, ⟨_, mem_insert.2 (.inl rfl), ?_⟩, ?_⟩
      · have h4 : forest tau j (p :: T) = {(tau p.2.2.2.1).2} := by
          rw [forest_cons_of_eq tau T hj, forest_nil h3]
          rfl
        rw [← h4]
        exact h1
      · exact Prod.ext (hs.item_col hp hj) rfl
      · intro a ha ha1 ha2
        rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
        · rfl
        · exact absurd ha2 (h2 a ha ha1)
    · rcases hs.cols j with ⟨h1, h2⟩ | ⟨t, h1, h2, ⟨a, ha, ha'⟩, h4⟩
      · refine .inl ⟨by rw [← forest_cons_of_ne tau T hj]; exact h1, ?_⟩
        intro a ha ha1
        rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
        · exact absurd ha1 hj
        · exact h2 a ha ha1
      · refine .inr ⟨t, h1, fun a ha => h2 a (hT a ha), ⟨a, hmem a ha, ha'⟩, ?_⟩
        intro a ha ha1 ha2
        rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
        · exact absurd ha1 hj
        · exact h4 a ha ha1 ha2

/-- The step that gives the two nodes of least mass a common parent. -/
theorem Inv.merge {q : ℕ × Item} (hA : ∀ j, ∑ i, |A i j| ≤ (2 ^ 16)⁻¹) (hc : c < 2 ^ (4 * h))
    (hs : Inv h A tau (p :: q :: T, O, c)) (hq : q.2.1 = p.2.1) :
    ∃ tau', Inv h A tau' (keyedInsert T (ColumnTrees.key h (p.2.1, p.2.2.1 + q.2.2.1, c, none))
        (p.2.1, p.2.2.1 + q.2.2.1, c, none),
      keyedInsert (keyedInsert O p.2.2.2.1 (record h p.2 (some c))) q.2.2.2.1
        (record h q.2 (some c)), c + 1) ∧
      (keyedInsert T (ColumnTrees.key h (p.2.1, p.2.2.1 + q.2.2.1, c, none))
        (p.2.1, p.2.2.1 + q.2.2.1, c, none)).length = T.length + 1 := by
  set N : Item := (p.2.1, p.2.2.1 + q.2.2.1, c, none) with hN
  have hp : p ∈ p :: q :: T := List.mem_cons_self
  have hqm : q ∈ p :: q :: T := List.mem_cons_of_mem _ List.mem_cons_self
  have hT : ∀ a ∈ T, a ∈ p :: q :: T := fun a ha => List.mem_cons_of_mem p (List.mem_cons_of_mem q ha)
  have ip := hs.item p hp
  have iq := hs.item q hqm
  set j := (tau p.2.2.2.1).1 with hj
  set ta := (tau p.2.2.2.1).2 with hta
  set tb := (tau q.2.2.2.1).2 with htb
  have ep : tau p.2.2.2.1 = (j, ta) := rfl
  have hjq : (tau q.2.2.2.1).1 = j := hs.item_col hqm (hq.trans ip.col)
  have eq : tau q.2.2.2.1 = (j, tb) := Prod.ext hjq rfl
  have hpq : q.2.2.2.1 ≠ p.2.2.2.1 := hs.num_ne q List.mem_cons_self
  have hOp : ∀ a ∈ O, a.1 ≠ p.2.2.2.1 := hs.disj p hp
  have hOq : ∀ a ∈ keyedInsert O p.2.2.2.1 (record h p.2 (some c)), a.1 ≠ q.2.2.2.1 := by
    intro a ha
    rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
    · exact hpq.symm
    · exact hs.disj q hqm a ha
  -- the entries of the output after the step
  have hmem : ∀ a, a ∈ keyedInsert (keyedInsert O p.2.2.2.1 (record h p.2 (some c))) q.2.2.2.1
      (record h q.2 (some c)) ↔ a = (q.2.2.2.1, record h q.2 (some c)) ∨
        a = (p.2.2.2.1, record h p.2 (some c)) ∨ a ∈ O := by
    intro a
    constructor
    · intro ha
      rcases mem_insert.1 ha with ha | ⟨ha, -⟩
      · exact .inl ha
      · exact .inr ((mem_insert.1 ha).imp id And.left)
    · rintro (ha | ha | ha)
      · exact mem_insert.2 (.inl ha)
      · have h1 := mem_insert (l := O).2 (.inl ha)
        exact mem_insert.2 (.inr ⟨h1, hOq a h1⟩)
      · have h1 := mem_insert (l := O) (k := p.2.2.2.1) (v := record h p.2 (some c)).2
          (.inr ⟨ha, hOp a ha⟩)
        exact mem_insert.2 (.inr ⟨h1, hOq a h1⟩)
  -- the column of the two nodes
  obtain ⟨hreach, hlive⟩ := hs.live hp ip.col
  have hf : forest tau j (p :: q :: T) = ta ::ₘ tb ::ₘ forest tau j T := by
    rw [forest_cons_of_eq tau _ ip.col, forest_cons_of_eq tau _ (hq.trans ip.col)]
  rw [show (p :: q :: T, O, c).1 = p :: q :: T from rfl, hf] at hreach
  have hdis := disjoint_rows hreach
  have hP : (0 : ℝ) < 2 ^ (128 * h) := by positivity
  have hmass : ∀ a ∈ T, a.2.1 = (j : ℕ) → ta.mass (colOf A j) ≤ (tau a.2.2.2.1).2.mass (colOf A j) ∧
      tb.mass (colOf A j) ≤ (tau a.2.2.2.1).2.mass (colOf A j) := by
    intro a ha haj
    have ia := hs.item a (hT a ha)
    have sa := ia.small hA hc.le
    have h1 := (List.pairwise_cons.1 hs.keyedH).1 a (List.mem_cons_of_mem _ ha)
    have h2 := (List.pairwise_cons.1 (keyed_tail hs.keyedH)).1 a ha
    rw [hs.key p hp, hs.key a (hT a ha)] at h1
    rw [hs.key q hqm, hs.key a (hT a ha)] at h2
    have g1 : (p.2.2.1 : ℝ) ≤ a.2.2.1 := by exact_mod_cast mass_le sa h1.le (ip.col.trans haj.symm)
    have g2 : (q.2.2.1 : ℝ) ≤ a.2.2.1 := by
      exact_mod_cast mass_le sa h2.le ((hq.trans ip.col).trans haj.symm)
    have ma := ia.mass
    have mq := iq.mass
    rw [hs.item_col (hT a ha) haj] at ma
    rw [hjq] at mq
    rw [ma] at g1 g2
    rw [ip.mass] at g1
    rw [mq] at g2
    exact ⟨le_of_mul_le_mul_right g1 hP, le_of_mul_le_mul_right g2 hP⟩
  have hreach' : ReflTransGen (MergeStep (colOf A j)) (start A j)
      (node ta tb ::ₘ forest tau j T) := by
    refine hreach.tail ⟨ta, tb, _, rfl, rfl, fun x hx => ?_⟩
    obtain ⟨a, ha, haj, rfl⟩ := mem_forest.1 hx
    exact hmass a ha haj
  -- the new node
  let tau' : ℕ → Fin C × RowTree (Fin D) := Function.update tau c (j, node ta tb)
  have hnew : tau' c = (j, node ta tb) := Function.update_self _ _ _
  have hold : ∀ n < c, tau' n = tau n := fun n hn => Function.update_of_ne hn.ne _ _
  have hNew : ItemOk h A tau' (c + 1) N := by
    refine ⟨Nat.lt_succ_self c, ?_, ?_, ?_⟩
    · change p.2.1 = ((tau' c).1 : ℕ)
      rw [hnew]
      exact ip.col
    · change ((p.2.2.1 + q.2.2.1 : ℕ) : ℝ) = (tau' c).2.mass (colOf A (tau' c).1) * _
      have mq := iq.mass
      rw [hjq] at mq
      rw [hnew, Nat.cast_add, ip.mass, mq, ← add_mul, Lemma6_3.mass_node _ hdis]
    · change none = rowOf (tau' c).2
      rw [hnew]
      rfl
  have hkey : ∀ a ∈ T, a.1 ≠ ColumnTrees.key h N := by
    intro a ha he
    rw [hs.key a (hT a ha)] at he
    have ia := hs.item a (hT a ha)
    have h1 := num_eq (ia.small hA hc.le).num (hNew.small hA hc).num he
    exact ia.num.ne h1
  have hperm := insert_perm N hkey
  refine ⟨tau', ⟨keyed_insert (keyed_tail (keyed_tail hs.keyedH)) _ _,
    keyed_insert (keyed_insert hs.keyedO _ _) _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    length_insert N hkey⟩
  · have h1 := hs.count
    simp only [List.length_cons] at h1
    simp only [length_insert _ hkey, length_insert _ hOp, length_insert _ hOq]
    omega
  · intro a ha
    rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
    · rfl
    · exact hs.key a (hT a ha)
  · intro a ha
    rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
    · exact hNew
    · exact (hs.item a (hT a ha)).mono (Nat.le_succ c) hold
  · have hpar : ∀ n < c, ∀ t, tau n = (j, t) → (t = ta ∨ t = tb) → ∀ m, some c = some m →
        m < c + 1 ∧ n < m ∧ (tau' m).1 = (tau' n).1 ∧ (tau' m).2.IsParent (tau' n).2 := by
      rintro n hn t ht ht' m hm
      cases hm
      rw [hnew, hold n hn, ht]
      exact ⟨Nat.lt_succ_self c, hn, rfl, ta, tb, rfl, ht'⟩
    intro a ha
    rcases (hmem a).1 ha with rfl | rfl | ha
    · have h1 := (hs.recOk hA hqm none fun _ h => by cases h).mono (Nat.le_succ c) hold
      exact ⟨h1.num, h1.col, h1.row, h1.expo, hpar _ iq.num tb eq (.inr rfl)⟩
    · have h1 := (hs.recOk hA hp none fun _ h => by cases h).mono (Nat.le_succ c) hold
      exact ⟨h1.num, h1.col, h1.row, h1.expo, hpar _ ip.num ta ep (.inl rfl)⟩
    · exact (hs.rcd a ha).mono (Nat.le_succ c) hold
  · intro a ha b hb
    rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
    · rcases (hmem b).1 hb with rfl | rfl | hb
      · exact iq.num.ne
      · exact ip.num.ne
      · exact (hs.rcd b hb).num.ne
    · rcases (hmem b).1 hb with rfl | rfl | hb
      · have hs' := (List.pairwise_cons.1 (keyed_tail hs.keyedH)).1 a ha
        intro he
        have ia := hs.item a (hT a ha)
        change q.2.2.2.1 = a.2.2.2.1 at he
        have e1 : a.2.1 = q.2.1 := by rw [ia.col, iq.col, he]
        have e2 : a.2.2.1 = q.2.2.1 := by
          have : (a.2.2.1 : ℝ) = q.2.2.1 := by rw [ia.mass, iq.mass, he]
          exact_mod_cast this
        rw [hs.key a (hT a ha), hs.key q hqm] at hs'
        unfold ColumnTrees.key at hs'
        rw [e1, e2, he] at hs'
        exact lt_irrefl _ hs'
      · exact (hs.num_ne a (List.mem_cons_of_mem _ ha)).symm
      · exact hs.disj a (hT a ha) b hb
  · -- a node with the same children would have its children among the finished entries
    have hfresh : ∀ n < c, tau n ≠ (j, node ta tb) := by
      intro n hn he
      obtain ⟨⟨r, hr, -, hr'⟩, -⟩ := hs.kids n hn ta tb (by rw [he])
      rw [he] at hr'
      exact hOp r hr (hs.inj _ (hs.rcd r hr).num _ ip.num (hr'.trans ep.symm))
    intro n hn n' hn' he
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn' with hn' | rfl
    · rw [hold n hn, hold n' hn'] at he
      exact hs.inj n hn n' hn' he
    · rw [hold n hn, hnew] at he
      exact absurd he (hfresh n hn)
    · rw [hold n' hn', hnew] at he
      exact absurd he.symm (hfresh n' hn')
    · rfl
  · intro n hn a b hab
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · rw [hold n hn] at hab ⊢
      obtain ⟨⟨r, hr, h1, h2⟩, r', hr', h1', h2'⟩ := hs.kids n hn a b hab
      exact ⟨⟨r, (hmem r).2 (.inr (.inr hr)), h1, by rw [hold _ (hs.rcd r hr).num, h2]⟩,
        r', (hmem r').2 (.inr (.inr hr')), h1', by rw [hold _ (hs.rcd r' hr').num, h2']⟩
    · rw [hnew] at hab ⊢
      cases hab
      exact ⟨⟨_, (hmem _).2 (.inr (.inl rfl)), rfl, by rw [hold _ ip.num, ep]⟩,
        _, (hmem _).2 (.inl rfl), rfl, by rw [hold _ iq.num, eq]⟩
  · intro k
    have hcongr : forest tau' k T = forest tau k T :=
      forest_congr k fun a ha => hold _ (hs.item a (hT a ha)).num
    by_cases hk : p.2.1 = (k : ℕ)
    · obtain rfl : j = k := Fin.ext (ip.col.symm.trans hk)
      refine .inl ⟨?_, ?_⟩
      · rw [show forest tau' j (keyedInsert T (ColumnTrees.key h N) N) = node ta tb ::ₘ forest tau j T by
          rw [forest_perm tau' j hperm, forest_cons_of_eq tau' (p := (ColumnTrees.key h N, N)) T hk, hcongr]
          change (tau' c).2 ::ₘ _ = _
          rw [hnew]]
        exact hreach'
      · intro a ha ha1
        rcases (hmem a).1 ha with rfl | rfl | ha
        · exact Option.some_ne_none c
        · exact Option.some_ne_none c
        · exact hlive a ha ha1
    · have hk' : q.2.1 ≠ (k : ℕ) := hq ▸ hk
      have hcol : forest tau' k (keyedInsert T (ColumnTrees.key h N) N) =
          forest tau k (p :: q :: T) := by
        rw [forest_perm tau' k hperm, forest_cons_of_ne tau' (p := (ColumnTrees.key h N, N)) T hk, hcongr,
          forest_cons_of_ne tau _ hk, forest_cons_of_ne tau _ hk']
      rcases hs.cols k with ⟨h1, h2⟩ | ⟨t, h1, h2, ⟨a, ha, ha'⟩, h4⟩
      · refine .inl ⟨by rw [hcol]; exact h1, ?_⟩
        intro a ha ha1
        rcases (hmem a).1 ha with rfl | rfl | ha
        · exact Option.some_ne_none c
        · exact Option.some_ne_none c
        · exact h2 a ha ha1
      · refine .inr ⟨t, h1, ?_, ⟨a, (hmem a).2 (.inr (.inr ha)), ?_⟩, ?_⟩
        · intro a ha
          rcases mem_insert.1 ha with rfl | ⟨ha, -⟩
          · exact hk
          · exact h2 a (hT a ha)
        · rw [hold _ (hs.rcd a ha).num, ha']
        · intro a ha ha1 ha2
          rcases (hmem a).1 ha with rfl | rfl | ha
          · exact absurd ha2 (Option.some_ne_none c)
          · exact absurd ha2 (Option.some_ne_none c)
          · rw [hold _ (hs.rcd a ha).num]
            exact h4 a ha ha1 ha2

/-- One step. The heap gets smaller by one node. -/
theorem Inv.step (hA : ∀ j, ∑ i, |A i j| ≤ (2 ^ 16)⁻¹) {s : State} (hs : Inv h A tau s)
    (hne : s.1 ≠ []) (hc : s.2.2 < 2 ^ (4 * h)) :
    ∃ tau', Inv h A tau' (step h s) ∧ (step h s).1.length + 1 = s.1.length ∧
      (step h s).2.2 ≤ s.2.2 + 1 := by
  obtain ⟨H, O, c⟩ := s
  cases H with
  | nil => exact absurd rfl hne
  | cons p T =>
    by_cases hq : ∀ q ∈ T.head?, q.2.1 ≠ p.2.1
    · rw [step_pop hs.keyedH hq]
      exact ⟨tau, hs.pop hA hc.le hq, rfl, Nat.le_succ c⟩
    · cases T with
      | nil => exact absurd (fun q hq => by simp at hq) hq
      | cons q T =>
        have hq : q.2.1 = p.2.1 := by
          by_contra h1
          exact hq fun q' hq' => by
            obtain rfl : q = q' := by simpa using hq'
            exact h1
        rw [step_merge hs.keyedH hq]
        obtain ⟨tau', h1, h2⟩ := hs.merge hA hc hq
        exact ⟨tau', h1, by simp only [h2, List.length_cons], le_rfl⟩

end Steps

end ColumnTrees

end MinCostFlowRandomizedNearLinear
