module

public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.Forest

/-!
# The program for the column trees: the entries of the matrix and the leaves
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace ColumnTrees

open RowTree Relation

variable {D C : ℕ}

/-- An entry whose column and row are given as elements of `Fin C` and `Fin D`. -/
def plain (x : Fin C × ℕ × Fin D) : Entry := (x.1, x.2.1, x.2.2)

/-- The list `E` has the nonzero entries of the matrix `A`. -/
structure EntriesOk (h : ℕ) (A : Matrix (Fin D) (Fin C) ℝ) (E : List (Fin C × ℕ × Fin D)) : Prop where
  sq : ∀ x ∈ E, A x.2.2 x.1 ^ 2 = (4 ^ x.2.1)⁻¹
  exp_le : ∀ x ∈ E, x.2.1 ≤ 64 * h
  nodup : (E.map fun x => (x.1, x.2.2)).Nodup
  surj : ∀ i j, A i j ≠ 0 → ∃ x ∈ E, x.1 = j ∧ x.2.2 = i

/-! ## The heap with all leaves -/

/-- The heap entry of the leaf with the number `x.2`. -/
def leafEntry (h : ℕ) (x : Entry × ℕ) : ℕ × Item :=
  (key h (leafItem h x.1 x.2), leafItem h x.1 x.2)

theorem leafRun_spec (h : ℕ) (E : List Entry) (hE : E.length ≤ 2 ^ (4 * h)) :
    (leafRun h E).2 = E.length ∧ IsKeyed (leafRun h E).1 ∧
      (leafRun h E).1.Perm (E.zipIdx.map (leafEntry h)) := by
  induction E using List.reverseRecOn with
  | nil => exact ⟨rfl, List.Pairwise.nil, .refl _⟩
  | append_singleton E x ih =>
    rw [List.length_append, List.length_singleton] at hE
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have e : leafRun h (E ++ [x]) = leafStep h (leafRun h E) x := by
      unfold leafRun
      rw [List.foldl_append]
      rfl
    rw [e, leafStep, h1]
    refine ⟨by simp, keyed_insert h2 _ _, ?_⟩
    refine (insert_perm _ fun a ha he => ?_).trans ?_
    · obtain ⟨⟨y, n⟩, hy, rfl⟩ := List.mem_map.1 (h3.mem_iff.1 ha)
      have hn : n < E.length := by
        have := List.snd_lt_of_mem_zipIdx hy
        simpa using this
      have h4 := num_eq (a := leafItem h y n) (b := leafItem h x E.length)
        (show n < _ by omega) (show E.length < _ by omega) he
      exact hn.ne h4
    · rw [List.zipIdx_append, List.map_append]
      refine (List.Perm.cons _ h3).trans ?_
      simpa [leafEntry] using (List.perm_append_singleton _ _).symm

/-- The state with all leaves satisfies the invariant. -/
theorem inv_start {h : ℕ} {A : Matrix (Fin D) (Fin C) ℝ} {E : List (Fin C × ℕ × Fin D)}
    (hE : EntriesOk h A E) (hne : E ≠ []) (hN : E.length ≤ 2 ^ (4 * h)) :
    ∃ tau, Inv h A tau ((leafRun h (E.map plain)).1, [], (leafRun h (E.map plain)).2) := by
  obtain ⟨h1, h2, h3⟩ := leafRun_spec h (E.map plain) (by simpa using hN)
  set H := (leafRun h (E.map plain)).1
  rw [List.length_map] at h1
  rw [h1]
  let tau : ℕ → Fin C × RowTree (Fin D) := fun n =>
    ((E[n]?.getD (E.head hne)).1, leaf (E[n]?.getD (E.head hne)).2.2)
  have htau : ∀ (n : ℕ) (hn : n < E.length), tau n = (E[n].1, leaf E[n].2.2) := fun n hn => by
    simp only [tau, List.getElem?_eq_getElem hn, Option.getD_some]
  have hmem : ∀ a, a ∈ H ↔ ∃ (n : ℕ) (hn : n < E.length), a = leafEntry h (plain E[n], n) := by
    intro a
    rw [h3.mem_iff, List.mem_map]
    constructor
    · rintro ⟨⟨x, n⟩, hx, rfl⟩
      obtain ⟨hn, hx⟩ := List.mem_zipIdx' hx
      rw [List.length_map] at hn
      exact ⟨n, hn, by rw [hx, List.getElem_map]⟩
    · rintro ⟨n, hn, rfl⟩
      refine ⟨(plain E[n], n), ?_, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hn]
  have hinj : ∀ n < E.length, ∀ n' < E.length, tau n = tau n' → n = n' := by
    intro n hn n' hn' he
    rw [htau n hn, htau n' hn'] at he
    have e1 := congrArg Prod.fst he
    have e2 : E[n].2.2 = E[n'].2.2 := RowTree.leaf.inj (congrArg Prod.snd he)
    refine (List.Nodup.getElem_inj_iff hE.nodup (hi := by simpa using hn)
      (hj := by simpa using hn')).1 ?_
    simp only [List.getElem_map]
    exact Prod.ext e1 e2
  refine ⟨tau, h2, List.Pairwise.nil, ?_, ?_, ?_, ?_, ?_, hinj, ?_, fun j => .inl ⟨?_, ?_⟩⟩
  · have := h3.length_eq
    simp only [List.length_nil, this]
    simp
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := (hmem a).1 ha
    rfl
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := (hmem a).1 ha
    refine ⟨hn, ?_, ?_, ?_⟩
    · change (E[n].1 : ℕ) = ((tau n).1 : ℕ)
      rw [htau n hn]
    · change ((2 ^ (128 * h - 2 * E[n].2.1) : ℕ) : ℝ) = (tau n).2.mass (colOf A (tau n).1) * _
      have h4 := hE.exp_le _ (List.getElem_mem hn)
      rw [htau n hn]
      change _ = (∑ i ∈ {E[n].2.2}, A i E[n].1 ^ 2) * _
      rw [Finset.sum_singleton, hE.sq _ (List.getElem_mem hn), Nat.cast_pow, Nat.cast_ofNat,
        pow_sub₀ _ two_ne_zero (by omega), pow_mul 2 2 E[n].2.1, mul_comm]
      norm_num
    · change some (E[n].2.2 : ℕ) = rowOf (tau n).2
      rw [htau n hn]
      rfl
  · intro a ha
    simp at ha
  · intro a ha b hb
    simp at hb
  · intro n hn a b hab
    rw [htau n hn] at hab
    cases hab
  · -- the leaves of column `j` are its nonzero entries
    have h4 : forest tau j H = start A j := by
      refine (Multiset.Nodup.ext ?_ ?_).2 fun t => ?_
      · refine Multiset.coe_nodup.2 (List.Nodup.map_on ?_ ((h2.imp ?_).filter _))
        · intro a ha b hb hab
          rw [List.mem_filter, decide_eq_true_eq] at ha hb
          obtain ⟨n, hn, rfl⟩ := (hmem a).1 ha.1
          obtain ⟨n', hn', rfl⟩ := (hmem b).1 hb.1
          have h5 : (tau n).1 = (tau n').1 := by
            rw [htau n hn, htau n' hn']
            exact Fin.ext (ha.2.trans hb.2.symm)
          have h6 := hinj n hn n' hn' (Prod.ext h5 hab)
          subst h6
          rfl
        · intro a b hab he
          rw [he] at hab
          exact lt_irrefl _ hab
      · exact (Finset.nodup _).map fun a b hab => RowTree.leaf.inj hab
      · rw [mem_forest]
        unfold start
        rw [Multiset.mem_map]
        constructor
        · rintro ⟨a, ha, haj, rfl⟩
          obtain ⟨n, hn, rfl⟩ := (hmem a).1 ha
          have h5 : E[n].1 = j := Fin.ext haj
          refine ⟨E[n].2.2, ?_, ?_⟩
          · rw [Finset.mem_val, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun h0 => ?_⟩
            have h6 := hE.sq _ (List.getElem_mem hn)
            rw [h5, show A E[n].2.2 j = 0 from h0] at h6
            have h7 : (0 : ℝ) < (4 ^ E[n].2.1)⁻¹ := by positivity
            rw [← h6] at h7
            norm_num at h7
          · change _ = (tau n).2
            rw [htau n hn]
        · rintro ⟨i, hi, rfl⟩
          rw [Finset.mem_val, Finset.mem_filter] at hi
          obtain ⟨x, hx, hxj, hxi⟩ := hE.surj i j hi.2
          obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
          refine ⟨_, (hmem _).2 ⟨n, hn, rfl⟩, congrArg Fin.val hxj, ?_⟩
          change (tau n).2 = _
          rw [htau n hn, hxi]
    rw [h4]
  · intro a ha
    simp at ha

/-! ## All steps -/

/-- Bounds for the numbers in a state, for the time of a step. -/
structure StepDom (h : ℕ) (s : State) : Prop where
  keyedH : IsKeyed s.1
  keyedO : IsKeyed s.2.1
  ne : s.1 ≠ []
  lenH : s.1.length ≤ 2 ^ (4 * h)
  lenO : s.2.1.length ≤ 2 ^ (4 * h)
  num : s.2.2 ≤ 2 ^ (4 * h)
  item : ∀ a ∈ s.1, a.2.1 ≤ 2 ^ (2 * h) ∧ a.2.2.1 ≤ 2 ^ (128 * h) ∧ a.2.2.2.1 ≤ 2 ^ (4 * h)

theorem Inv.dom {h : ℕ} {A : Matrix (Fin D) (Fin C) ℝ} (hA : ∀ j, ∑ i, |A i j| ≤ (2 ^ 16)⁻¹)
    (hC : C ≤ 2 ^ (2 * h)) {tau : ℕ → Fin C × RowTree (Fin D)} {s : State} (hs : Inv h A tau s)
    (hne : s.1 ≠ []) (hc : s.2.2 ≤ 2 ^ (4 * h)) : StepDom h s := by
  have h1 := hs.count
  refine ⟨hs.keyedH, hs.keyedO, hne, by omega, by omega, hc, fun a ha => ?_⟩
  have h2 := hs.item a ha
  have h3 := (tau a.2.2.2.1).1.isLt
  have h4 := h2.col
  exact ⟨by omega, (h2.lt hA).le, h2.num.le.trans hc⟩

/-- After one step for every node of the heap, the heap is empty. -/
theorem steps_spec {h : ℕ} {A : Matrix (Fin D) (Fin C) ℝ} (hA : ∀ j, ∑ i, |A i j| ≤ (2 ^ 16)⁻¹)
    (hC : C ≤ 2 ^ (2 * h)) (E : List Entry) : ∀ (tau : ℕ → Fin C × RowTree (Fin D)) (s : State),
      Inv h A tau s → s.1.length = E.length → s.2.2 + E.length ≤ 2 ^ (4 * h) →
      (∃ tau', Inv h A tau' (E.foldl (fun s _ => step h s) s)) ∧
        (E.foldl (fun s _ => step h s) s).1 = [] ∧
        FoldDom (fun x : ℕ × State × Entry => step x.1 x.2.1) (fun x => StepDom x.1 x.2.1) h s E := by
  induction E with
  | nil => exact fun tau s hs hl _ => ⟨⟨tau, hs⟩, List.length_eq_zero_iff.1 hl, trivial⟩
  | cons x E ih =>
    intro tau s hs hl hc
    rw [List.length_cons] at hl hc
    have hne : s.1 ≠ [] := fun h0 => by rw [h0] at hl; simp at hl
    obtain ⟨tau', h1, h2, h3⟩ := hs.step hA hne (by omega)
    obtain ⟨g1, g2, g3⟩ := ih tau' (step h s) h1 (by omega) (by omega)
    exact ⟨g1, g2, hs.dom hA hC hne (by omega), g3⟩

/-! ## The entries of a sparse matrix -/

theorem filter_fst {β : Type*} {l : List (ℕ × β)} (hl : (l.map Prod.fst).Nodup) {a : ℕ × β}
    (ha : a ∈ l) : (l.filter fun b => b.1 = a.1) = [a] := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
      intro c hc hca
      exact hl.1 (by rw [← of_decide_eq_true hca]; exact List.mem_map_of_mem hc)
    · rw [List.filter_cons_of_neg, ih hl.2 ha]
      intro hba
      exact hl.1 (by rw [of_decide_eq_true hba]; exact List.mem_map_of_mem ha)

variable {h L : ℕ} {M : SparseRows}

/-- The entry of the matrix for an entry of the list. -/
theorem matrix_eq (hM : M.IsValid M.length C L (64 * h)) {i : Fin M.length} {j : Fin C}
    {a : ℕ × Bool × ℕ} (ha : a ∈ M[(i : ℕ)]) (hj : a.1 = (j : ℕ)) :
    M.matrix M.length C i j = SparseRows.value a := by
  have h1 : M.getD i [] = M[(i : ℕ)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  unfold SparseRows.matrix
  rw [h1, ← hj, filter_fst (hM.nodup _ (List.getElem_mem i.isLt)) ha]
  simp

theorem value_sq (a : ℕ × Bool × ℕ) : SparseRows.value a ^ 2 = (4 ^ a.2.2)⁻¹ := by
  unfold SparseRows.value
  rw [div_pow, ← pow_mul, mul_comm, pow_mul]
  split_ifs <;> norm_num

theorem mem_entries {x : Entry} : x ∈ entries M ↔
    ∃ (i : ℕ) (hi : i < M.length), ∃ a ∈ M[i], x = (a.1, a.2.2, i) := by
  unfold entries rowEntries
  simp only [List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    rw [List.getElem?_eq_getElem hi] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact ⟨i, hi, a, ha, rfl⟩
  · rintro ⟨i, hi, a, ha, rfl⟩
    refine ⟨_, ⟨i, hi, rfl⟩, List.mem_map.2 ⟨a, ?_, rfl⟩⟩
    rw [List.getElem?_eq_getElem hi]
    exact ha

theorem entries_ok (hM : M.IsValid M.length C L (64 * h)) :
    ∃ E : List (Fin C × ℕ × Fin M.length), E.map plain = entries M ∧
      EntriesOk h (M.matrix M.length C) E := by
  have hlift : ∃ E : List (Fin C × ℕ × Fin M.length), E.map plain = entries M := by
    have h1 : ∀ x ∈ entries M, ∃ y : Fin C × ℕ × Fin M.length, plain y = x := by
      intro x hx
      obtain ⟨i, hi, a, ha, rfl⟩ := mem_entries.1 hx
      exact ⟨(⟨a.1, hM.col_lt _ (List.getElem_mem hi) a ha⟩, a.2.2, ⟨i, hi⟩), rfl⟩
    generalize entries M = l at h1
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons x l ih =>
      obtain ⟨y, hy⟩ := h1 x List.mem_cons_self
      obtain ⟨E, hE⟩ := ih fun x hx => h1 x (List.mem_cons_of_mem _ hx)
      exact ⟨y :: E, by rw [List.map_cons, hy, hE]⟩
  obtain ⟨E, hE⟩ := hlift
  have hmem : ∀ x ∈ E, ∃ a ∈ M[(x.2.2 : ℕ)], a.1 = (x.1 : ℕ) ∧ a.2.2 = x.2.1 := by
    intro x hx
    have h1 : plain x ∈ entries M := by rw [← hE]; exact List.mem_map_of_mem hx
    obtain ⟨i, hi, a, ha, he⟩ := mem_entries.1 h1
    simp only [plain, Prod.mk.injEq] at he
    obtain ⟨e1, e2, rfl⟩ := he
    exact ⟨a, ha, e1.symm, e2.symm⟩
  refine ⟨E, hE, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, h1, h2⟩ := hmem x hx
    rw [matrix_eq hM ha h1, value_sq, h2]
  · intro x hx
    obtain ⟨a, ha, h1, h2⟩ := hmem x hx
    rw [← h2]
    exact hM.exp_le _ (List.getElem_mem _) a ha
  · have h1 : ((entries M).map fun x => (x.1, x.2.2)).Nodup := by
      unfold entries
      rw [List.map_flatten, List.map_map, List.nodup_flatten]
      constructor
      · intro l hl
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
        rw [List.mem_range] at hi
        have h2 := hM.nodup _ (List.getElem_mem hi)
        simp only [Function.comp, rowEntries, List.getElem?_eq_getElem hi, Option.getD_some,
          List.map_map]
        refine List.Nodup.of_map Prod.fst ?_
        rw [List.map_map]
        exact h2
      · rw [List.pairwise_map]
        refine List.pairwise_lt_range.imp fun {i i'} hii => ?_
        intro x hx hx'
        simp only [Function.comp, rowEntries, List.map_map, List.mem_map] at hx hx'
        obtain ⟨a, -, rfl⟩ := hx
        obtain ⟨b, -, hb⟩ := hx'
        have := congrArg Prod.snd hb
        change i' = i at this
        omega
    rw [← hE, List.map_map] at h1
    refine List.Nodup.of_map (fun x : Fin C × Fin M.length => ((x.1 : ℕ), (x.2 : ℕ))) ?_
    rw [List.map_map]
    exact h1
  · intro i j hij
    by_contra hno
    refine hij ?_
    unfold SparseRows.matrix
    rw [List.filter_eq_nil_iff.2]
    · rfl
    · intro a ha haj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some] at ha
      have h1 : (a.1, a.2.2, (i : ℕ)) ∈ entries M := mem_entries.2 ⟨i, i.isLt, a, ha, rfl⟩
      rw [← hE] at h1
      obtain ⟨x, hx, he⟩ := List.mem_map.1 h1
      simp only [plain, Prod.mk.injEq] at he
      exact hno ⟨x, hx, Fin.ext (he.1.trans (of_decide_eq_true haj)), Fin.ext he.2.2⟩

/-- The number of entries. -/
theorem length_entries (M : SparseRows) : (entries M).length = (M.map List.length).sum := by
  have h1 : (List.range M.length).map (List.length ∘ rowEntries M) = M.map List.length := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have h3 : i < M.length := by simpa using h1
    simp [rowEntries, h3]
  unfold entries
  rw [List.length_flatten, List.map_map, h1]

theorem length_entries_le {B : ℕ} (hB : ∀ row ∈ M, row.length ≤ B) :
    (entries M).length ≤ M.length * B := by
  rw [length_entries]
  have := List.sum_le_length_nsmul (M.map List.length) B fun n hn => by
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hn
    exact hB row hrow
  simpa using this

/-- A row has at most `C` entries. -/
theorem row_length_le (hM : M.IsValid M.length C L (64 * h)) : ∀ row ∈ M, row.length ≤ C := by
  intro row hrow
  have h1 : (row.map Prod.fst).Subperm (List.range C) :=
    List.subperm_of_subset (hM.nodup row hrow) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (hM.col_lt row hrow a ha)
  simpa using h1.length_le

end ColumnTrees

end MinCostFlowRandomizedNearLinear
