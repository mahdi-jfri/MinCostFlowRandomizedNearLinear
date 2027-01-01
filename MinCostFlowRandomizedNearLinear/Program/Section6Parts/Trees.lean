module

public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.Leaves

/-!
# The program for the column trees: the output

At the end the heap is empty. The finished entry with the number `n` describes the node `tau n`, and these
are exactly the nodes of the column trees.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace ColumnTrees

open RowTree Relation

variable {D C h : ℕ} {A : Matrix (Fin D) (Fin C) ℝ}

/-- What the finished entries say about the tree of a column. -/
def TreeOk (A : Matrix (Fin D) (Fin C) ℝ) (tau : ℕ → Fin C × RowTree (Fin D)) (O : List (ℕ × Rec))
    (j : Fin C) (t : Option (RowTree (Fin D))) : Prop :=
  (t = none ∧ start A j = 0 ∧ ∀ a ∈ O, a.2.1 = (j : ℕ) → a.2.2.1 ≠ none) ∨
  ∃ T, t = some T ∧ IsColumnTree (colOf A j) T ∧ (∃ a ∈ O, tau a.1 = (j, T)) ∧
    ∀ a ∈ O, a.2.1 = (j : ℕ) → a.2.2.1 = none → (tau a.1).2 = T

theorem exists_tree {tau : ℕ → Fin C × RowTree (Fin D)} {O : List (ℕ × Rec)} {c : ℕ}
    (hs : Inv h A tau ([], O, c)) (j : Fin C) : ∃ t, TreeOk A tau O j t := by
  rcases hs.cols j with ⟨h1, h2⟩ | ⟨T, h1, -, h3, h4⟩
  · exact ⟨none, .inl ⟨rfl, reach_zero h1, h2⟩⟩
  · exact ⟨some T, .inr ⟨T, rfl, h1, h3, h4⟩⟩

theorem start_eq_zero {j : Fin C} : start A j = 0 ↔ ∀ i, A i j = 0 := by
  unfold start
  rw [Multiset.map_eq_zero, Finset.val_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h i => not_not.1 (h (Finset.mem_univ i)), fun h i _ => not_not.2 (h i)⟩

theorem tree_none {tau : ℕ → Fin C × RowTree (Fin D)} {O : List (ℕ × Rec)} {j : Fin C}
    {t : Option (RowTree (Fin D))} (ht : TreeOk A tau O j t) : t = none ↔ ∀ i, A i j = 0 := by
  rw [← start_eq_zero]
  rcases ht with ⟨h1, h2, -⟩ | ⟨T, h1, h2, -⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · refine ⟨fun h0 => ?_, fun h0 => absurd h2 (not_reach_of_zero h0)⟩
    rw [h1] at h0
    cases h0

/-- The finished entry `n` has the key `n`. -/
theorem key_eq {tau : ℕ → Fin C × RowTree (Fin D)} {O : List (ℕ × Rec)} {c : ℕ}
    (hs : Inv h A tau ([], O, c)) (n : ℕ) (hn : n < O.length) : O[n].1 = n :=
  keys_eq hs.keyedO (fun a ha => (hs.rcd a ha).num.trans_eq (by simpa using hs.count.symm)) n hn

/-- The list `l` stores the nodes of the column trees. This is `StoresTrees`. -/
def Stores (X : CalcData (Fin D) (Fin C)) (l : List Rec) : Prop :=
  ∃ num : X.Node ≃ Fin l.length, ∀ x : X.Node, l[num x].1 = (x.1.1 : ℕ) ∧
    (∀ a, l[num x].2.1 = some a ↔ ∃ x', X.IsParent x' x ∧ (num x' : ℕ) = a) ∧
    (∀ a, l[num x].2.2.1 = some a ↔ ∃ i : Fin D, x.1.2 = .leaf i ∧ (i : ℕ) = a) ∧
    X.p x = (2 ^ l[num x].2.2.2)⁻¹

section Nodes

variable {X : CalcData (Fin D) (Fin C)} {tau : ℕ → Fin C × RowTree (Fin D)} {O : List (ℕ × Rec)}
  {c : ℕ}

/-- All nodes below a node have numbers. -/
theorem exists_num (hs : Inv h A tau ([], O, c)) {j : Fin C} : ∀ (t : RowTree (Fin D)), ∀ n < c,
    tau n = (j, t) → ∀ x ∈ t.nodes, ∃ n' < c, tau n' = (j, x) := by
  intro t
  induction t with
  | leaf i =>
    intro n hn he x hx
    rw [nodes, Finset.mem_singleton] at hx
    exact ⟨n, hn, by rw [he, hx]⟩
  | node a b iha ihb =>
    intro n hn he x hx
    obtain ⟨⟨r, hr, -, hr1⟩, r', hr', -, hr1'⟩ := hs.kids n hn a b (by rw [he])
    rw [he] at hr1 hr1'
    rw [nodes, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨n, hn, he⟩
    · exact iha r.1 (hs.rcd r hr).num hr1 x hx
    · exact ihb r'.1 (hs.rcd r' hr').num hr1' x hx

/-- Every number belongs to a node of a column tree. The parents lead to the root. -/
theorem tau_mem (hs : Inv h A tau ([], O, c)) (htree : ∀ j, TreeOk A tau O j (X.tree j)) (n : ℕ)
    (hn : n < c) : tau n ∈ X.nodes := by
  have hc : O.length = c := by simpa using hs.count
  induction hk : c - n using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    have hn' : n < O.length := by omega
    have hr := hs.rcd _ (List.getElem_mem hn')
    rw [key_eq hs n hn'] at hr
    change ((tau n).1, (tau n).2) ∈ X.nodes
    rw [Lemma6_3.mem_nodes]
    cases hp : O[n].2.2.1 with
    | none =>
      rcases htree (tau n).1 with ⟨-, -, h2⟩ | ⟨T, h1, -, -, h2⟩
      · exact absurd hp (h2 _ (List.getElem_mem hn') hr.col)
      · have h3 := h2 _ (List.getElem_mem hn') hr.col hp
        rw [key_eq hs n hn'] at h3
        rw [Lemma6_3.nodesOf_some h1, h3]
        exact Lemma6_3.self_mem_nodes T
    | some p =>
      obtain ⟨g1, g2, g3, g4⟩ := hr.par p hp
      have h1 : ((tau p).1, (tau p).2) ∈ X.nodes := ih (c - p) (by omega) p g1 rfl
      rw [Lemma6_3.mem_nodes, g3] at h1
      cases ht : X.tree (tau n).1 with
      | none => simp [Lemma6_3.nodesOf_none ht] at h1
      | some T =>
        rw [Lemma6_3.nodesOf_some ht] at h1 ⊢
        exact Lemma6_3.child_mem h1 g4

/-- Every node of a column tree has a number. -/
theorem mem_tau (hs : Inv h A tau ([], O, c)) (htree : ∀ j, TreeOk A tau O j (X.tree j)) (x : X.Node) :
    ∃ n < c, tau n = x.1 := by
  obtain ⟨T, hT, hx⟩ := Lemma6_3.exists_tree x
  rcases htree x.1.1 with ⟨h1, -⟩ | ⟨T', h1, -, ⟨a, ha, h2⟩, -⟩
  · rw [hT] at h1
    cases h1
  · obtain rfl : T = T' := Option.some.inj (hT.symm.trans h1)
    exact exists_num hs T a.1 (hs.rcd a ha).num h2 x.1.2 hx

/-- The finished entries store the column trees. -/
theorem stores (hs : Inv h A tau ([], O, c)) (hM : X.M = A)
    (htree : ∀ j, TreeOk A tau O j (X.tree j)) :
    Stores X (O.map Prod.snd) := by
  have hc : (O.map Prod.snd).length = c := by simpa using hs.count
  let g : Fin (O.map Prod.snd).length → X.Node := fun n =>
    ⟨tau n, tau_mem hs htree n (n.isLt.trans_eq hc)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro n n' he
      exact Fin.ext (hs.inj n (n.isLt.trans_eq hc) n' (n'.isLt.trans_eq hc) (congrArg Subtype.val he))
    · intro x
      obtain ⟨n, hn, he⟩ := mem_tau hs htree x
      exact ⟨⟨n, hn.trans_eq hc.symm⟩, Subtype.ext he⟩
  let num := (Equiv.ofBijective g hg).symm
  have hgn : ∀ x, g (num x) = x := (Equiv.ofBijective g hg).apply_symm_apply
  have hng : ∀ n, num (g n) = n := (Equiv.ofBijective g hg).symm_apply_apply
  refine ⟨num, fun x => ?_⟩
  have hx : tau (num x) = x.1 := congrArg Subtype.val (hgn x)
  have hn : (num x : ℕ) < O.length := by simpa using (num x).isLt
  have hr := hs.rcd _ (List.getElem_mem hn)
  rw [key_eq hs _ hn] at hr
  have ho : (O.map Prod.snd)[num x] = O[(num x : ℕ)].2 := by simp
  rw [ho]
  refine ⟨by rw [← hx]; exact hr.col, fun a => ⟨fun ha => ?_, ?_⟩, fun a => ?_, ?_⟩
  · obtain ⟨g1, -, g3, g4⟩ := hr.par a ha
    rw [hx] at g3 g4
    exact ⟨g ⟨a, g1.trans_eq hc.symm⟩, ⟨g3, g4⟩, by rw [hng]⟩
  · rintro ⟨x', hx', rfl⟩
    have h1 : tau (num x') = x'.1 := congrArg Subtype.val (hgn x')
    obtain ⟨hcol, u, v, huv, hxuv⟩ := hx'
    have hlt : (num x' : ℕ) < c := (num x').isLt.trans_eq hc
    obtain ⟨⟨r, hr1, hr2, hr3⟩, r', hr1', hr2', hr3'⟩ := hs.kids (num x') hlt u v (by rw [h1, huv])
    -- the child is the node `num x`, since different numbers belong to different nodes
    have key : ∀ (r : ℕ × Rec) (w : RowTree (Fin D)), r ∈ O → r.2.2.1 = some (num x' : ℕ) →
        tau r.1 = ((tau (num x')).1, w) → x.1.2 = w →
        O[(num x : ℕ)].2.2.1 = some (num x' : ℕ) := by
      intro r w hrO hrp hrt hw
      have h2 : tau r.1 = tau (num x) := by
        rw [hrt, h1, hx]
        exact Prod.ext hcol hw.symm
      have h3 := hs.inj _ (hs.rcd r hrO).num _ hr.num h2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hrO
      rw [key_eq hs k hk] at h3
      subst h3
      exact hrp
    rcases hxuv with hxu | hxv
    · exact key r u hr1 hr2 hr3 hxu
    · exact key r' v hr1' hr2' hr3' hxv
  · rw [hr.row, hx]
    cases x.1.2 with
    | leaf i => simp [rowOf]
    | node u v => simp [rowOf]
  · have h1 := hr.expo
    rw [hx] at h1
    rw [← h1]
    subst hM
    rfl

end Nodes

variable {L : ℕ} {M : SparseRows}

/-- Without entries the matrix is zero. -/
theorem matrix_zero (hM : M.IsValid M.length C L (64 * h)) (h0 : entries M = []) (i : Fin M.length)
    (j : Fin C) : M.matrix M.length C i j = 0 := by
  obtain ⟨E, hE, hok⟩ := entries_ok hM
  rw [h0, List.map_eq_nil_iff] at hE
  by_contra hne
  obtain ⟨x, hx, -⟩ := hok.surj i j hne
  rw [hE] at hx
  simp at hx

/-- If `h = 0` or `L = 0`, then there are no entries: for `h = 0` an entry would be `±1`. -/
theorem entries_nil (hM : M.IsValid M.length C L (64 * h))
    (hA : ∀ j, ∑ i, |M.matrix M.length C i j| ≤ (2 ^ 16)⁻¹) (h0 : h = 0 ∨ L = 0) :
    entries M = [] := by
  rcases h0 with rfl | rfl
  · obtain ⟨E, hE, hok⟩ := entries_ok hM
    cases E with
    | nil => exact hE.symm
    | cons x E =>
      have h1 := hok.sq x List.mem_cons_self
      have h2 : x.2.1 = 0 := by simpa using hok.exp_le x List.mem_cons_self
      rw [h2, pow_zero, inv_one, ← sq_abs] at h1
      have h3 := (Finset.single_le_sum (f := fun i => |M.matrix M.length C i x.1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ x.2.2)).trans (hA x.1)
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [h1] at h4
      norm_num at h4
  · have h1 := length_entries_le (M := M) hM.row_length
    rw [Nat.mul_zero] at h1
    exact List.length_eq_zero_iff.1 (Nat.le_zero.1 h1)

/-- The number of entries has at most `3 h` binary digits. -/
theorem entries_length_le (hM : M.IsValid M.length C L (64 * h)) (hD : M.length ≤ 2 ^ h)
    (hC : C ≤ 2 ^ (2 * h)) : (entries M).length ≤ 2 ^ (3 * h) := by
  refine (length_entries_le (row_length_le hM)).trans ((Nat.mul_le_mul hD hC).trans (le_of_eq ?_))
  rw [← pow_add]
  congr 1
  ring

/-- The hypotheses on the input. -/
structure Valid (h L : ℕ) (M : SparseRows) (C : ℕ) : Prop where
  rows : M.IsValid M.length C L (64 * h)
  length_le : M.length ≤ 2 ^ h
  cols_le : C ≤ 2 ^ (2 * h)
  col_sum : ∀ j, ∑ i, |M.matrix M.length C i j| ≤ (2 ^ 16)⁻¹

theorem out_nil (h L C : ℕ) (h0 : entries M = []) : out (h, L, M, C) = [] := by
  unfold out
  split_ifs
  · rfl
  · dsimp only
    rw [h0]
    rfl

/-- The numbers of nodes that occur have at most `4 h` binary digits. -/
theorem two_mul_length_le (hV : Valid h L M C) (hne : entries M ≠ []) :
    1 ≤ h ∧ 1 ≤ L ∧ 2 * (entries M).length ≤ 2 ^ (4 * h) := by
  have h0 : ¬(h = 0 ∨ L = 0) := fun h0 => hne (entries_nil hV.rows hV.col_sum h0)
  have h1 := entries_length_le hV.rows hV.length_le hV.cols_le
  refine ⟨by omega, by omega, (Nat.mul_le_mul_left 2 h1).trans ?_⟩
  rw [← pow_succ']
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- The state after all steps, and the bounds for every step. -/
theorem run_spec (hV : Valid h L M C) (hne : entries M ≠ []) :
    ((leafRun h (entries M)).2 = (entries M).length ∧
      (leafRun h (entries M)).1.length = (entries M).length) ∧
    FoldDom (fun x : ℕ × State × Entry => step x.1 x.2.1) (fun x => StepDom x.1 x.2.1) h
      ((leafRun h (entries M)).1, [], (leafRun h (entries M)).2) (entries M) ∧
    ∃ (tau : ℕ → Fin C × RowTree (Fin M.length)) (O : List (ℕ × Rec)) (c : ℕ),
      run h (entries M) = ([], O, c) ∧ Inv h (M.matrix M.length C) tau ([], O, c) := by
  obtain ⟨-, -, hN⟩ := two_mul_length_le hV hne
  obtain ⟨h1, -, h3⟩ := leafRun_spec h (entries M) (by omega)
  have h4 : (leafRun h (entries M)).1.length = (entries M).length := by simpa using h3.length_eq
  obtain ⟨E, hE, hok⟩ := entries_ok hV.rows
  have hlen : E.length = (entries M).length := by rw [← hE, List.length_map]
  have hne' : E ≠ [] := fun h0 => hne (by rw [← hE, h0]; rfl)
  obtain ⟨tau, hs⟩ := inv_start hok hne' (by omega)
  rw [hE] at hs
  obtain ⟨⟨tau', g1⟩, g2, g3⟩ := steps_spec hV.col_sum hV.cols_le (entries M) tau _ hs h4 (by
    change (leafRun h (entries M)).2 + _ ≤ _
    omega)
  refine ⟨⟨h1, h4⟩, g3, tau', (run h (entries M)).2.1, (run h (entries M)).2.2, ?_, ?_⟩
  · exact Prod.ext g2 rfl
  · have e : run h (entries M) = ([], (run h (entries M)).2.1, (run h (entries M)).2.2) :=
      Prod.ext g2 rfl
    rw [← e]
    exact g1

/-- The output stores column trees. -/
theorem out_correct (hV : Valid h L M C) : ∃ tree : Fin C → Option (RowTree (Fin M.length)),
    (∀ j T, tree j = some T → IsColumnTree (fun i => M.matrix M.length C i j) T) ∧
    (∀ j, tree j = none ↔ ∀ i, M.matrix M.length C i j = 0) ∧
    ∀ X : CalcData (Fin M.length) (Fin C), X.M = M.matrix _ _ → X.tree = tree →
      Stores X (out (h, L, M, C)) := by
  by_cases hne : entries M = []
  · refine ⟨fun _ => none, fun j T hT => (Option.some_ne_none T hT.symm).elim,
      fun j => ⟨fun _ i => matrix_zero hV.rows hne i j,
      fun _ => rfl⟩, fun X _ hX => ?_⟩
    have hX0 : IsEmpty X.Node := ⟨fun x => by
      obtain ⟨T, hT, -⟩ := Lemma6_3.exists_tree x
      rw [hX] at hT
      cases hT⟩
    have hout : IsEmpty (Fin (out (h, L, M, C)).length) := by
      rw [out_nil h L C hne]
      exact Fin.isEmpty
    exact ⟨Equiv.equivOfIsEmpty _ _, fun x => hX0.elim x⟩
  · obtain ⟨-, -, tau, O, c, hrun, hs⟩ := run_spec hV hne
    obtain ⟨h1, h2, -⟩ := two_mul_length_le hV hne
    have hout : out (h, L, M, C) = O.map Prod.snd := by
      unfold out
      rw [ite_eq_right (by dsimp only; omega)]
      dsimp only
      rw [hrun]
    choose tree htree using exists_tree hs
    refine ⟨tree, fun j T hT => ?_, fun j => tree_none (htree j), fun X hM hX => ?_⟩
    · rcases htree j with ⟨g1, -⟩ | ⟨T', g1, g2, -⟩
      · rw [hT] at g1
        cases g1
      · rw [hT] at g1
        cases g1
        exact g2
    · rw [hout]
      exact stores hs hM fun j => by rw [hX]; exact htree j

end ColumnTrees

end MinCostFlowRandomizedNearLinear
