module

public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_6.Entries

/-!
# Lemma 6.6(a): the number of positions and of nonzero entries
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma6_6

open RowTree Lemma6_3

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
variable {X : CalcData R C} (hX : X.IsValid)
include hX

/-- The trees have at most `L D` leaves in total, so they have at most `2 L D` nodes. -/
theorem card_node : (Fintype.card X.Node : ℝ) ≤ 2 * (X.L * X.D) := by
  classical
  have h1 : (Fintype.card X.Node : ℝ) = ∑ j, ((nodesOf X j).card : ℝ) := by
    have := sum_node (X := X) fun _ => 1
    simpa using this
  have h2 : ∀ j, (nodesOf X j).card ≤ 2 * ∑ i, if X.M i j ≠ 0 then 1 else 0 := by
    intro j
    cases hT : X.tree j with
    | none => simp [nodesOf_none hT]
    | some T =>
      have h3 := card_nodes T
      rw [tree_leaves (hX.tree_some _ _ hT), Finset.card_val, Finset.card_filter] at h3
      rw [nodesOf_some hT]
      omega
  have h4 : ∑ j, (nodesOf X j).card ≤ 2 * (X.L * X.D) := by
    calc ∑ j, (nodesOf X j).card ≤ ∑ j, 2 * ∑ i, (if X.M i j ≠ 0 then 1 else 0) :=
          Finset.sum_le_sum fun j _ => h2 j
      _ = 2 * ∑ i, (Finset.univ.filter fun j => X.M i j ≠ 0).card := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.card_filter]
      _ ≤ 2 * ∑ _i : R, X.L := by
          refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i _ => ?_)
          convert hX.row_entries i
      _ = 2 * (X.L * Fintype.card R) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm X.L]
      _ ≤ 2 * (X.L * X.D) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hX.rows_le)
  rw [h1]
  exact_mod_cast h4

/-- There are at most `D + 5 L D ≤ 6 H² D` positions. -/
theorem card_pos : (Fintype.card X.Pos : ℝ) ≤ 6 * X.H ^ 2 * X.D := by
  have h1 := card_node hX
  have h2 : (Fintype.card R : ℝ) ≤ X.D := by exact_mod_cast hX.rows_le
  have h3 : (Fintype.card C : ℝ) ≤ X.L * X.D := by exact_mod_cast hX.cols_le
  have hD : (0 : ℝ) ≤ X.D := Nat.cast_nonneg _
  have h4 : (X.D : ℝ) ≤ X.L * X.D :=
    le_mul_of_one_le_left hD (by exact_mod_cast hX.L_range.1)
  have h5 : (X.L : ℝ) * X.D ≤ X.H ^ 2 * X.D := mul_le_mul_of_nonneg_right (L_le_H_sq (X := X)) hD
  simp only [CalcData.Pos, CalcData.Rows, CalcData.Cols, Fintype.card_sum, Nat.cast_add]
  linarith

omit hX in
open Classical in
/-- A column of `A` has at most one nonzero entry from the inputs. -/
theorem card_col_inputs (c : X.Cols) :
    (Finset.univ.filter fun i => X.A (.inl i) c ≠ 0).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi k hk => ?_
  have hi := (Finset.mem_filter.1 hi).2
  have hk := (Finset.mem_filter.1 hk).2
  rcases c with j | x
  · exact absurd (A_inl_inl i j) hi
  · exact RowTree.leaf.inj ((leaf_of_ne_zero hi).symm.trans (leaf_of_ne_zero hk))

open Classical in
/-- A column of `A` has at most three nonzero entries: that of an output only the root, that of a leaf
the diagonal and an input, and that of any other node the diagonal and its two children. -/
theorem card_col (c : X.Cols) : (Finset.univ.filter fun x => X.A x c ≠ 0).card ≤ 3 := by
  rcases c with j | x
  · refine (Finset.card_le_one.2 fun y hy z hz => ?_).trans (by norm_num)
    have hy := (Finset.mem_filter.1 hy).2
    have hz := (Finset.mem_filter.1 hz).2
    rcases y with i | y
    · exact absurd (A_inl_inl i j) hy
    rcases z with i | z
    · exact absurd (A_inl_inl i j) hz
    exact congrArg Sum.inr (root_unique (root_of_ne_zero hy) (root_of_ne_zero hz))
  · rcases leaf_or_children hX x with ⟨i, hi⟩ | ⟨y, z, -, hc, hr, -⟩
    · refine (Finset.card_le_card (t := {.inl i, .inr x}) fun w hw => ?_).trans
        (Finset.card_le_two.trans (by norm_num))
      have hw := (Finset.mem_filter.1 hw).2
      rcases w with k | w
      · rw [RowTree.leaf.inj (hi.symm.trans (leaf_of_ne_zero hw))]
        simp
      · by_cases h : w = x
        · simp [h]
        · have hp := (parent_of_ne_zero hw h).2
          rw [hi] at hp
          exact absurd hp not_leaf_parent
    · refine (Finset.card_le_card (t := {.inr x, .inr y, .inr z}) fun w hw => ?_).trans
        Finset.card_le_three
      have hw := (Finset.mem_filter.1 hw).2
      rcases w with k | w
      · -- A leaf has no children.
        have hp := ((hc y).2 (.inl rfl)).2
        rw [leaf_of_ne_zero hw] at hp
        exact absurd hp not_leaf_parent
      · by_cases h : w = x
        · simp [h]
        · rcases (hc w).1 (parent_of_ne_zero hw h) with rfl | rfl <;> simp

open Classical in
/-- An input has one entry for every nonzero entry of its row in `M`. -/
theorem card_row_input (i : R) :
    (Finset.univ.filter fun c => X.A (.inl i) c ≠ 0).card ≤ X.L := by
  have h0 : (Finset.univ.filter fun j => X.M i j ≠ 0).card ≤ X.L := by
    convert hX.row_entries i
  refine le_trans (Finset.card_le_card_of_injOn (Sum.elim id fun x => x.1.1) ?_ ?_) h0
  · intro c hc
    have hc := (Finset.mem_filter.1 hc).2
    rcases c with j | x
    · exact absurd (A_inl_inl i j) hc
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      exact entry_ne_zero hX x i (by rw [leaf_of_ne_zero hc]; simp [rows])
  · intro c hc d hd hcd
    have hc := (Finset.mem_filter.1 hc).2
    have hd := (Finset.mem_filter.1 hd).2
    rcases c with j | x
    · exact absurd (A_inl_inl i j) hc
    rcases d with j | y
    · exact absurd (A_inl_inl i j) hd
    exact congrArg Sum.inr (Subtype.ext (Prod.ext hcd
      ((leaf_of_ne_zero hc).trans (leaf_of_ne_zero hd).symm)))

open Classical in
/-- The row of a node has the diagonal entry and one entry for its parent or its output. -/
theorem card_row_node (x : X.Node) :
    (Finset.univ.filter fun c => X.A (.inr x) c ≠ 0).card ≤ 2 := by
  have h1 : ((Finset.univ.filter fun c => X.A (.inr x) c ≠ 0).erase (.inr x)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun c hc d hd => ?_
    obtain ⟨hcx, hc⟩ := Finset.mem_erase.1 hc
    obtain ⟨hdx, hd⟩ := Finset.mem_erase.1 hd
    have hc := (Finset.mem_filter.1 hc).2
    have hd := (Finset.mem_filter.1 hd).2
    have par : ∀ y : X.Node, (Sum.inr y : X.Cols) ≠ .inr x → X.A (.inr x) (.inr y) ≠ 0 →
        X.IsParent y x := fun y hy h => parent_of_ne_zero h fun h' => hy (congrArg _ h'.symm)
    rcases c with j | y <;> rcases d with k | z
    · exact congrArg Sum.inl ((root_of_ne_zero hc).1.symm.trans (root_of_ne_zero hd).1)
    · exact absurd (par z hdx hd) (root_no_parent hX (root_of_ne_zero hc))
    · exact absurd (par y hcx hc) (root_no_parent hX (root_of_ne_zero hd))
    · exact congrArg Sum.inr (node_parent_unique hX (par y hcx hc) (par z hdx hd))
  have h2 := Finset.pred_card_le_card_erase
    (s := Finset.univ.filter fun c => X.A (.inr x) c ≠ 0) (a := .inr x)
  omega

end Lemma6_6

end MinCostFlowRandomizedNearLinear
