module

public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_3.Tree

/-!
# Lemma 6.3: helpers on the nodes of all trees

Sums over the nodes of all trees become sums over the columns and over the nodes of one tree.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma6_3

open RowTree

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
variable {X : CalcData R C}

/-- The nodes of the tree of column `j`. -/
def nodesOf (X : CalcData R C) (j : C) : Finset (RowTree R) :=
  (X.tree j).elim ∅ RowTree.nodes

omit [Fintype R] in
theorem mem_nodes {j : C} {t : RowTree R} : (j, t) ∈ X.nodes ↔ t ∈ nodesOf X j := by
  simp only [CalcData.nodes, Finset.mem_biUnion, Finset.mem_univ, true_and, nodesOf]
  constructor
  · rintro ⟨k, hk⟩
    cases h : X.tree k with
    | none => simp [h] at hk
    | some T =>
      simp only [h, Option.elim_some, Finset.mem_image, Prod.mk.injEq] at hk
      obtain ⟨x, hx, rfl, rfl⟩ := hk
      simpa [h] using hx
  · intro h
    refine ⟨j, ?_⟩
    cases hj : X.tree j with
    | none => simp [hj] at h
    | some T => simpa [hj] using h

omit [Fintype R] [Fintype C] [DecidableEq C] in
theorem nodesOf_some {j : C} {T : RowTree R} (h : X.tree j = some T) : nodesOf X j = T.nodes := by
  rw [nodesOf, h, Option.elim_some]

omit [Fintype R] [Fintype C] [DecidableEq C] in
theorem nodesOf_none {j : C} (h : X.tree j = none) : nodesOf X j = ∅ := by
  rw [nodesOf, h, Option.elim_none]

omit [Fintype R] in
/-- Every node lies in a tree. -/
theorem exists_tree (x : X.Node) : ∃ T, X.tree x.1.1 = some T ∧ x.1.2 ∈ T.nodes := by
  have hx : x.1.2 ∈ nodesOf X x.1.1 := mem_nodes.1 x.2
  cases h : X.tree x.1.1 with
  | none => simp [nodesOf_none h] at hx
  | some T => exact ⟨T, rfl, nodesOf_some h ▸ hx⟩

omit [Fintype R] in
/-- A sum over all nodes is a sum over the columns and the nodes of their trees. -/
theorem sum_node (f : C × RowTree R → ℝ) :
    ∑ x : X.Node, f x.1 = ∑ j, ∑ t ∈ nodesOf X j, f (j, t) := by
  rw [Finset.sum_coe_sort X.nodes f, Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1, x.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_nodes.1 hx⟩
  · intro x hx
    exact mem_nodes.2 (Finset.mem_sigma.1 hx).2
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

omit [Fintype R] in
/-- A sum over the nodes of the tree of column `j` with a property `P`. -/
theorem sum_node_col (j : C) (P : RowTree R → Prop) [DecidablePred P] (g : RowTree R → ℝ) :
    ∑ x : X.Node with x.1.1 = j ∧ P x.1.2, g x.1.2 = ∑ t ∈ nodesOf X j with P t, g t := by
  rw [Finset.sum_filter, sum_node (X := X) fun x => if x.1 = j ∧ P x.2 then g x.2 else 0,
    Finset.sum_eq_single j]
  · simp only [true_and, Finset.sum_filter]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The column `j` of `M`. -/
abbrev col (X : CalcData R C) (j : C) : R → ℝ :=
  fun i => X.M i j

omit [Fintype R] in
theorem p_eq (x : X.Node) : X.p x = pOf (col X x.1.1) x.1.2 := rfl

variable (hX : X.IsValid)
include hX

/-- The leaves below a node belong to nonzero entries. -/
theorem entry_ne_zero (x : X.Node) : ∀ i ∈ x.1.2.rows, X.M i x.1.1 ≠ 0 := by
  obtain ⟨T, hT, hx⟩ := exists_tree x
  intro i hi
  exact (tree_rows (hX.tree_some _ _ hT)).1 (rows_subset hx hi)

theorem p_pos (x : X.Node) : 0 < X.p x :=
  pOf_pos (entry_ne_zero hX x)

/-- Part (a) at a leaf. -/
theorem p_leaf (x : X.Node) (i : R) (h : x.1.2 = leaf i) : X.p x = |X.M i x.1.1| := by
  have h0 : X.M i x.1.1 ≠ 0 := entry_ne_zero hX x i (by simp [h, rows])
  rw [CalcData.p, h, RowTree.mass, rows, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
  exact up_eq (hX.entry i _ h0)

/-- Part (a) at a root. The bound holds at every node. -/
theorem p_le (x : X.Node) : X.p x ≤ (2 ^ 16)⁻¹ := by
  refine up_le ⟨-16, by norm_num⟩ (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
  have h1 : ∑ i ∈ x.1.2.rows, |X.M i x.1.1| ≤ (2 ^ 16)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans
      (hX.col_sum _)
  calc x.1.2.mass (fun i => X.M i x.1.1) = ∑ i ∈ x.1.2.rows, |X.M i x.1.1| ^ 2 :=
        Finset.sum_congr rfl fun i _ => (sq_abs _).symm
    _ ≤ (∑ i ∈ x.1.2.rows, |X.M i x.1.1|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1 2

omit [DecidableEq C] in
/-- Part (b) for the nodes of one tree. -/
theorem ratio_sum {j : C} {T : RowTree R} (hT : X.tree j = some T) {i : R} (hi : i ∈ T.rows) :
    ∑ x ∈ T.nodes with i ∈ x.rows, |X.M i j| / pOf (col X j) x < 7 := by
  have hc := hX.tree_some _ _ hT
  exact (path_sum_le (v := col X j) (tree_nodup hc) (tree_huff hc) hi
    fun i hi => (tree_rows hc).1 hi).trans_lt (half_sum_lt _)

end Lemma6_3

end MinCostFlowRandomizedNearLinear
