module

public import Mathlib.Analysis.Normed.Group.Constructions
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_3.Nodes

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

variable {X : CalcData R C} (hX : X.IsValid)

include hX

/-- **Lemma 6.3.** For the tree of a column `j`: (a) `p_x = |M_{ij}|` at the leaf of `M_{ij}`, and
`p_x ≤ μ = 2^-16` at the root. (b) `∑ |M_{ij}| / p_x < 7` over the nodes `x` above the leaf of `M_{ij}`.
(c) The sum of `p_x` over the tree is at most `28 ∑_i |M_{ij}|`. -/
theorem lemma_6_3 (j : C) :
    ((∀ (x : X.Node) i, x.1.1 = j → x.1.2 = .leaf i → X.p x = |X.M i j|) ∧
      ∀ x : X.Node, X.IsRoot x j → X.p x ≤ (2 ^ 16)⁻¹) ∧
    (∀ i, X.M i j ≠ 0 → ∑ x : X.Node with x.1.1 = j ∧ i ∈ x.1.2.rows, |X.M i j| / X.p x < 7) ∧
    ∑ x : X.Node with x.1.1 = j, X.p x ≤ 28 * ∑ i, |X.M i j| := by
  refine ⟨⟨?_, fun x _ => Lemma6_3.p_le hX x⟩, ?_, ?_⟩
  · rintro x i rfl hx
    exact Lemma6_3.p_leaf hX x i hx
  · intro i hi
    cases hT : X.tree j with
    | none => exact absurd ((hX.tree_none j).1 hT i) hi
    | some T =>
      have h1 : ∑ x : X.Node with x.1.1 = j ∧ i ∈ x.1.2.rows, |X.M i j| / X.p x =
          ∑ x : X.Node with x.1.1 = j ∧ i ∈ x.1.2.rows,
            |X.M i j| / Lemma6_3.pOf (Lemma6_3.col X j) x.1.2 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Lemma6_3.p_eq, (Finset.mem_filter.1 hx).2.1]
      rw [h1, Lemma6_3.sum_node_col j (fun t => i ∈ t.rows)
        fun t => |X.M i j| / Lemma6_3.pOf (Lemma6_3.col X j) t, Lemma6_3.nodesOf_some hT]
      exact Lemma6_3.ratio_sum hX hT ((Lemma6_3.tree_rows (hX.tree_some _ _ hT)).2 hi)
  · have h1 : ∑ x : X.Node with x.1.1 = j, X.p x =
        ∑ t ∈ Lemma6_3.nodesOf X j, Lemma6_3.pOf (Lemma6_3.col X j) t := by
      have h2 := Lemma6_3.sum_node_col (X := X) j (fun _ => True)
        (Lemma6_3.pOf (Lemma6_3.col X j))
      simp only [and_true, Finset.filter_true] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Lemma6_3.p_eq, (Finset.mem_filter.1 hx).2]
    rw [h1]
    cases hT : X.tree j with
    | none =>
      rw [Lemma6_3.nodesOf_none hT, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    | some T =>
      have hc := hX.tree_some _ _ hT
      rw [Lemma6_3.nodesOf_some hT]
      refine (Lemma6_3.sum_pOf_le (fun i hi => (Lemma6_3.tree_rows hc).1 hi)
        fun i hi => (Lemma6_3.ratio_sum hX hT hi).le).trans ?_
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => abs_nonneg _) (by norm_num)

end CalcData

end MinCostFlowRandomizedNearLinear
