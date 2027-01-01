module

public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_6.Entries

/-!
# Lemma 6.6(c) and (d): the extended vectors
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma6_6

open RowTree Lemma6_3 Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
variable {X : CalcData R C} (hX : X.IsValid)
include hX

/-! ## Part (c) -/

/-- `p_x ŷ_x` is the sum of `M_{ij} y_i` over the leaves below `x`. -/
theorem p_mul_ext (y : R → ℝ) (x : X.Node) :
    X.p x * X.extRow y (.inr x) = ∑ i ∈ x.1.2.rows, X.M i x.1.1 * y i := by
  have h := (p_pos hX x).ne'
  simp only [CalcData.extRow]
  field_simp

/-- `Aᵀ ŷ` at an output. -/
theorem transpose_out (y : R → ℝ) (j : C) :
    ∑ x : X.Rows, X.A x (.inl j) * X.extRow y x = ∑ i, X.M i j * y i := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun i _ => by rw [A_inl_inl, zero_mul], zero_add]
  cases hT : X.tree j with
  | none =>
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro i _
      rw [(hX.tree_none j).1 hT i, zero_mul]
    · intro x _
      rw [A_not_root, zero_mul]
      rintro ⟨-, h⟩
      rw [hT] at h
      cases h
  | some T =>
    have hr : (j, T) ∈ X.nodes := mem_nodes.2 (nodesOf_some hT ▸ self_mem_nodes T)
    have hroot : X.IsRoot ⟨(j, T), hr⟩ j := ⟨rfl, hT⟩
    rw [Finset.sum_eq_single ⟨(j, T), hr⟩]
    · rw [A_root hroot, p_mul_ext hX]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have h0 : X.M i j = 0 :=
        not_not.1 fun h => hi ((tree_rows (hX.tree_some _ _ hT)).2 h)
      rw [h0, zero_mul]
    · intro x _ hx
      rw [A_not_root fun h => hx (root_unique h hroot), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- `Aᵀ ŷ` at a node. -/
theorem transpose_node (y : R → ℝ) (x : X.Node) :
    ∑ z : X.Rows, X.A z (.inr x) * X.extRow y z = 0 := by
  have hH := (H_pos hX).ne'
  have hp := (p_pos hX x).ne'
  rw [Fintype.sum_sum_type]
  rcases leaf_or_children hX x with ⟨i, hi⟩ | ⟨a, b, hab, hc, hr, hd⟩
  · -- At a leaf the entry of the input and the diagonal cancel.
    have h0 : X.M i x.1.1 ≠ 0 := entry_ne_zero hX x i (by simp [hi, rows])
    have h1 := p_mul_ext hX y x
    rw [hi, rows, Finset.sum_singleton, p_leaf hX x i hi] at h1
    have h2 : X.extRow y (.inr x) = SignType.sign (X.M i x.1.1) * y i := by
      refine mul_left_cancel₀ (abs_ne_zero.2 h0) (h1.trans ?_)
      rw [← mul_assoc, abs_mul_sign]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single x, A_leaf hi, A_diag, h2]
    · simp only [CalcData.extRow]
      field_simp
      ring
    · intro z _ hz
      rw [A_other hz, zero_mul]
      intro h
      have h := h.2
      rw [hi] at h
      exact not_leaf_parent h
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro k _ hk
      rw [A_not_leaf, zero_mul]
      exact fun h => hk (RowTree.leaf.inj (h.symm.trans hi))
    · exact fun h => absurd (Finset.mem_univ _) h
  · -- At another node the leaves are those of the two children.
    have hpa := (hc a).2 (.inl rfl)
    have hpb := (hc b).2 (.inr rfl)
    have hxa : x ≠ a := by
      rintro rfl
      exact parent_irrefl hX _ hpa
    have hxb : x ≠ b := by
      rintro rfl
      exact parent_irrefl hX _ hpb
    have hin : ∑ i, X.A (.inl i) (.inr x) * X.extRow y (.inl i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [A_not_leaf, zero_mul]
      intro h
      have h' := hpa.2
      rw [h] at h'
      exact not_leaf_parent h'
    have hsub : ∑ z : X.Node, X.A (.inr z) (.inr x) * X.extRow y (.inr z) =
        ∑ z ∈ ({x, a, b} : Finset X.Node), X.A (.inr z) (.inr x) * X.extRow y (.inr z) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rw [A_other hz.1 fun h => ?_, zero_mul]
      rcases (hc z).1 h with h | h
      · exact hz.2.1 h
      · exact hz.2.2 h
    have hsum : X.p x * X.extRow y (.inr x) =
        X.p a * X.extRow y (.inr a) + X.p b * X.extRow y (.inr b) := by
      rw [p_mul_ext hX, p_mul_ext hX, p_mul_ext hX, hr, Finset.sum_union hd, ← hpa.1, ← hpb.1]
    rw [hin, hsub, Finset.sum_insert (by simp [hxa, hxb]), Finset.sum_insert (by simp [hab]),
      Finset.sum_singleton, A_diag, A_parent hX hpa, A_parent hX hpb]
    calc 0 + (-(1 / 16) * X.extRow y (.inr x) + (X.p a / (16 * X.p x) * X.extRow y (.inr a) +
          X.p b / (16 * X.p x) * X.extRow y (.inr b)))
        = (X.p a * X.extRow y (.inr a) + X.p b * X.extRow y (.inr b) -
            X.p x * X.extRow y (.inr x)) / (16 * X.p x) := by
          field_simp
          ring
      _ = 0 := by rw [← hsum, sub_self, zero_div]

theorem transpose_ext (y : R → ℝ) : X.Aᵀ *ᵥ X.extRow y = Sum.elim (X.Mᵀ *ᵥ y) 0 := by
  funext c
  rcases c with j | x
  · exact transpose_out hX y j
  · exact transpose_node hX y x

/-- `A π̂` at an input. -/
theorem mul_input (π : C → ℝ) (i : R) :
    ∑ c : X.Cols, X.A (.inl i) c * X.extCol π c = X.H * ∑ j, X.M i j * π j := by
  have hH := (H_pos hX).ne'
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun j _ => by rw [A_inl_inl, zero_mul], zero_add]
  have h1 : ∀ x : X.Node, X.A (.inl i) (.inr x) * X.extCol π (.inr x) =
      (fun x : C × RowTree R => if x.2 = leaf i then X.H * (X.M i x.1 * π x.1) else 0) x.1 := by
    intro x
    by_cases h : x.1.2 = leaf i
    · simp only [h, ite_true]
      rw [A_leaf h]
      simp only [CalcData.extCol]
      rw [p_leaf hX x i h]
      conv_rhs => rw [← sign_mul_abs (X.M i x.1.1)]
      field_simp
    · simp only [h, ite_false]
      rw [A_not_leaf h, zero_mul]
  refine ((Finset.sum_congr rfl fun x _ => h1 x).trans (sum_node (X := X)
    fun x : C × RowTree R => if x.2 = leaf i then X.H * (X.M i x.1 * π x.1) else 0)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have h0 : X.M i j = 0 := by
      cases hT : X.tree j with
      | none => exact (hX.tree_none j).1 hT i
      | some T =>
        rw [nodesOf_some hT, leaf_mem_nodes, tree_rows (hX.tree_some _ _ hT)] at h
        exact not_not.1 h
    rw [h0, zero_mul, mul_zero]

/-- `A π̂` at a node. -/
theorem mul_node (π : C → ℝ) (x : X.Node) :
    ∑ c : X.Cols, X.A (.inr x) c * X.extCol π c = 0 := by
  rw [Fintype.sum_sum_type]
  rcases root_or_parent x with hr | ⟨y, hy⟩
  · rw [Finset.sum_eq_single x.1.1, Finset.sum_eq_single x, A_root hr, A_diag]
    · simp only [CalcData.extCol]
      ring
    · intro z _ hz
      rw [A_other hz.symm (root_no_parent hX hr), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro j _ hj
      rw [A_not_root fun h => hj h.1.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · have hxy : x ≠ y := by
      rintro rfl
      exact parent_irrefl hX _ hy
    have hp := (p_pos hX y).ne'
    have hsub : ∑ z : X.Node, X.A (.inr x) (.inr z) * X.extCol π (.inr z) =
        ∑ z ∈ ({x, y} : Finset X.Node), X.A (.inr x) (.inr z) * X.extCol π (.inr z) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rw [A_other (Ne.symm hz.1) fun h => hz.2 (node_parent_unique hX h hy), zero_mul]
    rw [Finset.sum_eq_zero fun j _ => by
        rw [A_not_root fun h => root_no_parent hX h hy, zero_mul],
      hsub, Finset.sum_pair hxy, A_diag, A_parent hX hy]
    simp only [CalcData.extCol, hy.1]
    field_simp
    ring

theorem mul_ext (π : C → ℝ) : X.A *ᵥ X.extCol π = Sum.elim (X.H • (X.M *ᵥ π)) 0 := by
  funext c
  rcases c with i | x
  · exact mul_input hX π i
  · exact mul_node hX π x

/-! ## Part (d) -/

/-- `‖ŷ‖₁ ≤ H ‖y‖₁ + 7 L ‖y‖₁ ≤ 8 H² ‖y‖₁`. -/
theorem ext_row_norm (y : R → ℝ) : ∑ x, |X.extRow y x| ≤ 8 * X.H ^ 2 * ∑ i, |y i| := by
  classical
  have hH := one_le_H hX
  have h1 : ∀ x : X.Node, |X.extRow y (.inr x)| ≤ (fun x : C × RowTree R =>
      ∑ i, if i ∈ x.2.rows then |y i| * (|X.M i x.1| / pOf (col X x.1) x.2) else 0) x.1 := by
    intro x
    have hp := p_pos hX x
    simp only [CalcData.extRow]
    rw [abs_mul, abs_of_pos (one_div_pos.2 hp), ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (one_div_pos.2 hp).le).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, p_eq]
    ring
  -- The sum over the tree of column `j` for one row, by Lemma 6.3(b).
  have h2 : ∀ i j, ∑ t ∈ nodesOf X j, (if i ∈ t.rows then
      |y i| * (|X.M i j| / pOf (col X j) t) else 0) ≤ if X.M i j ≠ 0 then 7 * |y i| else 0 := by
    intro i j
    cases hT : X.tree j with
    | none =>
      rw [nodesOf_none hT, Finset.sum_empty]
      split_ifs
      · positivity
      · exact le_rfl
    | some T =>
      have hc := hX.tree_some _ _ hT
      rw [nodesOf_some hT]
      split_ifs with h
      · rw [← Finset.sum_filter, ← Finset.mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (ratio_sum hX hT ((tree_rows hc).2 h)).le (abs_nonneg _)
      · refine (Finset.sum_eq_zero fun t ht => ?_).le
        rw [ite_eq_right fun hi => h ((tree_rows hc).1 (rows_subset ht hi))]
  have h3 : ∑ x : X.Node, |X.extRow y (.inr x)| ≤ 7 * X.L * ∑ i, |y i| := by
    refine ((Finset.sum_le_sum fun x _ => h1 x).trans (sum_node (X := X) fun x : C × RowTree R =>
      ∑ i, if i ∈ x.2.rows then |y i| * (|X.M i x.1| / pOf (col X x.1) x.2) else 0).le).trans ?_
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => h2 i j).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h4 : ((Finset.univ.filter fun j => X.M i j ≠ 0).card : ℝ) ≤ X.L := by
      have := hX.row_entries i
      exact_mod_cast (by convert this)
    calc _ ≤ (X.L : ℝ) * (7 * |y i|) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  have h5 : ∑ i, |X.extRow y (.inl i)| = X.H * ∑ i, |y i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [CalcData.extRow]
    rw [abs_mul, abs_of_pos (H_pos hX)]
  have h6 : (0 : ℝ) ≤ ∑ i, |y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h7 : X.H ≤ X.H ^ 2 := le_self_pow₀ hH (by norm_num)
  rw [Fintype.sum_sum_type, h5]
  calc _ ≤ X.H * ∑ i, |y i| + 7 * X.L * ∑ i, |y i| := by linarith
    _ = (X.H + 7 * X.L) * ∑ i, |y i| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [L_le_H_sq (X := X)]) h6

/-- `‖π̂‖₁ ≤ H² ‖π‖₁ (1 + 16 · 28 μ) ≤ (17/16) H² ‖π‖₁`. -/
theorem ext_col_norm (π : C → ℝ) :
    ∑ x, |X.extCol π x| ≤ 17 / 16 * X.H ^ 2 * ∑ j, |π j| := by
  have h1 : ∀ x : X.Node, |X.extCol π (.inr x)| = 16 * X.H ^ 2 * (|π x.1.1| * X.p x) := by
    intro x
    simp only [CalcData.extCol]
    rw [abs_mul, abs_of_nonneg (by have := (p_pos hX x).le; positivity)]
    ring
  have h2 : ∑ x : X.Node, |π x.1.1| * X.p x ≤ 28 * (2 ^ 16)⁻¹ * ∑ j, |π j| := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun x : X.Node => x.1.1), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : ∑ x : X.Node with x.1.1 = j, |π x.1.1| * X.p x =
        |π j| * ∑ x : X.Node with x.1.1 = j, X.p x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
    rw [h3, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (CalcData.lemma_6_3 hX j).2.2.trans
      (mul_le_mul_of_nonneg_left (hX.col_sum j) (by norm_num))
  have h4 : ∑ j, |X.extCol π (.inl j)| = X.H ^ 2 * ∑ j, |π j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [CalcData.extCol]
    rw [abs_mul, abs_of_nonneg (sq_nonneg X.H)]
  have h5 : (0 : ℝ) ≤ X.H ^ 2 * ∑ j, |π j| :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Fintype.sum_sum_type, h4, Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum]
  calc _ ≤ X.H ^ 2 * ∑ j, |π j| + 16 * X.H ^ 2 * (28 * (2 ^ 16)⁻¹ * ∑ j, |π j|) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * X.H ^ 2)
        linarith
    _ = (1 + 16 * 28 * (2 ^ 16)⁻¹) * (X.H ^ 2 * ∑ j, |π j|) := by ring
    _ ≤ 17 / 16 * (X.H ^ 2 * ∑ j, |π j|) := mul_le_mul_of_nonneg_right (by norm_num) h5
    _ = _ := by ring

end Lemma6_6

end MinCostFlowRandomizedNearLinear
