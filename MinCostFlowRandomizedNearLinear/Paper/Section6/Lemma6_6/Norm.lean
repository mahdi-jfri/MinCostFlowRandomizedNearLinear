module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_6.Count

/-!
# Lemma 6.6(b): the norm of the enlarged matrix
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma6_6

open RowTree Lemma6_3 Matrix

open Classical in
/-- A matrix with entries of magnitude at most `b`, at most `r` nonzero entries in a row and at most
`k` in a column has squared norm at most `b² r k`, by the Cauchy–Schwarz inequality in each row. -/
theorem sparse_norm {I J : Type*} [Fintype I] [Fintype J] (B : Matrix I J ℝ) (b : ℝ) (r k : ℕ)
    (hb : ∀ i j, |B i j| ≤ b) (hr : ∀ i, (Finset.univ.filter fun j => B i j ≠ 0).card ≤ r)
    (hk : ∀ j, (Finset.univ.filter fun i => B i j ≠ 0).card ≤ k) (v : J → ℝ) :
    ∑ i, (B *ᵥ v) i ^ 2 ≤ b ^ 2 * r * k * ∑ j, v j ^ 2 := by
  have h1 : ∀ i, (B *ᵥ v) i ^ 2 ≤ b ^ 2 * r * ∑ j, if B i j ≠ 0 then v j ^ 2 else 0 := by
    intro i
    have h2 : (B *ᵥ v) i = ∑ j with B i j ≠ 0, B i j * v j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have h0 : B i j = 0 := not_not.1 fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [h0, zero_mul]
    rw [h2, ← Finset.sum_filter]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc ∑ j with B i j ≠ 0, B i j ^ 2 ≤ ∑ j with B i j ≠ 0, b ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb i j) 2
      _ = (Finset.univ.filter fun j => B i j ≠ 0).card * b ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ r * b ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hr i) (sq_nonneg _)
      _ = b ^ 2 * r := mul_comm _ _
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, mul_assoc (b ^ 2 * r)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk j) (sq_nonneg _)

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
variable {X : CalcData R C} (hX : X.IsValid)
include hX

theorem entry_input_le (i : R) (c : X.Cols) : |X.A (.inl i) c| ≤ 1 / (16 * X.H) := by
  have hH := H_pos hX
  rcases c with j | x
  · rw [A_inl_inl, abs_zero]
    positivity
  · by_cases h : x.1.2 = leaf i
    · rw [A_leaf h, abs_div, abs_of_pos (by positivity : 0 < 16 * X.H)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rcases SignType.sign (X.M i x.1.1) with _ | _ | _ <;> simp
    · rw [A_not_leaf h, abs_zero]
      positivity

/-- Every entry in the row of a node is at most `1/16` in magnitude, since `p_x ≤ p_{x'}` for a parent
`x'` and roots have `p_x ≤ 2^-16`. -/
theorem entry_node_le (x : X.Node) (c : X.Cols) : |X.A (.inr x) c| ≤ 1 / 16 := by
  have hx := p_pos hX x
  rcases c with j | y
  · by_cases h : X.IsRoot x j
    · rw [A_root h, abs_of_pos hx]
      exact (p_le hX x).trans (by norm_num)
    · rw [A_not_root h, abs_zero]
      norm_num
  · by_cases hxy : x = y
    · rw [← hxy, A_diag, abs_neg, abs_of_pos (by norm_num)]
    · by_cases h : X.IsParent y x
      · have hy := p_pos hX y
        have hle : X.p x ≤ X.p y := by
          rw [p_eq, p_eq, ← h.1]
          exact pOf_mono _ (child_rows h.2)
        rw [A_parent hX h, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      · rw [A_other hxy h, abs_zero]
        norm_num

/-- The part of `A` on the inputs has norm at most `1/16`. -/
theorem norm_inputs_le (v : X.Cols → ℝ) :
    ∑ i, (X.A *ᵥ v) (.inl i) ^ 2 ≤ (1 / 16) ^ 2 * ∑ c, v c ^ 2 := by
  classical
  have hv : 0 ≤ ∑ c, v c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH := H_pos hX
  have h1 := sparse_norm (fun i c => X.A (.inl i) c) (1 / (16 * X.H)) X.L 1 (entry_input_le hX)
    (fun i => by convert card_row_input hX i) (fun c => by convert card_col_inputs c) v
  have h2 : (1 / (16 * X.H)) ^ 2 * X.L * (1 : ℕ) ≤ (1 / 16) ^ 2 := by
    rw [Nat.cast_one, mul_one, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc 1 ^ 2 * (X.L : ℝ) ≤ X.H ^ 2 := by rw [one_pow, one_mul]; exact L_le_H_sq (X := X)
      _ = _ := by ring
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hv)

/-- The remaining part of `A`, on the nodes, has norm at most `√6/16 ≤ 3/16`. -/
theorem norm_nodes_le (v : X.Cols → ℝ) :
    ∑ x, (X.A *ᵥ v) (.inr x) ^ 2 ≤ (3 / 16) ^ 2 * ∑ c, v c ^ 2 := by
  classical
  have hv : 0 ≤ ∑ c, v c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := sparse_norm (fun x c => X.A (.inr x) c) (1 / 16) 2 3 (entry_node_le hX)
    (fun x => by convert card_row_node hX x) (fun c => by
      refine le_trans ?_ (card_col hX c)
      refine Finset.card_le_card_of_injOn Sum.inr ?_ Sum.inr_injective.injOn
      intro x hx
      simpa using hx) v
  have h2 : ((1 / 16 : ℝ)) ^ 2 * (2 : ℕ) * (3 : ℕ) ≤ (3 / 16) ^ 2 := by norm_num
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hv)

omit hX in
/-- The triangle inequality: if the two parts of a vector have norms at most `a t` and `b t`, then the
vector has norm at most `(a + b) t`. -/
theorem norm_add_parts {I J : Type*} [Fintype I] [Fintype J] (u : I ⊕ J → ℝ) {a b S : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : 0 ≤ S) (h1 : ∑ i, u (.inl i) ^ 2 ≤ a ^ 2 * S)
    (h2 : ∑ j, u (.inr j) ^ 2 ≤ b ^ 2 * S) : ∑ x, u x ^ 2 ≤ (a + b) ^ 2 * S := by
  let u₁ : EuclideanSpace ℝ (I ⊕ J) := WithLp.toLp 2 (Sum.elim (fun i => u (.inl i)) 0)
  let u₂ : EuclideanSpace ℝ (I ⊕ J) := WithLp.toLp 2 (Sum.elim 0 fun j => u (.inr j))
  have hu : ∑ x, u x ^ 2 = ‖u₁ + u₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with i | j <;> simp [u₁, u₂]
  have hn₁ : ‖u₁‖ ≤ a * √S := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hS, Fintype.sum_sum_type]
    simpa [u₁] using h1
  have hn₂ : ‖u₂‖ ≤ b * √S := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hS, Fintype.sum_sum_type]
    simpa [u₂] using h2
  have h3 : ‖u₁ + u₂‖ ≤ (a + b) * √S := by
    rw [add_mul]
    exact (norm_add_le u₁ u₂).trans (add_le_add hn₁ hn₂)
  rw [hu]
  calc ‖u₁ + u₂‖ ^ 2 ≤ ((a + b) * √S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = (a + b) ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS]

/-- The two bounds add up to `1/16 + 3/16 = 1/4`. -/
theorem norm_le (v : X.Cols → ℝ) :
    ∑ x, (X.A *ᵥ v) x ^ 2 ≤ (1 / 4) ^ 2 * ∑ c, v c ^ 2 := by
  have h := norm_add_parts (X.A *ᵥ v) (by norm_num) (by norm_num)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (norm_inputs_le hX v) (norm_nodes_le hX v)
  norm_num at h ⊢
  exact h

end Lemma6_6

end MinCostFlowRandomizedNearLinear
