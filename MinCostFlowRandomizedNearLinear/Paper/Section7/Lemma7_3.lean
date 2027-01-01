module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import MinCostFlowRandomizedNearLinear.Paper.Section7Defs

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [Fintype C]

namespace BoxData

variable (X : BoxData R C)

/-! ### Rounding -/

omit [Fintype R] [Fintype C] in
theorem Δ_pos : 0 < X.Δ := by
  unfold Δ; positivity

omit [Fintype R] [Fintype C] in
theorem onGrid_toZero (x : ℝ) : OnGrid X.Δ (X.toZero x) := by
  unfold toZero; split_ifs <;> exact ⟨_, rfl⟩

omit [Fintype R] [Fintype C] in
theorem onGrid_roundUp (x : ℝ) : OnGrid X.Δ (X.roundUp x) := ⟨_, rfl⟩

omit [Fintype R] [Fintype C] in
theorem onGrid_roundDown (x : ℝ) : OnGrid X.Δ (X.roundDown x) := ⟨_, rfl⟩

omit [Fintype R] [Fintype C] in
theorem roundDown_le (x : ℝ) : X.roundDown x ≤ x :=
  (le_div_iff₀ X.Δ_pos).1 (Int.floor_le _)

omit [Fintype R] [Fintype C] in
theorem lt_roundDown_add (x : ℝ) : x < X.roundDown x + X.Δ := by
  have h := (div_lt_iff₀ X.Δ_pos).1 (Int.lt_floor_add_one (x / X.Δ))
  unfold roundDown; linarith

omit [Fintype R] [Fintype C] in
theorem le_roundUp (x : ℝ) : x ≤ X.roundUp x :=
  (div_le_iff₀ X.Δ_pos).1 (Int.le_ceil _)

omit [Fintype R] [Fintype C] in
theorem roundUp_lt_add (x : ℝ) : X.roundUp x < x + X.Δ := by
  have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (x / X.Δ)) X.Δ_pos
  rw [add_mul, div_mul_cancel₀ _ X.Δ_pos.ne', one_mul] at h
  exact h

omit [Fintype R] [Fintype C] in
/-- A grid point below `x` is also below the rounded value of `x`. -/
theorem le_roundDown {g x : ℝ} (hg : OnGrid X.Δ g) (h : g ≤ x) : g ≤ X.roundDown x := by
  obtain ⟨a, rfl⟩ := hg
  refine mul_le_mul_of_nonneg_right ?_ X.Δ_pos.le
  exact_mod_cast Int.le_floor.2 ((le_div_iff₀ X.Δ_pos).2 h)

omit [Fintype R] [Fintype C] in
theorem roundUp_le {g x : ℝ} (hg : OnGrid X.Δ g) (h : x ≤ g) : X.roundUp x ≤ g := by
  obtain ⟨a, rfl⟩ := hg
  refine mul_le_mul_of_nonneg_right ?_ X.Δ_pos.le
  exact_mod_cast Int.ceil_le.2 ((div_le_iff₀ X.Δ_pos).2 h)

omit [Fintype R] [Fintype C] in
theorem toZero_of_nonneg {x : ℝ} (h : 0 ≤ x) : X.toZero x = X.roundDown x := ite_eq_left h

omit [Fintype R] [Fintype C] in
theorem toZero_of_neg {x : ℝ} (h : x < 0) : X.toZero x = X.roundUp x := ite_eq_right h.not_ge

omit [Fintype R] [Fintype C] in
theorem onGrid_zero : OnGrid X.Δ 0 := ⟨0, by simp⟩

omit [Fintype R] [Fintype C] in
theorem abs_toZero_sub_le (x : ℝ) : |X.toZero x - x| ≤ X.Δ := by
  rw [abs_le]
  rcases le_or_gt 0 x with h | h
  · rw [X.toZero_of_nonneg h]
    constructor <;> linarith [X.roundDown_le x, X.lt_roundDown_add x, X.Δ_pos]
  · rw [X.toZero_of_neg h]
    constructor <;> linarith [X.le_roundUp x, X.roundUp_lt_add x, X.Δ_pos]

omit [Fintype R] [Fintype C] in
theorem abs_toZero_le (x : ℝ) : |X.toZero x| ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [X.toZero_of_nonneg h, abs_of_nonneg h, abs_of_nonneg (X.le_roundDown X.onGrid_zero h)]
    exact X.roundDown_le x
  · rw [X.toZero_of_neg h, abs_of_neg h, abs_of_nonpos (X.roundUp_le X.onGrid_zero h.le)]
    exact neg_le_neg (X.le_roundUp x)

omit [Fintype R] [Fintype C] in
/-- Rounding toward zero stays in an interval around zero. -/
theorem toZero_mem {l h x : ℝ} (hl : l ≤ 0) (hh : 0 ≤ h) (h1 : l ≤ x) (h2 : x ≤ h) :
    l ≤ X.toZero x ∧ X.toZero x ≤ h := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [X.toZero_of_nonneg h0]
    exact ⟨hl.trans (X.le_roundDown X.onGrid_zero h0), (X.roundDown_le x).trans h2⟩
  · rw [X.toZero_of_neg h0]
    exact ⟨h1.trans (X.le_roundUp x), (X.roundUp_le X.onGrid_zero h0.le).trans hh⟩

omit [Fintype R] [Fintype C] in
/-- Rounding toward zero does not change a grid point. -/
theorem toZero_of_onGrid {x : ℝ} (h : OnGrid X.Δ x) : X.toZero x = x := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [X.toZero_of_nonneg h0]
    exact (X.roundDown_le x).antisymm (X.le_roundDown h le_rfl)
  · rw [X.toZero_of_neg h0]
    exact (X.roundUp_le h le_rfl).antisymm (X.le_roundUp x)

/-! ### The matrices `A` and `B` -/

omit [Fintype R] [Fintype C] in
theorem B_apply (i : R) (j : C ⊕ C) : X.B i j = |X.A i j| := rfl

omit [Fintype R] [Fintype C] in
theorem B_nonneg (i : R) (j : C ⊕ C) : 0 ≤ X.B i j := abs_nonneg _

omit [Fintype R] [Fintype C] in
theorem B_eq (i : R) (j : C) : X.B i (.inl j) = |X.M i j| ∧ X.B i (.inr j) = |X.M i j| := by
  constructor
  · rfl
  · change |(-X.M) i j| = _
    rw [Matrix.neg_apply, abs_neg]

/-- The columns of `B` have sums at most `μ`. -/
theorem B_col_sum {X : BoxData R C} (hX : X.IsValid) (j : C ⊕ C) :
    ∑ i, X.B i j ≤ (2 ^ 16)⁻¹ := by
  rcases j with j | j
  · simpa only [(X.B_eq _ j).1] using hX.col_sum j
  · simpa only [(X.B_eq _ j).2] using hX.col_sum j

omit [Fintype C] in
/-- `|Aᵀ u| ≤ Bᵀ |u|`. -/
theorem abs_A_transpose_mulVec_le (u : R → ℝ) (j : C ⊕ C) :
    |(X.Aᵀ *ᵥ u) j| ≤ ∑ i, X.B i j * |u i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]; rfl

/-- If all entries of `u` have magnitude at most `r`, then those of `Aᵀ u` are at most `μ r`. -/
theorem abs_A_transpose_mulVec_le_of_le {X : BoxData R C} (hX : X.IsValid) {u : R → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ i, |u i| ≤ r) (j : C ⊕ C) :
    |(X.Aᵀ *ᵥ u) j| ≤ (2 ^ 16)⁻¹ * r :=
  calc |(X.Aᵀ *ᵥ u) j| ≤ ∑ i, X.B i j * |u i| := X.abs_A_transpose_mulVec_le u j
    _ ≤ ∑ i, X.B i j * r :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (X.B_nonneg i j)
    _ = (∑ i, X.B i j) * r := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (B_col_sum hX j) hr

omit [Fintype R] in
theorem stepSize_eq (p : C ⊕ C → ℝ) (i : R) : X.stepSize p i = 1 + ∑ j, X.B i j * p j := rfl

omit [Fintype R] in
theorem one_le_stepSize {p : C ⊕ C → ℝ} (hp : ∀ j, 0 < p j) (i : R) : 1 ≤ X.stepSize p i := by
  rw [stepSize_eq]
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (X.B_nonneg i j) (hp j).le
  linarith

/-! ### One pass -/

omit [Fintype R] [Fintype C] in
theorem InBox.abs_le {X : BoxData R C} (hX : ∀ i, -(1 / 2) ≤ X.lo i ∧ X.lo i ≤ 0 ∧
    0 ≤ X.hi i ∧ X.hi i ≤ 1 / 2) {y : R → ℝ} (hy : X.InBox y) (i : R) : |y i| ≤ 1 / 2 := by
  rw [_root_.abs_le]; have := hX i; have := hy i; constructor <;> linarith

/-- The point `y` of a pass lies in the box. -/
theorem inBox_passY {X : BoxData R C} (hX : X.IsValid) (s : BoxState R C) :
    X.InBox (X.passY s) := by
  intro i
  obtain ⟨-, h1, h2, -⟩ := hX.box i
  exact X.toZero_mem h1 h2 (le_max_left _ _) (max_le (h1.trans h2) (min_le_left _ _))

/-- The new average of a pass lies in the box. -/
theorem inBox_pass_ybar {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C}
    (hs : X.InBox s.ybar) : X.InBox (X.pass s).ybar := by
  have hθ : 0 < X.θ := lt_of_lt_of_le (by positivity) hX.le_θ
  intro i
  have hy := inBox_passY hX s i
  have hb := hs i
  have h1 : X.lo i ≤ (s.ybar i + X.θ * X.passY s i) / (1 + X.θ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hy.1 hθ.le]
  have h2 : (s.ybar i + X.θ * X.passY s i) / (1 + X.θ) ≤ X.hi i := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hy.2 hθ.le]
  change _ ≤ ite _ _ _ ∧ ite _ _ _ ≤ _
  split_ifs
  · exact ⟨X.le_roundDown (hX.box_grid i).1 h1, (X.roundDown_le _).trans h2⟩
  · exact ⟨h1.trans (X.le_roundUp _), X.roundUp_le (hX.box_grid i).2 h2⟩

/-- `|q_j| ≤ μ`. -/
theorem abs_passQ_le {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C}
    (hs : X.InBox s.ybar) (j : C ⊕ C) : |X.passQ s j| ≤ (2 ^ 16)⁻¹ := by
  refine (abs_A_transpose_mulVec_le_of_le hX zero_le_one (fun i => ?_) j).trans (mul_one _).le
  have h1 := InBox.abs_le hX.box (inBox_passY hX s) i
  have h2 := InBox.abs_le hX.box hs i
  rw [abs_le] at *
  rw [Pi.sub_apply]; constructor <;> linarith

/-- `p' ≥ (1 - μ) p`. -/
theorem le_pass_p {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C}
    (hs : X.InBox s.ybar) (hp : ∀ j, 0 < s.p j) (j : C ⊕ C) :
    (1 - (2 ^ 16)⁻¹) * s.p j ≤ (X.pass s).p j := by
  refine le_trans ?_ (X.le_roundUp _)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hp j).le
  have := (abs_le.1 (abs_passQ_le hX hs j)).2
  linarith [sq_nonneg (X.passQ s j)]

/-- `a' ≥ (1 - μ) a`. -/
theorem le_pass_stepSize {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C}
    (hs : X.InBox s.ybar) (hp : ∀ j, 0 < s.p j) (i : R) :
    (1 - (2 ^ 16)⁻¹) * X.stepSize s.p i ≤ X.stepSize (X.pass s).p i := by
  have h : (1 - (2 ^ 16)⁻¹) * ∑ j, X.B i j * s.p j ≤ ∑ j, X.B i j * (X.pass s).p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_pass_p hX hs hp j) (X.B_nonneg i j)
  rw [stepSize_eq, stepSize_eq, mul_add]
  refine add_le_add ?_ h
  norm_num

/-- The induction of Lemma 7.3: the claims at the start of a pass. -/
theorem stateAt_ranges {X : BoxData R C} (hX : X.IsValid) (t : ℕ) :
    (∀ j, 0 < (X.stateAt t).p j) ∧ (∀ i, |(X.stateAt t).x i| ≤ 1) ∧
      X.InBox (X.stateAt t).ybar := by
  induction t with
  | zero =>
    refine ⟨fun j => one_pos, fun i => ?_, fun i => ⟨(hX.box i).2.1, (hX.box i).2.2.1⟩⟩
    change |(0 : ℝ)| ≤ 1
    simp
  | succ t ih =>
    obtain ⟨hp, -, hb⟩ := ih
    have e : X.stateAt (t + 1) = X.pass (X.stateAt t) := Function.iterate_succ_apply' _ _ _
    rw [e]
    have hp' : ∀ j, 0 < (X.pass (X.stateAt t)).p j := fun j =>
      lt_of_lt_of_le (mul_pos (by norm_num) (hp j)) (le_pass_p hX hb hp j)
    refine ⟨hp', fun i => ?_, inBox_pass_ybar hX hb⟩
    refine (X.abs_toZero_le _).trans ?_
    have ha := X.one_le_stepSize hp i
    have ha' := X.one_le_stepSize hp' i
    have hr := le_pass_stepSize hX hb hp i
    have hy := InBox.abs_le hX.box (inBox_passY hX (X.stateAt t)) i
    change |_ / X.stepSize (X.pass (X.stateAt t)).p i| ≤ 1
    rw [abs_div, abs_of_pos (by linarith : 0 < X.stepSize (X.pass (X.stateAt t)).p i),
      div_le_one (by linarith), abs_mul, abs_of_pos (by linarith)]
    have := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ X.stepSize (X.stateAt t).p i)
    norm_num at hr
    linarith

/-- **Lemma 7.3.** At the start of every pass, `p > 0` and `|x_i| ≤ 1`. In every pass, `y`, `ȳ` and
`ȳ'` lie in the box, `|q_j| ≤ μ = 2^-16`, and `a' ≥ (1 - μ) a`. -/
theorem lemma_7_3 (hX : X.IsValid) {t : ℕ} (ht : t < X.passes) :
    let s := X.stateAt t
    ((∀ j, 0 < s.p j) ∧ ∀ i, |s.x i| ≤ 1) ∧
    (X.InBox (X.passY s) ∧ X.InBox s.ybar ∧ X.InBox (X.pass s).ybar) ∧
    (∀ j, |X.passQ s j| ≤ (2 ^ 16)⁻¹) ∧
    ∀ i, (1 - (2 ^ 16)⁻¹) * X.stepSize s.p i ≤ X.stepSize (X.pass s).p i := by
  intro s
  obtain ⟨hp, hx, hb⟩ := stateAt_ranges hX t
  exact ⟨⟨hp, hx⟩, ⟨inBox_passY hX s, hb, inBox_pass_ybar hX hb⟩, abs_passQ_le hX hb,
    le_pass_stepSize hX hb hp⟩

end BoxData

end MinCostFlowRandomizedNearLinear
