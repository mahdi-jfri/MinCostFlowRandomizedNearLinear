module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section7Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section7.Lemma7_3
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [Fintype C]

namespace BoxData

variable (X : BoxData R C)

/-- What Lemma 7.3 says about the state at the start of a pass. -/
structure IsRanged (s : BoxState R C) : Prop where
  p_pos : ∀ j, 0 < s.p j
  inBox : X.InBox s.ybar

theorem θ_pos {X : BoxData R C} (hX : X.IsValid) : 0 < X.θ :=
  lt_of_lt_of_le (by positivity) hX.le_θ

/-- `(A ϱ)ᵀ w = ϱᵀ (Aᵀ w)`. -/
theorem sum_A_mulVec_mul (r : C ⊕ C → ℝ) (w : R → ℝ) :
    ∑ i, (X.A *ᵥ r) i * w i = ∑ j, r j * (X.Aᵀ *ᵥ w) j := by
  have h : w ⬝ᵥ X.A *ᵥ r = (X.Aᵀ *ᵥ w) ⬝ᵥ r := by
    rw [dotProduct_mulVec, mulVec_transpose]
  simpa only [dotProduct, mul_comm] using h

/-- `∑_i (B p)_i u_i = ∑_j p_j (Bᵀ u)_j`. -/
theorem sum_B_swap (p : C ⊕ C → ℝ) (u : R → ℝ) :
    ∑ i, (∑ j, X.B i j * p j) * u i = ∑ j, p j * ∑ i, X.B i j * u i := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- `∑_i a_i ≤ D + μ ‖p‖₁`. -/
theorem sum_stepSize_le {X : BoxData R C} (hX : X.IsValid) {p : C ⊕ C → ℝ} (hp : ∀ j, 0 < p j) :
    ∑ i, X.stepSize p i ≤ X.D + (2 ^ 16)⁻¹ * ∑ j, p j := by
  have h := X.sum_B_swap p fun _ => 1
  simp only [mul_one] at h
  simp only [stepSize_eq]
  rw [Finset.sum_add_distrib, h, Finset.mul_sum]
  refine add_le_add (by simp [D]) (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (B_col_sum hX j) (hp j).le

/-- There are at most `2 D` columns of `A`. -/
theorem card_cols_le {X : BoxData R C} (hX : X.IsValid) :
    (Fintype.card (C ⊕ C) : ℝ) ≤ 2 * X.D := by
  have := hX.cols_le
  rw [Fintype.card_sum]
  unfold D
  exact_mod_cast (by omega)

theorem one_le_D {X : BoxData R C} (hX : X.IsValid) : (1 : ℝ) ≤ X.D := by
  exact_mod_cast hX.one_le_rows

/-- `D Δ ≤ 1`. -/
theorem D_mul_Δ_le {X : BoxData R C} (hX : X.IsValid) : X.D * X.Δ ≤ 1 := by
  unfold Δ
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  calc (X.D : ℝ) ≤ 2 ^ X.ell := by exact_mod_cast hX.rows_le
    _ ≤ 2 ^ (64 * X.ell) := pow_le_pow_right₀ one_le_two (by omega)

/-- `δp = p (-q + q²)` up to a rounding between `0` and `Δ`. -/
theorem pass_p_bounds (s : BoxState R C) (j : C ⊕ C) :
    s.p j * (-X.passQ s j + X.passQ s j ^ 2) ≤ (X.pass s).p j - s.p j ∧
    (X.pass s).p j - s.p j ≤ s.p j * (-X.passQ s j + X.passQ s j ^ 2) + X.Δ := by
  have h1 := X.le_roundUp (s.p j * (1 - X.passQ s j + X.passQ s j ^ 2))
  have h2 := X.roundUp_lt_add (s.p j * (1 - X.passQ s j + X.passQ s j ^ 2))
  change _ ≤ X.roundUp _ - _ ∧ X.roundUp _ - _ ≤ _
  constructor <;> linarith

/-- `|δp| ≤ 2 p |q| + Δ`. -/
theorem abs_pass_p_sub_le {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C}
    (hs : X.IsRanged s) (j : C ⊕ C) :
    |(X.pass s).p j - s.p j| ≤ 2 * (s.p j * |X.passQ s j|) + X.Δ := by
  obtain ⟨h1, h2⟩ := X.pass_p_bounds s j
  have hq := abs_passQ_le hX hs.inBox j
  have hp := (hs.p_pos j).le
  have hΔ := X.Δ_pos
  set q := X.passQ s j
  have hq0 := abs_nonneg q
  have hqq : q ^ 2 ≤ |q| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_left hq0 (hq.trans (by norm_num))
  have h3 : |s.p j * (-q + q ^ 2)| ≤ 2 * (s.p j * |q|) := by
    rw [abs_mul, abs_of_nonneg hp, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hp
    calc |-q + q ^ 2| ≤ |-q| + |q ^ 2| := abs_add_le _ _
      _ ≤ 2 * |q| := by rw [abs_neg, abs_of_nonneg (sq_nonneg q)]; linarith
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

/-- `‖p'‖₁ ≤ 9 D` if `‖p‖₁ ≤ 8 D`. -/
theorem sum_pass_p_le {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C}
    (hs : X.IsRanged s) (hp : ∑ j, s.p j ≤ 8 * X.D) : ∑ j, (X.pass s).p j ≤ 9 * X.D := by
  have h : ∀ j, (X.pass s).p j ≤ (1 + 2 * (2 ^ 16)⁻¹) * s.p j + X.Δ := fun j => by
    have h1 := (abs_le.1 (abs_pass_p_sub_le hX hs j)).2
    have h2 := mul_le_mul_of_nonneg_left (abs_passQ_le hX hs.inBox j) (hs.p_pos j).le
    linarith
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at h2
  have h3 := mul_le_mul_of_nonneg_right (card_cols_le hX) X.Δ_pos.le
  have h4 := D_mul_Δ_le hX
  have h5 := one_le_D hX
  have h6 : X.Δ ≤ 2⁻¹ ^ 4 := by
    unfold Δ
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by have := hX.ell_ge; omega))
  have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ X.D)
  norm_num [-Fintype.sum_sum_type, -Fintype.card_sum] at h2 h7
  linarith

/-! ### The change of `Γ` -/

/-- One row of the change of `Γ`, with the two roundings. -/
theorem gamma_row {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s)
    {z : R → ℝ} (hz : X.InBox z) (i : R) :
    (X.pass s).d i * ((X.pass s).ybar i - z i) - s.d i * (s.ybar i - z i) ≤
      X.θ * ((s.d i - X.passV s i) * (X.passY s i - z i) +
        (X.A *ᵥ X.passRho s) i * (X.passY s - s.ybar) i) + X.Δ := by
  have hθ := θ_pos hX
  set r := (X.A *ᵥ X.passRho s) i with hr
  have hv : X.passV s i = (1 + X.θ) * r := rfl
  set y := X.passY s i with hy
  set mid := (s.ybar i + X.θ * y) / (1 + X.θ) with hmid
  set e := (1 + X.θ) * s.d i - X.θ * X.passV s i with he
  have hd : (X.pass s).d i = X.toZero e := rfl
  have hyb : (X.pass s).ybar i =
      if 0 < X.toZero e then X.roundDown mid else X.roundUp mid := rfl
  -- the rounding of the average
  have h1 : (X.pass s).d i * ((X.pass s).ybar i - z i) ≤ X.toZero e * (mid - z i) := by
    rw [hd, hyb]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (X.roundDown_le _) _) h.le
    · exact mul_le_mul_of_nonpos_left (sub_le_sub_right (X.le_roundUp _) _) (not_lt.1 h)
  have hmul : mid * (1 + X.θ) = s.ybar i + X.θ * y := div_mul_cancel₀ _ (by linarith)
  -- the rounding of `d`
  have hm : |mid - z i| ≤ 1 := by
    have hyi := abs_le.1 (InBox.abs_le hX.box (inBox_passY hX s) i)
    have hbi := abs_le.1 (InBox.abs_le hX.box hs.inBox i)
    have hzi := abs_le.1 (InBox.abs_le hX.box hz i)
    have hm1 : mid ≤ 1 / 2 := by
      rw [hmid, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hyi.2 hθ.le]
    have hm2 : -(1 / 2) ≤ mid := by
      rw [hmid, le_div_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hyi.1 hθ.le]
    rw [abs_le]; constructor <;> linarith
  have h2 : (X.toZero e - e) * (mid - z i) ≤ X.Δ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (X.abs_toZero_sub_le e) hm (abs_nonneg _) X.Δ_pos.le).trans (mul_one _).le
  have h3 : e * (mid - z i) =
      (s.d i - X.θ * r) * (s.ybar i - z i + X.θ * (y - z i)) := by
    have : e = (1 + X.θ) * (s.d i - X.θ * r) := by rw [he, hv]; ring
    rw [this]
    linear_combination (s.d i - X.θ * r) * hmul
  have h4 : (s.d i - X.θ * r) * (s.ybar i - z i + X.θ * (y - z i)) - s.d i * (s.ybar i - z i) =
      X.θ * ((s.d i - X.passV s i) * (y - z i) + r * (X.passY s - s.ybar) i) := by
    rw [hv, Pi.sub_apply, ← hy]; ring
  linarith

/-- The bound `eq:gammaone` in the paper's proof of Lemma 7.5. -/
theorem gamma_one {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s)
    {z : R → ℝ} (hz : X.InBox z) :
    X.Γ z (X.pass s) - X.Γ z s ≤ ∑ i, (s.d i - X.passV s i) * (X.passY s i - z i) +
      ∑ j, X.passRho s j * X.passQ s j + X.D * X.Δ / X.θ := by
  have hθ := θ_pos hX
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => gamma_row hX hs hz i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    X.sum_A_mulVec_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
  unfold Γ
  rw [← sub_div, div_le_iff₀ hθ, add_mul, div_mul_cancel₀ _ hθ.ne', mul_comm _ X.θ]
  exact h

/-- One row of the definition of `y`: the two cases of the clip. -/
theorem clip_row {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s)
    {z : R → ℝ} (hz : X.InBox z) (i : R) :
    (s.d i - X.passV s i) * (X.passY s i - z i) ≤
      -(X.stepSize s.p i * (X.passY s i - s.x i) * (X.passY s i - z i)) +
        X.stepSize s.p i * X.Δ := by
  have ha := X.one_le_stepSize hs.p_pos i
  have hΔ := X.Δ_pos
  set a := X.stepSize s.p i with ha'
  have ha0 : 0 < a := by linarith
  set u := s.x i + (X.passV s i - s.d i) / a with hu
  have hau : a * (u - s.x i) = X.passV s i - s.d i := by
    rw [hu]; field_simp; ring
  have hy : X.passY s i = X.toZero (max (X.lo i) (min (X.hi i) u)) := rfl
  have hbox := hX.box i
  have hzi := hz i
  have haΔ : 0 ≤ a * X.Δ := by positivity
  rcases lt_or_ge (X.hi i) u with h | h
  · -- the clip returns the upper end
    have e : X.passY s i = X.hi i := by
      rw [hy, min_eq_left h.le, max_eq_right (by linarith), X.toZero_of_onGrid (hX.box_grid i).2]
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right h.le (s.x i)) ha0.le
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ X.hi i - z i)
    rw [hau] at h2
    rw [e]; linarith
  · rcases lt_or_ge u (X.lo i) with h' | h'
    · -- the clip returns the lower end
      have e : X.passY s i = X.lo i := by
        rw [hy, min_eq_right h, max_eq_left h'.le, X.toZero_of_onGrid (hX.box_grid i).1]
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right h'.le (s.x i)) ha0.le
      have h2 := mul_le_mul_of_nonpos_right h1 (by linarith : X.lo i - z i ≤ 0)
      rw [hau] at h2
      rw [e]; linarith
    · -- the clip does not change the entry
      have e : X.passY s i = X.toZero u := by rw [hy, min_eq_right h, max_eq_right h']
      have h1 := X.abs_toZero_sub_le u
      rw [← e] at h1
      have h2 : |X.passY s i - z i| ≤ 1 := by
        have h3 := abs_le.1 (InBox.abs_le hX.box (inBox_passY hX s) i)
        have h4 := abs_le.1 (InBox.abs_le hX.box hz i)
        rw [abs_le]; constructor <;> linarith
      have h3 : (X.passY s i - u) * (X.passY s i - z i) ≤ X.Δ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_mul h1 h2 (abs_nonneg _) hΔ.le).trans (mul_one _).le
      have h4 := mul_le_mul_of_nonneg_left h3 ha0.le
      have h5 : s.d i - X.passV s i = -(a * (u - s.x i)) := by rw [hau]; ring
      rw [h5]; linarith

/-- `|a'_i x'_i - a_i y_i| ≤ a'_i Δ`. -/
theorem abs_pass_x_sub_le {X : BoxData R C} {s : BoxState R C}
    (hp : ∀ j, 0 < (X.pass s).p j) (i : R) :
    |X.stepSize (X.pass s).p i * (X.pass s).x i - X.stepSize s.p i * X.passY s i| ≤
      X.stepSize (X.pass s).p i * X.Δ := by
  have ha := X.one_le_stepSize hp i
  have hx : (X.pass s).x i =
      X.toZero (X.stepSize s.p i * X.passY s i / X.stepSize (X.pass s).p i) := rfl
  set a' := X.stepSize (X.pass s).p i
  have ha0 : 0 < a' := by linarith
  have h := mul_le_mul_of_nonneg_left
    (X.abs_toZero_sub_le (X.stepSize s.p i * X.passY s i / a')) ha0.le
  rw [← hx] at h
  calc _ = |a' * ((X.pass s).x i - X.stepSize s.p i * X.passY s i / a')| := by
        rw [mul_sub, mul_div_cancel₀ _ ha0.ne']
    _ ≤ _ := by rw [abs_mul, abs_of_pos ha0]; exact h

/-- The bound `eq:gammatwo` in the paper's proof of Lemma 7.5. -/
theorem gamma_two {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s)
    (hp : ∑ j, s.p j ≤ 8 * X.D) {z : R → ℝ} (hz : X.InBox z) :
    X.Γ z (X.pass s) - X.Γ z s ≤
      -∑ i, (X.stepSize (X.pass s).p i * (X.pass s).x i - X.stepSize s.p i * s.x i) *
        (X.passY s i - z i) +
      ∑ j, X.passRho s j * X.passQ s j + 10 * X.D * X.Δ / X.θ := by
  have hθ := θ_pos hX
  have hp' : ∀ j, 0 < (X.pass s).p j := fun j =>
    lt_of_lt_of_le (mul_pos (by norm_num) (hs.p_pos j)) (le_pass_p hX hs.inBox hs.p_pos j)
  have h1 := gamma_one hX hs hz
  have hD := one_le_D hX
  have hΔ := X.Δ_pos
  have h2 : ∀ i, (s.d i - X.passV s i) * (X.passY s i - z i) ≤
      -((X.stepSize (X.pass s).p i * (X.pass s).x i - X.stepSize s.p i * s.x i) *
        (X.passY s i - z i)) + (X.stepSize s.p i + X.stepSize (X.pass s).p i) * X.Δ := fun i => by
    have h3 := clip_row hX hs hz i
    have h4 : |X.passY s i - z i| ≤ 1 := by
      have h3 := abs_le.1 (InBox.abs_le hX.box (inBox_passY hX s) i)
      have h4 := abs_le.1 (InBox.abs_le hX.box hz i)
      rw [abs_le]; constructor <;> linarith
    have h5 : (X.stepSize (X.pass s).p i * (X.pass s).x i - X.stepSize s.p i * X.passY s i) *
        (X.passY s i - z i) ≤ X.stepSize (X.pass s).p i * X.Δ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have h6 := abs_pass_x_sub_le hp' i
      exact (mul_le_mul h6 h4 (abs_nonneg _) ((abs_nonneg _).trans h6)).trans (mul_one _).le
    linarith
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    Finset.sum_add_distrib] at h3
  have h4 := sum_stepSize_le hX hs.p_pos
  have h5 := sum_stepSize_le hX hp'
  have h6 := sum_pass_p_le hX hs hp
  have h7 : (∑ i, X.stepSize s.p i + ∑ i, X.stepSize (X.pass s).p i) * X.Δ ≤
      (4 * X.D) * X.Δ := by
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    norm_num [-Fintype.sum_sum_type, -Fintype.card_sum] at h4 h5; linarith
  have h8 : 4 * X.D * X.Δ ≤ X.D * X.Δ / X.θ := by
    rw [le_div_iff₀ hθ]
    have := mul_le_mul_of_nonneg_left hX.θ_le (by positivity : 0 ≤ X.D * X.Δ)
    have : 0 ≤ X.D * X.Δ := by positivity
    linarith
  have h9 : 10 * X.D * X.Δ / X.θ = 10 * (X.D * X.Δ / X.θ) := by ring
  have h10 : 0 ≤ X.D * X.Δ / X.θ := by positivity
  linarith

/-! ### The change of `Ψ` -/

/-- `G = ∑_i a_i (y_i - x_i)²`. -/
noncomputable def passG (s : BoxState R C) : ℝ :=
  ∑ i, X.stepSize s.p i * (X.passY s i - s.x i) ^ 2

/-- `J = ∑_j p_j q_j²`. -/
noncomputable def passJ (s : BoxState R C) : ℝ :=
  ∑ j, s.p j * X.passQ s j ^ 2

/-- The identity `eq:psichange` in the paper's proof of Lemma 7.5. -/
theorem psi_change {s : BoxState R C} (hp : ∀ j, 0 < s.p j) (hp' : ∀ j, 0 < (X.pass s).p j)
    (z : R → ℝ) :
    X.Ψ z (X.pass s) - X.Ψ z s =
      ∑ i, (X.stepSize (X.pass s).p i * (X.pass s).x i - X.stepSize s.p i * s.x i) *
        (X.passY s i - z i) +
      ∑ j, X.φ (X.passY s) j * ((X.pass s).p j - s.p j) +
      (∑ i, X.stepSize (X.pass s).p i * ((X.pass s).x i - X.passY s i) ^ 2) / 2 -
      X.passG s / 2 := by
  have h1 : ∑ j, X.φ (X.passY s) j * ((X.pass s).p j - s.p j) =
      ∑ j, (X.pass s).p j - ∑ j, s.p j -
        (∑ i, (X.stepSize (X.pass s).p i - X.stepSize s.p i) * X.passY s i ^ 2) / 2 := by
    have h2 : ∀ i, (X.stepSize (X.pass s).p i - X.stepSize s.p i) =
        ∑ j, X.B i j * ((X.pass s).p j - s.p j) := fun i => by
      simp only [stepSize_eq, mul_sub, Finset.sum_sub_distrib]; ring
    simp only [h2]
    rw [X.sum_B_swap (fun j => (X.pass s).p j - s.p j) fun i => X.passY s i ^ 2, Finset.sum_div,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : X.φ (X.passY s) j = 1 - (∑ i, X.B i j * X.passY s i ^ 2) / 2 := rfl
    rw [this]; ring
  rw [h1]
  unfold Ψ passG
  simp only [fun j => abs_of_pos (hp j), fun j => abs_of_pos (hp' j)]
  have h3 : ∑ i, X.stepSize (X.pass s).p i * ((X.pass s).x i ^ 2 / 2 - (X.pass s).x i * z i) -
      ∑ i, X.stepSize s.p i * (s.x i ^ 2 / 2 - s.x i * z i) =
      ∑ i, (X.stepSize (X.pass s).p i * (X.pass s).x i - X.stepSize s.p i * s.x i) *
        (X.passY s i - z i) -
      (∑ i, (X.stepSize (X.pass s).p i - X.stepSize s.p i) * X.passY s i ^ 2) / 2 +
      (∑ i, X.stepSize (X.pass s).p i * ((X.pass s).x i - X.passY s i) ^ 2) / 2 -
      (∑ i, X.stepSize s.p i * (X.passY s i - s.x i) ^ 2) / 2 := by
    simp only [Finset.sum_div]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-! ### The linear terms -/

/-- `0 ≤ φ(y) ≤ 1` for a point `y` with entries of magnitude at most one. -/
theorem φ_range {X : BoxData R C} (hX : X.IsValid) {y : R → ℝ} (hy : ∀ i, |y i| ≤ 1) (j : C ⊕ C) :
    0 ≤ X.φ y j ∧ X.φ y j ≤ 1 := by
  have h : X.φ y j = 1 - (∑ i, X.B i j * y i ^ 2) / 2 := rfl
  have h1 : 0 ≤ ∑ i, X.B i j * y i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (X.B_nonneg i j) (sq_nonneg _)
  have h2 : ∑ i, X.B i j * y i ^ 2 ≤ ∑ i, X.B i j :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (X.B_nonneg i j)
      ((sq_le_one_iff_abs_le_one _).2 (hy i))
  have h3 := B_col_sum hX j
  rw [h]; norm_num [-Fintype.sum_sum_type, -Fintype.card_sum] at h3; constructor <;> linarith

omit [Fintype C] in
/-- `|φ(x) - φ(y)| ≤ Bᵀ |x - y|`, if the entries of `x` and `y` have magnitude at most one. -/
theorem abs_φ_sub_le {x y : R → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (j : C ⊕ C) :
    |X.φ x j - X.φ y j| ≤ ∑ i, X.B i j * |x i - y i| := by
  have h : X.φ x j - X.φ y j = ∑ i, X.B i j * ((y i ^ 2 - x i ^ 2) / 2) := by
    change (1 - (∑ i, X.B i j * x i ^ 2) / 2) - (1 - (∑ i, X.B i j * y i ^ 2) / 2) = _
    have : ∀ i, X.B i j * ((y i ^ 2 - x i ^ 2) / 2) =
        X.B i j * y i ^ 2 / 2 - X.B i j * x i ^ 2 / 2 := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_div]; ring
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (X.B_nonneg i j)]
  refine mul_le_mul_of_nonneg_left ?_ (X.B_nonneg i j)
  have e : (y i ^ 2 - x i ^ 2) / 2 = (x i - y i) * (-(x i + y i) / 2) := by ring
  rw [e, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hy i)
  rw [abs_le]; constructor <;> linarith

/-- The Cauchy-Schwarz step: `∑_j p_j (Bᵀ |x - y|)_j² ≤ μ G`. -/
theorem sum_p_mul_sq_le {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C}
    (hs : X.IsRanged s) :
    ∑ j, s.p j * (∑ i, X.B i j * |s.x i - X.passY s i|) ^ 2 ≤ (2 ^ 16)⁻¹ * X.passG s := by
  have h1 : ∀ j, (∑ i, X.B i j * |s.x i - X.passY s i|) ^ 2 ≤
      (2 ^ 16)⁻¹ * ∑ i, X.B i j * (X.passY s i - s.x i) ^ 2 := fun j => by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset R)
      (f := fun i => X.B i j) (g := fun i => X.B i j * (X.passY s i - s.x i) ^ 2)
      (r := fun i => X.B i j * |s.x i - X.passY s i|) (fun i _ => X.B_nonneg i j)
      (fun i _ => mul_nonneg (X.B_nonneg i j) (sq_nonneg _))
      (fun i _ => by rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
    exact h.trans (mul_le_mul_of_nonneg_right (B_col_sum hX j)
      (Finset.sum_nonneg fun i _ => mul_nonneg (X.B_nonneg i j) (sq_nonneg _)))
  calc _ ≤ ∑ j, (2 ^ 16)⁻¹ * (s.p j * ∑ i, X.B i j * (X.passY s i - s.x i) ^ 2) :=
        Finset.sum_le_sum fun j _ => by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h1 j) (hs.p_pos j).le
    _ = (2 ^ 16)⁻¹ * ∑ i, (∑ j, X.B i j * s.p j) * (X.passY s i - s.x i) ^ 2 := by
        rw [← Finset.mul_sum, X.sum_B_swap]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [stepSize_eq]; linarith

/-- The second use of the Cauchy-Schwarz inequality, over `j` with weights `p_j`:
`∑_j p_j |q_j| (Bᵀ |x - y|)_j ≤ √(μ J G)`. -/
theorem Lemma7_5.sum_cross_le {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s) :
    ∑ j, s.p j * |X.passQ s j| * ∑ i, X.B i j * |s.x i - X.passY s i| ≤
      √((2 ^ 16)⁻¹ * X.passJ s * X.passG s) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hp := hs.p_pos
  have hJ : 0 ≤ X.passJ s :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (sq_nonneg _)
  calc _ ≤ X.passJ s * ∑ j, s.p j * (∑ i, X.B i j * |s.x i - X.passY s i|) ^ 2 :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
          (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
          (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
          fun j _ => by rw [mul_pow, mul_pow, sq_abs]; exact le_of_eq (by ring)
    _ ≤ X.passJ s * ((2 ^ 16)⁻¹ * X.passG s) :=
        mul_le_mul_of_nonneg_left (sum_p_mul_sq_le hX hs) hJ
    _ = _ := by ring

/-- `3 √(μ J G) ≤ J / 2 + 5 μ G`. -/
theorem Lemma7_5.three_sqrt_le {μ J G : ℝ} (hμ : 0 ≤ μ) (hJ : 0 ≤ J) (hG : 0 ≤ G) :
    3 * √(μ * J * G) ≤ J / 2 + 5 * μ * G := by
  have hμG := mul_nonneg hμ hG
  have h1 : √(μ * J * G) = √J * √(μ * G) := by
    rw [← Real.sqrt_mul hJ]
    congr 1
    ring
  have h2 := sq_nonneg (√J - 3 * √(μ * G))
  have h3 := Real.sq_sqrt hJ
  have h4 := Real.sq_sqrt hμG
  rw [h1]
  linarith

/-- The linear terms before the Cauchy-Schwarz inequality over `j`: they are at most
`-J + 3 ∑_j p_j |q_j| (Bᵀ |x - y|)_j + 2 D Δ`. -/
theorem Lemma7_5.linear_terms_le_cross {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C}
    (hs : X.IsRanged s) (hx : ∀ i, |s.x i| ≤ 1) :
    ∑ j, X.passRho s j * X.passQ s j + ∑ j, X.φ (X.passY s) j * ((X.pass s).p j - s.p j) ≤
      -X.passJ s + 3 * ∑ j, s.p j * |X.passQ s j| * ∑ i, X.B i j * |s.x i - X.passY s i| +
        2 * X.D * X.Δ := by
  have hy : ∀ i, |X.passY s i| ≤ 1 := fun i =>
    (InBox.abs_le hX.box (inBox_passY hX s) i).trans (by norm_num)
  have hΔ := X.Δ_pos
  have h : ∀ j, X.passRho s j * X.passQ s j + X.φ (X.passY s) j * ((X.pass s).p j - s.p j) ≤
      -(s.p j * X.passQ s j ^ 2) +
        3 * (s.p j * |X.passQ s j| * ∑ i, X.B i j * |s.x i - X.passY s i|) + X.Δ := fun j => by
    obtain ⟨hφ0, hφ1⟩ := φ_range hX hy j
    have hφ := X.abs_φ_sub_le hx hy j
    have hp := hs.p_pos j
    have h1 := (X.pass_p_bounds s j).2
    have h2 : |(X.Aᵀ *ᵥ (s.x - s.ybar)) j - X.passQ s j| ≤
        ∑ i, X.B i j * |s.x i - X.passY s i| := by
      have e : (X.Aᵀ *ᵥ (s.x - s.ybar)) j - X.passQ s j = (X.Aᵀ *ᵥ (s.x - X.passY s)) j := by
        unfold passQ
        rw [← Pi.sub_apply, ← mulVec_sub, sub_sub_sub_cancel_right]
      rw [e]
      exact X.abs_A_transpose_mulVec_le _ j
    have hr : X.passRho s j =
        s.p j * (X.φ s.x j - 2 * (X.Aᵀ *ᵥ (s.x - s.ybar)) j) := rfl
    rw [hr]
    set S := ∑ i, X.B i j * |s.x i - X.passY s i|
    set q := X.passQ s j
    set q' := (X.Aᵀ *ᵥ (s.x - s.ybar)) j
    set f := X.φ s.x j
    set g := X.φ (X.passY s) j
    set P := s.p j
    -- the rounding of `p'`
    have h3 : g * ((X.pass s).p j - P) ≤ g * (P * (-q + q ^ 2)) + X.Δ := by
      have := mul_le_mul_of_nonneg_left h1 hφ0
      have := mul_le_mul_of_nonneg_right hφ1 hΔ.le
      linarith
    -- the terms with `q²`
    have h4 : g * (P * q ^ 2) ≤ P * q ^ 2 := mul_le_of_le_one_left (by positivity) hφ1
    -- the remaining terms
    have h5 : q * (f - g - 2 * (q' - q)) ≤ |q| * (3 * S) := by
      have h6 : |f - g - 2 * (q' - q)| ≤ 3 * S := by
        rw [abs_le] at *
        constructor <;> linarith
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    have h6 := mul_le_mul_of_nonneg_left h5 hp.le
    linarith
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h2 := mul_le_mul_of_nonneg_right (card_cols_le hX) hΔ.le
  unfold passJ
  linarith

/-- The bound `eq:linear` in the paper's proof of Lemma 7.5: the linear terms are at most
`-J + 3 √(μ J G) + 2 D Δ ≤ -J / 2 + 5 μ G + 2 D Δ`. -/
theorem linear_terms {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s)
    (hx : ∀ i, |s.x i| ≤ 1) :
    ∑ j, X.passRho s j * X.passQ s j + ∑ j, X.φ (X.passY s) j * ((X.pass s).p j - s.p j) ≤
      -(X.passJ s / 2) + 5 * (2 ^ 16)⁻¹ * X.passG s + 2 * X.D * X.Δ := by
  have hJ : 0 ≤ X.passJ s :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hs.p_pos j).le (sq_nonneg _)
  have hG : 0 ≤ X.passG s := Finset.sum_nonneg fun i _ =>
    mul_nonneg (zero_le_one.trans (X.one_le_stepSize hs.p_pos i)) (sq_nonneg _)
  have h1 := Lemma7_5.linear_terms_le_cross hX hs hx
  have h2 := Lemma7_5.sum_cross_le hX hs
  have h3 := Lemma7_5.three_sqrt_le (by positivity : (0 : ℝ) ≤ (2 ^ 16)⁻¹) hJ hG
  calc _ ≤ -X.passJ s + 3 * √((2 ^ 16)⁻¹ * X.passJ s * X.passG s) + 2 * X.D * X.Δ := by linarith
    _ ≤ _ := by linarith

/-! ### The square term -/

/-- `|δa_i| ≤ 2 (B (p |q|))_i + Δ (B 1)_i`. -/
theorem abs_stepSize_sub_le {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C}
    (hs : X.IsRanged s) (i : R) :
    |X.stepSize (X.pass s).p i - X.stepSize s.p i| ≤
      2 * ∑ j, X.B i j * (s.p j * |X.passQ s j|) + X.Δ * ∑ j, X.B i j := by
  have h : X.stepSize (X.pass s).p i - X.stepSize s.p i =
      ∑ j, X.B i j * ((X.pass s).p j - s.p j) := by
    simp only [stepSize_eq, mul_sub, Finset.sum_sub_distrib]; ring
  rw [h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (X.B_nonneg i j)]
  have := mul_le_mul_of_nonneg_left (abs_pass_p_sub_le hX hs j) (X.B_nonneg i j)
  linarith

/-- The Cauchy-Schwarz inequality in row `i`: `(B (p |q|))_i² ≤ a_i (B (p q²))_i`. -/
theorem row_sq_le {s : BoxState R C} (hs : X.IsRanged s) (i : R) :
    (∑ j, X.B i j * (s.p j * |X.passQ s j|)) ^ 2 ≤
      X.stepSize s.p i * ∑ j, X.B i j * (s.p j * X.passQ s j ^ 2) := by
  have h0 : ∀ j, 0 ≤ X.B i j * s.p j := fun j => mul_nonneg (X.B_nonneg i j) (hs.p_pos j).le
  have h1 : ∀ j, 0 ≤ X.B i j * (s.p j * X.passQ s j ^ 2) := fun j => by
    rw [← mul_assoc]; exact mul_nonneg (h0 j) (sq_nonneg _)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (C ⊕ C))
    (f := fun j => X.B i j * s.p j) (g := fun j => X.B i j * (s.p j * X.passQ s j ^ 2))
    (r := fun j => X.B i j * (s.p j * |X.passQ s j|)) (fun j _ => h0 j) (fun j _ => h1 j)
    (fun j _ => by rw [mul_pow, mul_pow, sq_abs]; exact le_of_eq (by ring))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => h1 j))
  rw [stepSize_eq]; linarith

/-- One row of the square term. -/
theorem square_row {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s)
    (i : R) :
    X.stepSize (X.pass s).p i * ((X.pass s).x i - X.passY s i) ^ 2 / 2 ≤
      X.stepSize (X.pass s).p i * X.Δ ^ 2 +
        4 * ∑ j, X.B i j * (s.p j * X.passQ s j ^ 2) + X.Δ ^ 2 * (∑ j, X.B i j) ^ 2 := by
  have hp' : ∀ j, 0 < (X.pass s).p j := fun j =>
    lt_of_lt_of_le (mul_pos (by norm_num) (hs.p_pos j)) (le_pass_p hX hs.inBox hs.p_pos j)
  have ha := X.one_le_stepSize hs.p_pos i
  have ha' := X.one_le_stepSize hp' i
  have hr := le_pass_stepSize hX hs.inBox hs.p_pos i
  have hx := abs_pass_x_sub_le hp' i
  have hy := InBox.abs_le hX.box (inBox_passY hX s) i
  have hδ := abs_stepSize_sub_le hX hs i
  have hc := X.row_sq_le hs i
  have hΔ := X.Δ_pos
  set a := X.stepSize s.p i
  set a' := X.stepSize (X.pass s).p i
  set S := ∑ j, X.B i j * (s.p j * |X.passQ s j|)
  set U := ∑ j, X.B i j * (s.p j * X.passQ s j ^ 2)
  set N := ∑ j, X.B i j
  set w := (X.pass s).x i - X.passY s i
  have ha0 : 0 < a := by linarith
  have ha0' : 0 < a' := by linarith
  -- `a' |w| ≤ a' Δ + |δa| / 2`
  have h1 : a' * |w| ≤ a' * X.Δ + |a' - a| / 2 := by
    have e : a' * w = (a' * (X.pass s).x i - a * X.passY s i) + (a - a') * X.passY s i := by
      simp only [w]; ring
    rw [← abs_of_pos ha0', ← abs_mul, abs_of_pos ha0', e]
    refine (abs_add_le _ _).trans (add_le_add hx ?_)
    rw [abs_mul, abs_sub_comm]
    linarith [mul_le_mul_of_nonneg_left hy (abs_nonneg (a' - a))]
  -- the square, times `a'`
  have h2 : a' * (a' * w ^ 2) ≤ a' * (2 * a' * X.Δ ^ 2) + (a' - a) ^ 2 / 2 := by
    have h3 : (a' * |w|) ^ 2 ≤ (a' * X.Δ + |a' - a| / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h4 := sq_nonneg (a' * X.Δ - |a' - a| / 2)
    have h5 := sq_abs (a' - a)
    have h6 : (a' * |w|) ^ 2 = a' * (a' * w ^ 2) := by rw [mul_pow, sq_abs]; ring
    linarith
  have h3 : (a' - a) ^ 2 ≤ 8 * S ^ 2 + 2 * X.Δ ^ 2 * N ^ 2 := by
    have h4 : |a' - a| ^ 2 ≤ (2 * S + X.Δ * N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ 2
    rw [sq_abs] at h4
    linarith [sq_nonneg (2 * S - X.Δ * N)]
  have h4 : a ≤ 2 * a' := by norm_num [-Fintype.sum_sum_type, -Fintype.card_sum] at hr; linarith
  have hU : 0 ≤ U := by
    by_contra hU
    have := mul_neg_of_pos_of_neg ha0 (not_le.1 hU)
    linarith [sq_nonneg S]
  have h5 : a * U ≤ 2 * a' * U := mul_le_mul_of_nonneg_right h4 hU
  have h6 : X.Δ ^ 2 * N ^ 2 ≤ 2 * a' * (X.Δ ^ 2 * N ^ 2) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have h7 : a' * (a' * w ^ 2 / 2) ≤ a' * (a' * X.Δ ^ 2 + 4 * U + X.Δ ^ 2 * N ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h7 ha0'

/-- The bound `eq:square` in the paper's proof of Lemma 7.5. -/
theorem square_term {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s)
    (hp : ∑ j, s.p j ≤ 8 * X.D) :
    (∑ i, X.stepSize (X.pass s).p i * ((X.pass s).x i - X.passY s i) ^ 2) / 2 ≤
      4 * (2 ^ 16)⁻¹ * X.passJ s + 4 * X.D ^ 2 * X.Δ ^ 2 := by
  have hp' : ∀ j, 0 < (X.pass s).p j := fun j =>
    lt_of_lt_of_le (mul_pos (by norm_num) (hs.p_pos j)) (le_pass_p hX hs.inBox hs.p_pos j)
  have hD := one_le_D hX
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun i _ => square_row hX hs i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum]
  -- the first sum
  have h1 : (∑ i, X.stepSize (X.pass s).p i) * X.Δ ^ 2 ≤ 2 * X.D * X.Δ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h2 := sum_stepSize_le hX hp'
    have h3 := sum_pass_p_le hX hs hp
    norm_num [-Fintype.sum_sum_type, -Fintype.card_sum] at h2; linarith
  -- the middle sum
  have h2 : ∑ i, ∑ j, X.B i j * (s.p j * X.passQ s j ^ 2) ≤ (2 ^ 16)⁻¹ * X.passJ s := by
    rw [Finset.sum_comm, passJ, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (B_col_sum hX j)
      (mul_nonneg (hs.p_pos j).le (sq_nonneg _))
  -- the last sum
  have h3 : ∑ i, (∑ j, X.B i j) ^ 2 ≤ (X.D : ℝ) ^ 2 := by
    have h0 : ∀ i, 0 ≤ ∑ j, X.B i j := fun i => Finset.sum_nonneg fun j _ => X.B_nonneg i j
    have h4 : ∑ i, ∑ j, X.B i j ≤ X.D := by
      refine (le_of_eq Finset.sum_comm).trans ?_
      refine (Finset.sum_le_sum fun j _ => B_col_sum hX j).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      have := card_cols_le hX
      norm_num [-Fintype.card_sum]; linarith
    calc _ ≤ (∑ i, ∑ j, X.B i j) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => h0 i
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => h0 i) h4 2
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg X.Δ)
  have h5 : X.D * X.Δ ^ 2 ≤ (X.D : ℝ) ^ 2 * X.Δ ^ 2 :=
    mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left (by linarith) hD)
      (sq_nonneg _)
  have h6 : 0 ≤ (X.D : ℝ) ^ 2 * X.Δ ^ 2 := by positivity
  linarith

/-- Lemma 7.5 for one pass from any state with the bounds of Lemma 7.3. -/
theorem pass_potential {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s)
    (hx : ∀ i, |s.x i| ≤ 1) (hp : ∑ j, s.p j ≤ 8 * X.D) {z : R → ℝ} (hz : X.InBox z) :
    X.Γ z (X.pass s) + X.Ψ z (X.pass s) ≤ X.Γ z s + X.Ψ z s + 32 * X.D * X.Δ / X.θ := by
  have hp' : ∀ j, 0 < (X.pass s).p j := fun j =>
    lt_of_lt_of_le (mul_pos (by norm_num) (hs.p_pos j)) (le_pass_p hX hs.inBox hs.p_pos j)
  have hθ := θ_pos hX
  have hD := one_le_D hX
  have hΔ := X.Δ_pos
  have h1 := gamma_two hX hs hp hz
  have h2 := X.psi_change hs.p_pos hp' z
  have h3 := linear_terms hX hs hx
  have h4 := square_term hX hs hp
  have hJ : 0 ≤ X.passJ s :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hs.p_pos j).le (sq_nonneg _)
  have hG : 0 ≤ X.passG s := Finset.sum_nonneg fun i _ =>
    mul_nonneg (zero_le_one.trans (X.one_le_stepSize hs.p_pos i)) (sq_nonneg _)
  have h5 : X.D * X.Δ ≤ X.D * X.Δ / X.θ := by
    rw [le_div_iff₀ hθ]
    exact mul_le_of_le_one_right (by positivity) (hX.θ_le.trans (by norm_num))
  have h6 : (X.D : ℝ) ^ 2 * X.Δ ^ 2 ≤ X.D * X.Δ := by
    rw [← mul_pow, sq]
    exact mul_le_of_le_one_left (by positivity) (D_mul_Δ_le hX)
  have h7 : 32 * X.D * X.Δ / X.θ = 32 * (X.D * X.Δ / X.θ) := by ring
  have h8 : 10 * X.D * X.Δ / X.θ = 10 * (X.D * X.Δ / X.θ) := by ring
  have h9 : 0 ≤ X.D * X.Δ := by positivity
  norm_num [-Fintype.sum_sum_type, -Fintype.card_sum] at h3 h4
  linarith

theorem stateAt_succ (t : ℕ) : X.stateAt (t + 1) = X.pass (X.stateAt t) :=
  Function.iterate_succ_apply' _ _ _

/-- **Lemma 7.5.** A pass that starts with `‖p‖₁ ≤ 8 D` increases `Γ + Ψ` by at most `32 D Δ / θ`, for
every `z` in the box. -/
theorem lemma_7_5 (hX : X.IsValid) {t : ℕ} (ht : t < X.passes)
    (hp : ∑ j, |(X.stateAt t).p j| ≤ 8 * X.D) (z : R → ℝ) (hz : X.InBox z) :
    X.Γ z (X.stateAt (t + 1)) + X.Ψ z (X.stateAt (t + 1)) ≤
      X.Γ z (X.stateAt t) + X.Ψ z (X.stateAt t) + 32 * X.D * X.Δ / X.θ := by
  obtain ⟨h1, h2, h3⟩ := stateAt_ranges hX t
  rw [stateAt_succ]
  simp only [fun j => abs_of_pos (h1 j)] at hp
  exact pass_potential hX ⟨h1, h3⟩ h2 hp hz

end BoxData

end MinCostFlowRandomizedNearLinear
