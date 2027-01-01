module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import MinCostFlowRandomizedNearLinear.Paper.Section7Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section7.Lemma7_5
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [Fintype C]

namespace BoxData

variable (X : BoxData R C)

/-! ### The numbers `θ`, `Δ` and `T` -/

/-- `θ` is one over a natural power of two. -/
theorem exists_θ_eq {X : BoxData R C} (hX : X.IsValid) :
    ∃ k : ℕ, X.θ = (2 ^ k)⁻¹ := by
  obtain ⟨j, hj⟩ := hX.θ_powTwo
  have h : (2 : ℝ) ^ j < 2 ^ (0 : ℤ) := by
    rw [← hj, zpow_zero]; exact lt_of_le_of_lt hX.θ_le (by norm_num)
  have hj0 : j < 0 := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h
  refine ⟨(-j).toNat, ?_⟩
  rw [hj, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]

/-- `T θ = 64 ℓ`: the number of passes is not rounded. -/
theorem passes_mul_θ {X : BoxData R C} (hX : X.IsValid) :
    (X.passes : ℝ) * X.θ = 64 * X.ell := by
  obtain ⟨k, hk⟩ := exists_θ_eq hX
  have h : (64 * X.ell / X.θ : ℝ) = ((64 * X.ell * 2 ^ k : ℕ) : ℝ) := by
    rw [hk, div_inv_eq_mul]; push_cast; ring
  unfold passes
  rw [h, Nat.floor_natCast, ← h, div_mul_cancel₀ _ (θ_pos hX).ne']

/-- `2^(64 ℓ) ≤ (1 + θ)^T`, since `(1 + θ)^(1/θ) ≥ 2`. -/
theorem two_pow_le_growth {X : BoxData R C} (hX : X.IsValid) :
    (2 : ℝ) ^ (64 * X.ell) ≤ (1 + X.θ) ^ X.passes := by
  obtain ⟨k, hk⟩ := exists_θ_eq hX
  have hθ := θ_pos hX
  have h1 : (2 : ℝ) ≤ (1 + X.θ) ^ 2 ^ k := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ X.θ) (2 ^ k)
    have h2 : (((2 ^ k : ℕ) : ℝ)) * X.θ = 1 := by
      rw [hk]; push_cast; exact mul_inv_cancel₀ (by positivity)
    linarith
  have h2 : X.passes = 2 ^ k * (64 * X.ell) := by
    have h3 := passes_mul_θ hX
    rw [hk, ← div_eq_mul_inv, div_eq_iff (by positivity)] at h3
    have h4 : (X.passes : ℝ) = ((64 * X.ell * 2 ^ k : ℕ) : ℝ) := by rw [h3]; push_cast; ring
    rw [Nat.cast_injective h4, mul_comm]
  rw [h2, pow_mul (1 + X.θ)]
  exact pow_le_pow_left₀ zero_le_two h1 _

/-- `Δ 2^(52 ℓ) ≤ θ²`. -/
theorem Δ_le_θ_sq {X : BoxData R C} (hX : X.IsValid) :
    X.Δ * 2 ^ (52 * X.ell) ≤ X.θ ^ 2 := by
  have h : ((2 ^ (6 * X.ell))⁻¹ : ℝ) ^ 2 ≤ X.θ ^ 2 := pow_le_pow_left₀ (by positivity) hX.le_θ 2
  refine le_trans (le_of_eq ?_) h
  have e : 64 * X.ell = 52 * X.ell + 6 * X.ell * 2 := by ring
  unfold Δ
  rw [e, pow_add, mul_inv, mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul, inv_pow,
    pow_mul (2 : ℝ) (6 * X.ell) 2]

/-- `2^11 ℓ ≤ 2^(52 ℓ)`. -/
theorem mul_ell_le {X : BoxData R C} (hX : X.IsValid) :
    (2 ^ 11 * X.ell : ℝ) ≤ 2 ^ (52 * X.ell) := by
  have h1 : X.ell ≤ 2 ^ X.ell := Nat.lt_two_pow_self.le
  have h2 : 2 ^ 11 * X.ell ≤ 2 ^ (52 * X.ell) :=
    calc 2 ^ 11 * X.ell ≤ 2 ^ X.ell * 2 ^ X.ell :=
          Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by have := hX.ell_ge; omega)) h1
      _ = 2 ^ (X.ell + X.ell) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  exact_mod_cast h2

/-- `2^11 ℓ Δ ≤ θ²`. -/
theorem ell_mul_Δ_le {X : BoxData R C} (hX : X.IsValid) : 2 ^ 11 * X.ell * X.Δ ≤ X.θ ^ 2 := by
  refine le_trans ?_ (Δ_le_θ_sq hX)
  rw [mul_comm X.Δ]
  exact mul_le_mul_of_nonneg_right (mul_ell_le hX) X.Δ_pos.le

/-- `T · 32 D Δ / θ ≤ D`: all passes together increase the potential by at most `D`. -/
theorem total_increase_le {X : BoxData R C} (hX : X.IsValid) :
    X.passes * (32 * X.D * X.Δ / X.θ) ≤ X.D := by
  have hθ := θ_pos hX
  have e : (X.passes : ℝ) * (32 * X.D * X.Δ / X.θ) =
      X.D * (2 ^ 11 * X.ell * X.Δ) / X.θ ^ 2 := by
    rw [mul_div_assoc', div_eq_div_iff hθ.ne' (by positivity)]
    linear_combination (32 * X.D * X.Δ * X.θ) * passes_mul_θ hX
  rw [e, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (ell_mul_Δ_le hX) (Nat.cast_nonneg _)

/-! ### Bounds at every time -/

/-- The bound `eq:psilower` of the paper: `Ψ ≥ ‖p‖₁ - (D + μ ‖p‖₁) / 8`. -/
theorem psi_lower {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hp : ∀ j, 0 < s.p j)
    {z : R → ℝ} (hz : X.InBox z) :
    ∑ j, s.p j - (X.D + (2 ^ 16)⁻¹ * ∑ j, s.p j) / 8 ≤ X.Ψ z s := by
  have h1 := sum_stepSize_le hX hp
  have h2 : ∀ i, -(X.stepSize s.p i / 8) ≤ X.stepSize s.p i * (s.x i ^ 2 / 2 - s.x i * z i) :=
    fun i => by
    have ha := X.one_le_stepSize hp i
    have h3 : z i ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (InBox.abs_le hX.box hz i) 2
    have h4 : -(1 / 8) ≤ s.x i ^ 2 / 2 - s.x i * z i := by linarith [sq_nonneg (s.x i - z i)]
    linarith [mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ X.stepSize s.p i)]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  rw [Finset.sum_neg_distrib, ← Finset.sum_div] at h3
  unfold Ψ
  simp only [fun j => abs_of_pos (hp j)]
  linarith

/-- If `Γ + Ψ ≤ 4 D` for all points of the box, then `‖p‖₁ ≤ 8 D`. -/
theorem sum_p_le {X : BoxData R C} (hX : X.IsValid) {s : BoxState R C} (hs : X.IsRanged s)
    (h : ∀ z, X.InBox z → X.Γ z s + X.Ψ z s ≤ 4 * X.D) : ∑ j, s.p j ≤ 8 * X.D := by
  have h1 := h _ hs.inBox
  have h2 := psi_lower hX hs.p_pos hs.inBox
  have h3 : X.Γ s.ybar s = 0 := by simp [Γ]
  have hD := one_le_D hX
  rw [h3] at h1
  norm_num [-Fintype.sum_sum_type] at h2
  linarith

/-- The value of the potential at the start is at most `3 D`. -/
theorem start_potential {X : BoxData R C} (hX : X.IsValid) {z : R → ℝ} (hz : X.InBox z) :
    X.Γ z X.start + X.Ψ z X.start ≤ 3 * X.D := by
  have hθ := θ_pos hX
  have h1 : X.Ψ z X.start = (Fintype.card (C ⊕ C) : ℝ) := by
    have : ∀ i, X.stepSize X.start.p i * (X.start.x i ^ 2 / 2 - X.start.x i * z i) = 0 :=
      fun i => by simp [start]
    unfold Ψ
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const_zero, add_zero]
    simp [start, -Fintype.sum_sum_type, -Fintype.card_sum]
  have h2 : X.Γ z X.start = ∑ i, (2 ^ (8 * X.ell))⁻¹ * X.c i * -z i := by
    unfold Γ dotProduct
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [start, Pi.sub_apply, Pi.zero_apply]
    rw [div_eq_iff hθ.ne']; ring
  have h3 : X.Γ z X.start ≤ X.D := by
    rw [h2]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp [D])
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ (8 * X.ell))⁻¹)]
    have h4 : (2 ^ (8 * X.ell))⁻¹ * |X.c i| ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hX.cost_le i
    exact (mul_le_mul h4 ((InBox.abs_le hX.box hz i).trans (by norm_num)) (abs_nonneg _)
      zero_le_one).trans (mul_one _).le
  rw [h1]
  linarith [card_cols_le hX]

theorem isRanged_stateAt {X : BoxData R C} (hX : X.IsValid) (t : ℕ) : X.IsRanged (X.stateAt t) :=
  ⟨(stateAt_ranges hX t).1, (stateAt_ranges hX t).2.2⟩

/-- `Γ + Ψ ≤ 4 D` at every time, for all points of the box. -/
theorem potential_le {X : BoxData R C} (hX : X.IsValid) {t : ℕ} (ht : t ≤ X.passes) :
    ∀ z, X.InBox z → X.Γ z (X.stateAt t) + X.Ψ z (X.stateAt t) ≤ 4 * X.D := by
  have hΔ := X.Δ_pos
  have hθ := θ_pos hX
  have hinc : 0 ≤ 32 * X.D * X.Δ / X.θ := by positivity
  have h1 : ∀ t ≤ X.passes, (t : ℝ) * (32 * X.D * X.Δ / X.θ) ≤ X.D := fun t ht =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) hinc).trans (total_increase_le hX)
  have h2 : ∀ t ≤ X.passes, ∀ z, X.InBox z → X.Γ z (X.stateAt t) + X.Ψ z (X.stateAt t) ≤
      3 * X.D + t * (32 * X.D * X.Δ / X.θ) := by
    intro t
    induction t with
    | zero =>
      intro _ z hz
      have e : X.stateAt 0 = X.start := rfl
      rw [e, Nat.cast_zero, zero_mul, add_zero]
      exact start_potential hX hz
    | succ t ih =>
      intro ht z hz
      have h3 := ih (by omega)
      have h4 : ∑ j, |(X.stateAt t).p j| ≤ 8 * X.D := by
        simp only [fun j => abs_of_pos ((stateAt_ranges hX t).1 j)]
        refine sum_p_le hX (isRanged_stateAt hX t) fun z hz => ?_
        linarith [h3 z hz, h1 t (by omega)]
      have h5 := X.lemma_7_5 hX (by omega : t < X.passes) h4 z hz
      push_cast
      linarith [h3 z hz]
  intro z hz
  linarith [h2 t ht z hz, h1 t ht]

/-- `‖p‖₁ ≤ 8 D` at every time. -/
theorem sum_p_stateAt_le {X : BoxData R C} (hX : X.IsValid) {t : ℕ} (ht : t ≤ X.passes) :
    ∑ j, (X.stateAt t).p j ≤ 8 * X.D :=
  sum_p_le hX (isRanged_stateAt hX t) (potential_le hX ht)

/-! ### Small error -/

/-- The derivative of `ln (1 - s + s²) + s` is `s (1 + s) / (1 - s + s²)`. -/
theorem Lemma7_1.hasDerivAt_log_add (s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (1 - s + s ^ 2) + s)
      (s * (1 + s) / (1 - s + s ^ 2)) s := by
  have h0 : 0 < 1 - s + s ^ 2 := by linarith [sq_nonneg (s - 1 / 2)]
  have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2) (-1 + 2 * s) s :=
    (((hasDerivAt_id' s).const_sub 1).fun_add (hasDerivAt_pow 2 s)).congr_deriv (by norm_num)
  refine ((h1.log h0.ne').fun_add (hasDerivAt_id' s)).congr_deriv ?_
  rw [div_add_one h0.ne']
  congr 1
  ring

/-- `ln (1 - s + s²) ≥ -s` for `|s| ≤ 1/2`. The two sides agree at `s = 0`, and the derivative of their
difference has the sign of `s`. -/
theorem Lemma7_1.neg_le_log {s : ℝ} (hs : |s| ≤ 1 / 2) : -s ≤ Real.log (1 - s + s ^ 2) := by
  set f : ℝ → ℝ := fun s => Real.log (1 - s + s ^ 2) + s with hf
  have hd : ∀ x, HasDerivAt f (x * (1 + x) / (1 - x + x ^ 2)) x := hasDerivAt_log_add
  have hc : ∀ S, ContinuousOn f S := fun S x _ => (hd x).continuousAt.continuousWithinAt
  have hpos : ∀ x : ℝ, 0 < 1 - x + x ^ 2 := fun x => by linarith [sq_nonneg (x - 1 / 2)]
  have h0 : f 0 = 0 := by simp [hf]
  obtain ⟨hl, hr⟩ := abs_le.1 hs
  have h : f 0 ≤ f s := by
    rcases le_total 0 s with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (hc _)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        ⟨le_rfl, by norm_num⟩ ⟨h, hr⟩ h
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      exact div_nonneg (mul_nonneg hx.1.le (by linarith [hx.1])) (hpos x).le
    · refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0) (hc _)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        ⟨hl, h⟩ ⟨by norm_num, le_rfl⟩ h
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])) (hpos x).le
  rw [h0] at h
  have h2 : f s = Real.log (1 - s + s ^ 2) + s := rfl
  linarith

/-- `-∑ q ≤ ln p`, since the weights are rounded up. -/
theorem Lemma7_1.neg_sum_le_log_p {X : BoxData R C} (hX : X.IsValid) (j : C ⊕ C) (n : ℕ) :
    -∑ t ∈ Finset.range n, X.passQ (X.stateAt t) j ≤ Real.log ((X.stateAt n).p j) := by
  induction n with
  | zero => simp [stateAt, start]
  | succ n ih =>
    have hs := isRanged_stateAt hX n
    have hp := hs.p_pos j
    have hq := (abs_passQ_le hX hs.inBox j).trans (by norm_num : ((2 : ℝ) ^ 16)⁻¹ ≤ 1 / 2)
    set q := X.passQ (X.stateAt n) j with hqdef
    have h0 : 0 < 1 - q + q ^ 2 := by linarith [sq_nonneg (q - 1 / 2)]
    have h1 : (X.stateAt n).p j * (1 - q + q ^ 2) ≤ (X.stateAt (n + 1)).p j := by
      rw [stateAt_succ]
      exact X.le_roundUp _
    have h2 := Real.log_le_log (mul_pos hp h0) h1
    rw [Real.log_mul hp.ne' h0.ne'] at h2
    rw [Finset.sum_range_succ, neg_add]
    linarith [neg_le_log hq]

/-- `8 D ≤ e^ℓ`. -/
theorem eight_mul_D_le {X : BoxData R C} (hX : X.IsValid) : 8 * (X.D : ℝ) ≤ Real.exp X.ell := by
  have h1 : (X.D : ℝ) ≤ 2 ^ X.ell := by exact_mod_cast hX.rows_le
  have h2 : (8 : ℝ) ≤ (5 / 4) ^ X.ell :=
    le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5 / 4) hX.ell_ge)
  have h3 : (5 / 4 * 2 : ℝ) ^ X.ell ≤ Real.exp 1 ^ X.ell :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [mul_pow, ← Real.exp_nat_mul, mul_one] at h3
  exact (mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity)).trans h3

/-- `-∑_t q_{t,j} ≤ ln p_{T,j} ≤ ln (8 D) ≤ ℓ` for every column `j` of `A`. -/
theorem neg_sum_q_le {X : BoxData R C} (hX : X.IsValid) (j : C ⊕ C) :
    -∑ t ∈ Finset.range X.passes, X.passQ (X.stateAt t) j ≤ X.ell := by
  have hp := (stateAt_ranges hX X.passes).1
  have h1 : (X.stateAt X.passes).p j ≤ ∑ j, (X.stateAt X.passes).p j :=
    Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ j)
  have hD : (0 : ℝ) < 8 * X.D := by linarith [one_le_D hX]
  calc _ ≤ Real.log ((X.stateAt X.passes).p j) := Lemma7_1.neg_sum_le_log_p hX j X.passes
    _ ≤ Real.log (8 * X.D) := Real.log_le_log (hp j) (h1.trans (sum_p_stateAt_le hX le_rfl))
    _ ≤ X.ell := (Real.log_le_iff_le_exp hD).2 (eight_mul_D_le hX)

omit [Fintype C] in
theorem A_transpose_inl (u : R → ℝ) (j : C) : (X.Aᵀ *ᵥ u) (.inl j) = (X.Mᵀ *ᵥ u) j := rfl

omit [Fintype C] in
theorem A_transpose_inr (u : R → ℝ) (j : C) : (X.Aᵀ *ᵥ u) (.inr j) = -(X.Mᵀ *ᵥ u) j := by
  change ∑ i, (-X.M) i j * u i = -∑ i, X.M i j * u i
  simp [Finset.sum_neg_distrib]

/-- Each column of `M` appears in `A` with both signs, so `|∑_t q_{t,j}| ≤ ℓ`. -/
theorem abs_sum_q_le {X : BoxData R C} (hX : X.IsValid) (j : C) :
    |∑ t ∈ Finset.range X.passes, X.passQ (X.stateAt t) (.inl j)| ≤ X.ell := by
  have h1 := neg_sum_q_le hX (.inl j)
  have h2 := neg_sum_q_le hX (.inr j)
  have h3 : ∀ t, X.passQ (X.stateAt t) (.inr j) = -X.passQ (X.stateAt t) (.inl j) := fun t =>
    X.A_transpose_inr _ j
  simp only [h3, Finset.sum_neg_distrib, neg_neg] at h2
  rw [abs_le]; constructor <;> linarith

/-- In one pass the average changes by `θ / (1 + θ) (y - ȳ)` and a rounding of at most `Δ`. -/
theorem abs_ybar_step_le {X : BoxData R C} (hX : X.IsValid) (s : BoxState R C) (i : R) :
    |((X.pass s).ybar - s.ybar - (X.θ / (1 + X.θ)) • (X.passY s - s.ybar)) i| ≤ X.Δ := by
  have hθ := θ_pos hX
  have e : ((X.pass s).ybar - s.ybar - (X.θ / (1 + X.θ)) • (X.passY s - s.ybar)) i =
      (X.pass s).ybar i - (s.ybar i + X.θ * X.passY s i) / (1 + X.θ) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]
  set mid := (s.ybar i + X.θ * X.passY s i) / (1 + X.θ)
  have h : (X.pass s).ybar i = X.roundDown mid ∨ (X.pass s).ybar i = X.roundUp mid := by
    change ite _ _ _ = _ ∨ ite _ _ _ = _
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  have := X.Δ_pos
  rw [abs_le]
  rcases h with h | h <;> rw [h] <;> constructor <;>
    linarith [X.roundDown_le mid, X.lt_roundDown_add mid, X.le_roundUp mid, X.roundUp_lt_add mid]

/-- The average is `θ / (1 + θ)` times the sum of the `y_t - ȳ_t`, up to the roundings. We state this
after a multiplication with `Aᵀ`. -/
theorem abs_ybar_sub_le {X : BoxData R C} (hX : X.IsValid) (j : C ⊕ C) (n : ℕ) :
    |(X.Aᵀ *ᵥ (X.stateAt n).ybar) j -
      X.θ / (1 + X.θ) * ∑ t ∈ Finset.range n, X.passQ (X.stateAt t) j| ≤
      n * ((2 ^ 16)⁻¹ * X.Δ) := by
  induction n with
  | zero =>
    have : (X.stateAt 0).ybar = 0 := rfl
    simp [this]
  | succ n ih =>
    have h := abs_A_transpose_mulVec_le_of_le hX X.Δ_pos.le
      (abs_ybar_step_le hX (X.stateAt n)) j
    rw [mulVec_sub, mulVec_sub, mulVec_smul] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [stateAt_succ, Finset.sum_range_succ]
    change |_ - _ - X.θ / (1 + X.θ) * X.passQ (X.stateAt n) j| ≤ _ at h
    push_cast
    rw [abs_le] at *
    constructor <;> linarith

/-- `‖Mᵀ ȳ‖_∞ ≤ 2 ℓ θ` for the output. -/
theorem abs_output_le {X : BoxData R C} (hX : X.IsValid) (j : C) :
    |(X.Mᵀ *ᵥ X.output) j| ≤ 2 * X.ell * X.θ := by
  have hθ := θ_pos hX
  have h1 := abs_ybar_sub_le hX (.inl j) X.passes
  have h2 := abs_sum_q_le hX j
  rw [A_transpose_inl] at h1
  change |(X.Mᵀ *ᵥ X.output) j - _| ≤ _ at h1
  set S := ∑ t ∈ Finset.range X.passes, X.passQ (X.stateAt t) (.inl j)
  have h3 : |X.θ / (1 + X.θ) * S| ≤ X.θ * X.ell := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (div_le_self hθ.le (by linarith)) h2 (abs_nonneg _) hθ.le
  have h4 : X.passes * ((2 ^ 16)⁻¹ * X.Δ) ≤ X.ell * X.θ := by
    refine le_of_mul_le_mul_right ?_ hθ
    have e : X.passes * ((2 ^ 16)⁻¹ * X.Δ) * X.θ = 64 * X.ell * ((2 ^ 16)⁻¹ * X.Δ) := by
      linear_combination ((2 ^ 16)⁻¹ * X.Δ) * passes_mul_θ hX
    have h5 := ell_mul_Δ_le hX
    have h6 : (1 : ℝ) ≤ X.ell := by exact_mod_cast (by have := hX.ell_ge; omega : 1 ≤ X.ell)
    have h7 : X.θ ^ 2 ≤ X.ell * X.θ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h6
    have h8 : 0 ≤ X.ell * X.Δ := mul_nonneg (Nat.cast_nonneg _) X.Δ_pos.le
    rw [e]
    norm_num
    linarith
  rw [abs_le] at *
  constructor <;> linarith

/-! ### Small cost -/

/-- One step of unrolling the recursion of `d`, against a vector `w` with `Aᵀ w = 0`. -/
theorem d_step {X : BoxData R C} (s : BoxState R C) {w : R → ℝ} (hw : X.Aᵀ *ᵥ w = 0)
    (hw1 : ∀ i, |w i| ≤ 1) :
    (1 + X.θ) * ∑ i, s.d i * w i - X.D * X.Δ ≤ ∑ i, (X.pass s).d i * w i := by
  have hv : ∑ i, X.passV s i * w i = 0 := by
    have h := X.sum_A_mulVec_mul (X.passRho s) w
    rw [hw] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    have e : ∀ i, X.passV s i * w i = (1 + X.θ) * ((X.A *ᵥ X.passRho s) i * w i) := fun i =>
      mul_assoc _ _ _
    simp only [e]
    rw [← Finset.mul_sum, h, mul_zero]
  have h1 : ∀ i, (1 + X.θ) * (s.d i * w i) - X.θ * (X.passV s i * w i) - X.Δ ≤
      (X.pass s).d i * w i := fun i => by
    have h2 := X.abs_toZero_sub_le ((1 + X.θ) * s.d i - X.θ * X.passV s i)
    have h3 : -((X.pass s).d i - ((1 + X.θ) * s.d i - X.θ * X.passV s i)) * w i ≤ X.Δ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg]
      exact (mul_le_mul h2 (hw1 i) (abs_nonneg _) X.Δ_pos.le).trans (mul_one _).le
    linarith
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h2
  unfold D
  linarith

/-- The recursion of `d`, unrolled from the end to the start. -/
theorem d_unroll {X : BoxData R C} (hX : X.IsValid) {w : R → ℝ} (hw : X.Aᵀ *ᵥ w = 0)
    (hw1 : ∀ i, |w i| ≤ 1) (n : ℕ) :
    (1 + X.θ) ^ n * (∑ i, X.start.d i * w i - X.D * X.Δ / X.θ) ≤
      ∑ i, (X.stateAt n).d i * w i - X.D * X.Δ / X.θ := by
  have hθ := θ_pos hX
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    have h := d_step (X.stateAt n) hw hw1
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + X.θ)
    have h3 : X.θ * (X.D * X.Δ / X.θ) = X.D * X.Δ := mul_div_cancel₀ _ hθ.ne'
    rw [stateAt_succ, pow_succ']
    linarith

/-- `cᵀ (ȳ - z) < 1/16` for the output `ȳ` and all `z` in the box with `Mᵀ z = Mᵀ ȳ`. -/
theorem cost_output_lt {X : BoxData R C} (hX : X.IsValid) {z : R → ℝ} (hz : X.InBox z)
    (h : X.Mᵀ *ᵥ z = X.Mᵀ *ᵥ X.output) : X.c ⬝ᵥ (X.output - z) < 1 / 16 := by
  have hθ := θ_pos hX
  have hΔ := X.Δ_pos
  have hD := one_le_D hX
  have hs := isRanged_stateAt hX X.passes
  have hb : X.InBox X.output := hs.inBox
  set w := X.output - z with hwdef
  have hM : X.Mᵀ *ᵥ w = 0 := by rw [hwdef, mulVec_sub, h, sub_self]
  have hw : X.Aᵀ *ᵥ w = 0 := by
    funext j
    rcases j with j | j
    · rw [A_transpose_inl, hM]; rfl
    · rw [A_transpose_inr, hM]; simp
  have hw1 : ∀ i, |w i| ≤ 1 := fun i => by
    have h3 := abs_le.1 (InBox.abs_le hX.box hb i)
    have h4 := abs_le.1 (InBox.abs_le hX.box hz i)
    rw [hwdef, Pi.sub_apply, abs_le]; constructor <;> linarith
  -- the final value of `Γ`
  have h1 : ∑ i, (X.stateAt X.passes).d i * w i ≤ X.θ * (5 * X.D) := by
    have h2 := potential_le hX le_rfl z hz
    have h3 := psi_lower hX hs.p_pos hz
    have h4 : 0 ≤ ∑ j, (X.stateAt X.passes).p j := Finset.sum_nonneg fun j _ => (hs.p_pos j).le
    have h5 : X.Γ z (X.stateAt X.passes) ≤ 5 * X.D := by
      norm_num [-Fintype.sum_sum_type] at h3; linarith
    have h6 : X.Γ z (X.stateAt X.passes) = (∑ i, (X.stateAt X.passes).d i * w i) / X.θ := rfl
    rw [h6, div_le_iff₀ hθ] at h5
    linarith
  have h2 := d_unroll hX hw hw1 X.passes
  have hP := two_pow_le_growth hX
  set P := (1 + X.θ) ^ X.passes
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  -- the start value of `d` is `θ 2^(-8 ℓ) c`
  have h3 : ∑ i, X.start.d i * w i = X.θ * ((2 ^ (8 * X.ell))⁻¹ * X.c ⬝ᵥ w) := by
    unfold dotProduct
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [start]; ring
  rw [h3] at h2
  set Y := (2 ^ (8 * X.ell))⁻¹ * X.c ⬝ᵥ w with hY
  have hK : 0 ≤ X.D * X.Δ / X.θ := by positivity
  have h4 : X.θ * Y ≤ X.θ * (5 * X.D) / P + X.D * X.Δ / X.θ := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hP0, mul_comm]
    linarith
  -- divide by `θ`
  have h5 : Y ≤ 5 * X.D / P + X.D * X.Δ / X.θ ^ 2 := by
    refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) hθ
    field_simp
  -- the two terms
  set E : ℝ := 2 ^ X.ell with hE
  have hDE : (X.D : ℝ) ≤ E := by rw [hE]; exact_mod_cast hX.rows_le
  have hE1 : (2 : ℝ) ^ 32 ≤ E := pow_le_pow_right₀ one_le_two hX.ell_ge
  have hE0 : 0 < E := by positivity
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ (n * X.ell) = E ^ n := fun n => by
    rw [hE, ← pow_mul, mul_comm]
  rw [hpow] at hP
  have h6 : 5 * X.D / P ≤ 5 / E ^ 63 := by
    rw [div_le_div_iff₀ hP0 (by positivity)]
    calc 5 * X.D * E ^ 63 ≤ 5 * E * E ^ 63 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 5 * E ^ 64 := by ring
      _ ≤ 5 * P := by linarith
  have h7 : X.D * X.Δ / X.θ ^ 2 ≤ 1 / E ^ 51 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 := Δ_le_θ_sq hX
    rw [hpow] at h8
    calc X.D * X.Δ * E ^ 51 ≤ E * X.Δ * E ^ 51 := by gcongr
      _ = X.Δ * E ^ 52 := by ring
      _ ≤ 1 * X.θ ^ 2 := by linarith
  have h8 : 5 / E ^ 63 ≤ 5 / E ^ 51 := by
    gcongr
    · linarith
    · norm_num
  have h9 : Y ≤ 6 / E ^ 51 := by
    have : 6 / E ^ 51 = 5 / E ^ 51 + 1 / E ^ 51 := by ring
    linarith
  have h10 : X.c ⬝ᵥ w = E ^ 8 * Y := by
    rw [hY, hpow, mul_inv_cancel_left₀ (by positivity)]
  rw [h10]
  have h11 : (1 : ℝ) ≤ E ^ 42 := one_le_pow₀ (by linarith)
  calc E ^ 8 * Y ≤ E ^ 8 * (6 / E ^ 51) := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = 6 / (E * E ^ 42) := by field_simp
    _ ≤ 6 / E := by
        gcongr
        exact le_mul_of_one_le_right hE0.le h11
    _ < 1 / 16 := by
        rw [div_lt_div_iff₀ hE0 (by norm_num)]
        norm_num at hE1; linarith

/-- The average is on the grid at every time. -/
theorem onGrid_ybar (t : ℕ) (i : R) : OnGrid X.Δ ((X.stateAt t).ybar i) := by
  cases t with
  | zero => exact X.onGrid_zero
  | succ t =>
    rw [stateAt_succ]
    change OnGrid X.Δ (ite _ _ _)
    split_ifs
    · exact X.onGrid_roundDown _
    · exact X.onGrid_roundUp _

/-- **Lemma 7.1** (Signed intervals), without its running time. The output of Algorithm 5 lies in the
box and on the grid `Δ`, it has `‖Mᵀ ȳ‖_∞ ≤ 2 ℓ θ`, and `cᵀ (ȳ - z) < 1/16` for all `z` in the box with
`Mᵀ z = Mᵀ ȳ`. -/
theorem lemma_7_1 (hX : X.IsValid) :
    X.InBox X.output ∧ (∀ i, OnGrid X.Δ (X.output i)) ∧
    (∀ j, |(X.Mᵀ *ᵥ X.output) j| ≤ 2 * X.ell * X.θ) ∧
    ∀ z, X.InBox z → X.Mᵀ *ᵥ z = X.Mᵀ *ᵥ X.output → X.c ⬝ᵥ (X.output - z) < 1 / 16 :=
  ⟨(isRanged_stateAt hX X.passes).inBox, X.onGrid_ybar X.passes, abs_output_le hX,
    fun _ hz h => cost_output_lt hX hz h⟩

end BoxData

end MinCostFlowRandomizedNearLinear
