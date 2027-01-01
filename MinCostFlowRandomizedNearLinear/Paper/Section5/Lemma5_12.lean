module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_8

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma5_12

open Lemma5_8

/-- A function that agrees with `g` on `s ≤ 0` and with `k` on `s ≥ 0` is differentiable if `g` and
`k` are, with the same derivative at zero. -/
theorem hasDerivAt_of_halves {f g k d : ℝ → ℝ} (hg : ∀ s ≤ 0, f s = g s)
    (hk : ∀ s, 0 ≤ s → f s = k s)
    (dg : ∀ s ≤ 0, HasDerivAt g (d s) s) (dk : ∀ s, 0 ≤ s → HasDerivAt k (d s) s) (s : ℝ) :
    HasDerivAt f (d s) s := by
  have h1 : ∀ s ≤ 0, HasDerivWithinAt f (d s) (Set.Iic 0) s := fun s hs =>
    (dg s hs).hasDerivWithinAt.congr (fun r hr => hg r hr) (hg s hs)
  have h2 : ∀ s, 0 ≤ s → HasDerivWithinAt f (d s) (Set.Ici 0) s := fun s hs =>
    (dk s hs).hasDerivWithinAt.congr (fun r hr => hk r hr) (hk s hs)
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact (h1 s hs.le).hasDerivAt (Iic_mem_nhds hs)
  · have h3 := (h1 0 le_rfl).union (h2 0 le_rfl)
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
  · exact (h2 s hs.le).hasDerivAt (Ici_mem_nhds hs)

/-- The slope of `F` is `-1` for `s ≤ 0` and `-1 / (1 + s)²` for `s ≥ 0`. -/
theorem hasDerivAt_errorF (s : ℝ) : HasDerivAt errorF (-(1 / (1 + s⁺) ^ 2)) s := by
  refine hasDerivAt_of_halves (g := fun s => -s + 1) (k := fun s => (1 + s)⁻¹)
    (d := fun s => -(1 / (1 + s⁺) ^ 2)) ?_ ?_ ?_ ?_ s
  · intro s hs
    simp [errorF, negPart_of_nonpos hs, posPart_of_nonpos hs]
  · intro s hs
    simp [errorF, negPart_of_nonneg hs, posPart_of_nonneg hs]
  · intro s hs
    have h := (hasDerivAt_id s).neg.add_const (1 : ℝ)
    simpa [posPart_of_nonpos hs] using h
  · intro s hs
    have h := ((hasDerivAt_id s).const_add (1 : ℝ)).fun_inv (by simp only [id]; linarith)
    simpa [posPart_of_nonneg hs, neg_div] using h

theorem errorF_pos (s : ℝ) : 0 < errorF s :=
  (one_div_pos.2 (one_add_posPart_pos s)).trans_le (one_div_le_errorF s)

/-- `|F'| ≤ F`, since `1 / (1 + [s]₊)² ≤ 1 / (1 + [s]₊) ≤ F(s)`. -/
theorem abs_deriv_errorF_le (s : ℝ) : |-(1 / (1 + s⁺) ^ 2)| ≤ errorF s := by
  have h0 := one_add_posPart_pos s
  rw [abs_neg, abs_of_pos (by positivity)]
  refine le_trans (one_div_le_one_div_of_le h0 ?_) (one_div_le_errorF s)
  exact le_self_pow₀ (by linarith [posPart_nonneg s]) (by norm_num)

/-- `F(s + t) ≤ exp |t| F(s)`, since `|F'| ≤ F` everywhere. -/
theorem errorF_add_le_exp (s t : ℝ) : errorF (s + t) ≤ Real.exp |t| * errorF s := by
  have hlog : ∀ r ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun r => Real.log (errorF r))
      (-(1 / (1 + r⁺) ^ 2) / errorF r) Set.univ r := fun r _ =>
    ((hasDerivAt_errorF r).log (errorF_pos r).ne').hasDerivWithinAt
  have hbound : ∀ r ∈ (Set.univ : Set ℝ), ‖-(1 / (1 + r⁺) ^ 2) / errorF r‖ ≤ 1 := fun r _ => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (errorF_pos r), div_le_one (errorF_pos r)]
    exact abs_deriv_errorF_le r
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hlog hbound
    (Set.mem_univ s) (Set.mem_univ (s + t))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, add_sub_cancel_left] at h
  have h1 : Real.log (errorF (s + t)) ≤ |t| + Real.log (errorF s) := by
    linarith [(abs_le.1 h).2]
  calc errorF (s + t) = Real.exp (Real.log (errorF (s + t))) := (Real.exp_log (errorF_pos _)).symm
    _ ≤ Real.exp (|t| + Real.log (errorF s)) := Real.exp_le_exp.2 h1
    _ = Real.exp |t| * errorF s := by rw [Real.exp_add, Real.exp_log (errorF_pos s)]

/-- The first two terms `G(s)` of the error of one edge. -/
noncomputable def errorG (Y s : ℝ) : ℝ :=
  (s⁻ - Y) ^ 2 + 2 * Y * s⁺

/-- `G(s) = [-s]₊² + 2 Y s + Y²`, as in Lemma 4.11(b). -/
theorem errorG_eq (Y s : ℝ) : errorG Y s = s⁻ ^ 2 + 2 * Y * s + Y ^ 2 := by
  rw [errorG]
  linear_combination 2 * Y * posPart_sub_negPart s

/-- `G'(s) = 2 (Y - [-s]₊)`. -/
theorem hasDerivAt_errorG (Y s : ℝ) : HasDerivAt (errorG Y) (2 * (Y - s⁻)) s := by
  refine hasDerivAt_of_halves (g := fun s => (s + Y) ^ 2) (k := fun s => 2 * Y * s + Y ^ 2)
    (d := fun s => 2 * (Y - s⁻)) ?_ ?_ ?_ ?_ s
  · intro s hs
    rw [errorG_eq, negPart_of_nonpos hs]
    ring
  · intro s hs
    rw [errorG_eq, negPart_of_nonneg hs]
    ring
  · intro s hs
    have h := ((hasDerivAt_id s).add_const Y).pow 2
    refine h.congr_deriv ?_
    rw [negPart_of_nonpos hs]
    simp
    ring
  · intro s hs
    have h := ((hasDerivAt_id s).const_mul (2 * Y)).add_const (Y ^ 2)
    refine h.congr_deriv ?_
    rw [negPart_of_nonneg hs]
    ring

/-- `G(s + t) ≤ G(s) + t G'(s) + t²`. The derivative of `G` changes by at most `2 |ξ|` when its
argument changes by `ξ`, and this is integrated from `s` to `s + t`: the function
`θ ↦ G(s + θ t) - θ t G'(s) - θ² t²` does not increase on `[0, 1]`. -/
theorem errorG_add_le (Y s t : ℝ) :
    errorG Y (s + t) ≤ errorG Y s + t * (2 * (Y - s⁻)) + t ^ 2 := by
  have hd : ∀ θ : ℝ, HasDerivAt
      (fun θ => errorG Y (s + θ * t) - θ * (t * (2 * (Y - s⁻))) - θ ^ 2 * t ^ 2)
      (2 * (Y - (s + θ * t)⁻) * t - t * (2 * (Y - s⁻)) - 2 * θ * t ^ 2) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => s + θ * t) t θ := by
      simpa using ((hasDerivAt_id θ).mul_const t).const_add s
    have h2 : HasDerivAt (fun θ : ℝ => θ * (t * (2 * (Y - s⁻)))) (t * (2 * (Y - s⁻))) θ := by
      simpa using (hasDerivAt_id θ).mul_const (t * (2 * (Y - s⁻)))
    have h3 : HasDerivAt (fun θ : ℝ => θ ^ 2 * t ^ 2) (2 * θ * t ^ 2) θ := by
      simpa using ((hasDerivAt_id θ).pow 2).mul_const (t ^ 2)
    exact (((hasDerivAt_errorG Y (s + θ * t)).comp θ h1).sub h2).sub h3
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
    (fun θ _ => (hd θ).continuousAt.continuousWithinAt) (fun θ _ => (hd θ).hasDerivWithinAt)
    (fun θ hθ => by
      rw [interior_Icc] at hθ
      have h1 : |s⁻ - (s + θ * t)⁻| ≤ θ * |t| := by
        rw [negPart_def, negPart_def]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [show -s - -(s + θ * t) = θ * t by ring, abs_mul, abs_of_pos hθ.1]
      have h2 : (s⁻ - (s + θ * t)⁻) * t ≤ θ * |t| * |t| :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg t))
      have h3 : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
      have h4 : θ * |t| * |t| = θ * t ^ 2 := by rw [mul_assoc, h3]
      linarith)
  have h := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [one_mul, zero_mul, add_zero, one_pow, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  linarith

/-- The second step for `G`: `G(s + t) ≤ (√G(s) + |t|)² ≤ 2 G(s) + 1`. -/
theorem errorG_step {Y s t : ℝ} (hY : 0 ≤ Y) (ht : |t| ≤ 1 / 16) :
    errorG Y (s + t) ≤ 2 * errorG Y s + 1 := by
  have h0 : (s⁻ - Y) ^ 2 ≤ errorG Y s :=
    le_add_of_nonneg_right (mul_nonneg (by linarith) (posPart_nonneg s))
  have hG : 0 ≤ errorG Y s := (sq_nonneg _).trans h0
  have h1 : |Y - s⁻| ≤ √(errorG Y s) := by
    rw [abs_sub_comm]
    exact Real.abs_le_sqrt h0
  have h2 : t * (2 * (Y - s⁻)) ≤ 2 * |t| * √(errorG Y s) := by
    calc t * (2 * (Y - s⁻)) ≤ |t * (2 * (Y - s⁻))| := le_abs_self _
      _ = 2 * |t| * |Y - s⁻| := by
          rw [abs_mul, abs_mul, abs_two]
          ring
      _ ≤ 2 * |t| * √(errorG Y s) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : errorG Y (s + t) ≤ (√(errorG Y s) + |t|) ^ 2 := by
    calc errorG Y (s + t) ≤ errorG Y s + 2 * |t| * √(errorG Y s) + t ^ 2 := by
          linarith [errorG_add_le Y s t]
      _ = (√(errorG Y s) + |t|) ^ 2 := by
          linear_combination -Real.sq_sqrt hG - sq_abs t
  have h4 : |t| ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
  linarith [sq_nonneg (√(errorG Y s) - |t|), Real.sq_sqrt hG]

/-- The second step for `F`: `F(s + t) ≤ exp |t| F(s) ≤ 2 F(s)`. -/
theorem errorF_step {s t : ℝ} (ht : |t| ≤ 1 / 16) : errorF (s + t) ≤ 2 * errorF s := by
  refine (errorF_add_le_exp s t).trans (mul_le_mul_of_nonneg_right ?_ (errorF_pos s).le)
  have h1 : (2 : ℝ)⁻¹ ≤ Real.exp (-|t|) := by linarith [Real.add_one_le_exp (-|t|)]
  rw [Real.exp_neg] at h1
  exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).1 h1

/-- The first step, from `s` to `s + t [s]₊`: both `G` and `F` at most double. -/
theorem first_step {Y s t : ℝ} (hY : 0 ≤ Y) (ht : |t| ≤ 1 / 16) :
    errorG Y (s + t * s⁺) ≤ 2 * errorG Y s ∧ errorF (s + t * s⁺) ≤ 2 * errorF s := by
  have hG : 0 ≤ errorG Y s :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (posPart_nonneg s))
  have hF := errorF_pos s
  rcases le_or_gt s 0 with hs | hs
  · rw [posPart_of_nonpos hs, mul_zero, add_zero]
    constructor <;> linarith
  · obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have h1 : -(1 / 16) * s ≤ t * s := mul_le_mul_of_nonneg_right ht1 hs.le
    have h2 : t * s ≤ 1 / 16 * s := mul_le_mul_of_nonneg_right ht2 hs.le
    have h3 : 0 ≤ s + t * s := by linarith
    rw [posPart_of_nonneg hs.le]
    constructor
    · rw [errorG_eq, errorG_eq, negPart_of_nonneg h3, negPart_of_nonneg hs.le]
      have h4 : Y * (t * s) ≤ Y * (1 / 16 * s) := mul_le_mul_of_nonneg_left h2 hY
      linarith [mul_nonneg hY hs.le, sq_nonneg Y]
    · rw [errorF, errorF, negPart_of_nonneg h3, negPart_of_nonneg hs.le, posPart_of_nonneg h3,
        posPart_of_nonneg hs.le, zero_add, zero_add, mul_one_div,
        div_le_div_iff₀ (by linarith) (by linarith)]
      linarith

/-- The bound of Lemma 5.12 on one edge. -/
theorem edgeError_add_le {Y Z s δ : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hδ : |δ| ≤ (1 + s⁺) / 16) :
    edgeError Y Z (s + δ) ≤ 4 * edgeError Y Z s + 1 := by
  have h0 := one_add_posPart_pos s
  -- The change is `t (1 + [s]₊)`.
  obtain ⟨t, rfl⟩ : ∃ t, δ = t * (1 + s⁺) := ⟨δ / (1 + s⁺), (div_mul_cancel₀ _ h0.ne').symm⟩
  have ht : |t| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos h0] at hδ
    exact le_of_mul_le_mul_right (by linarith) h0
  have hs : s + t * (1 + s⁺) = s + t * s⁺ + t := by ring
  obtain ⟨hG1, hF1⟩ := first_step (s := s) hY ht
  have hG2 := errorG_step (s := s + t * s⁺) hY ht
  have hF2 := errorF_step (s := s + t * s⁺) ht
  have hF : Z * errorF (s + t * s⁺ + t) ≤ Z * (4 * errorF s) :=
    mul_le_mul_of_nonneg_left (by linarith) hZ
  rw [hs]
  change errorG Y (s + t * s⁺ + t) + Z * errorF (s + t * s⁺ + t) ≤
    4 * (errorG Y s + Z * errorF s) + 1
  linarith

end Lemma5_12

open Lemma5_8 Lemma5_12

/-- **Lemma 5.12.** If `|δ_e| ≤ (1 + [s_e]₊) / 16` for every edge, then `E_γ(s + δ) ≤ 4 E_γ(s) + 2 k`. -/
theorem lemma_5_12 [Nonempty V] {J : FlowInstance V E} {y : SplitEdge J → ℝ}
    {Pstar : SplitVertex J → ℝ} {γ : ℝ} {P : SplitVertex J → ℝ} (h : IsPriceState J y Pstar γ P)
    (δ : SplitEdge J → ℝ) (hδ : ∀ e, |δ e| ≤ (1 + (J.scaledCost γ P e)⁺) / 16) :
    J.error y Pstar γ (J.scaledCost γ P + δ) ≤
      4 * J.error y Pstar γ (J.scaledCost γ P) + 2 * J.numArcs := by
  have hγ := scale_pos h
  calc J.error y Pstar γ (J.scaledCost γ P + δ)
      ≤ ∑ e, (4 * edgeError (γ * y e) (γ * J.slack y Pstar e) (J.scaledCost γ P e) + 1) :=
        Finset.sum_le_sum fun e _ => edgeError_add_le (mul_nonneg hγ.le (h.pair.solution.2 e))
          (mul_nonneg hγ.le (h.pair.slack_nonneg e)) (hδ e)
    _ = 4 * J.error y Pstar γ (J.scaledCost γ P) + 2 * J.numArcs := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          card_splitEdge, nsmul_eq_mul, FlowInstance.error]
        push_cast
        ring

end MinCostFlowRandomizedNearLinear
