module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Mul
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma4_11

theorem errorF_pos (s : ℝ) : 0 < errorF s := by
  have h1 : 0 ≤ s⁻ := negPart_nonneg s
  have h2 : 0 ≤ s⁺ := posPart_nonneg s
  unfold errorF
  positivity

theorem errorF_of_nonpos {s : ℝ} (h : s ≤ 0) : errorF s = 1 - s := by
  rw [errorF, negPart_of_nonpos h, posPart_of_nonpos h]
  ring

theorem errorF_of_nonneg {s : ℝ} (h : 0 ≤ s) : errorF s = (1 + s)⁻¹ := by
  rw [errorF, negPart_of_nonneg h, posPart_of_nonneg h]
  ring

/-- The slope of `F` is `-1` for `s ≤ 0` and `-1 / (1 + s)²` for `s ≥ 0`. The slopes agree at `0`. -/
theorem hasDerivAt_errorF (s : ℝ) : HasDerivAt errorF (-((1 + s⁺) ^ 2)⁻¹) s := by
  have left : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 1 - x) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub 1
  have right : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun x : ℝ => (1 + x)⁻¹) (-((1 + t) ^ 2)⁻¹) t := fun t ht => by
    have h := ((hasDerivAt_id t).const_add 1).fun_inv (by simp only [id]; positivity)
    simpa [neg_div] using h
  rcases lt_trichotomy s 0 with h | h | h
  · rw [posPart_of_nonpos h.le]
    have h2 := (left s).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun x hx => errorF_of_nonpos (le_of_lt hx))
    simpa using h2
  · subst h
    have h1 : HasDerivWithinAt errorF (-1) (Set.Iic 0) 0 :=
      (left 0).hasDerivWithinAt.congr (fun x hx => errorF_of_nonpos hx) (errorF_of_nonpos le_rfl)
    have h2 : HasDerivWithinAt errorF (-1) (Set.Ici 0) 0 := by
      have := (right 0 le_rfl).hasDerivWithinAt.congr (s := Set.Ici 0)
        (fun x hx => errorF_of_nonneg hx) (errorF_of_nonneg le_rfl)
      simpa using this
    have h3 := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
    simpa using h3
  · rw [posPart_of_nonneg h.le]
    exact (right s h.le).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun x hx => errorF_of_nonneg (le_of_lt hx))

/-- `F` is convex, since its slope is nondecreasing. -/
theorem convexOn_errorF : ConvexOn ℝ Set.univ errorF := by
  apply Monotone.convexOn_univ_of_deriv (fun s => (hasDerivAt_errorF s).differentiableAt)
  intro s t hst
  rw [(hasDerivAt_errorF s).deriv, (hasDerivAt_errorF t).deriv]
  have h1 : 0 ≤ s⁺ := posPart_nonneg s
  have h2 : s⁺ ≤ t⁺ := posPart_mono hst
  gcongr

/-- `[-s]₊²` is convex. -/
theorem convexOn_negPart_sq : ConvexOn ℝ Set.univ fun s : ℝ => s⁻ ^ 2 := by
  have h : ConvexOn ℝ Set.univ fun s : ℝ => s⁻ := by
    have h1 : ConvexOn ℝ Set.univ fun s : ℝ => -s := (concaveOn_id convex_univ).neg
    exact h1.sup (convexOn_const 0 convex_univ)
  exact h.pow (fun s _ => negPart_nonneg s) 2

/-- `F(2s) ≤ 2 F(s)`. -/
theorem errorF_two_mul_le (s : ℝ) : errorF (2 * s) ≤ 2 * errorF s := by
  rcases le_total s 0 with h | h
  · rw [errorF_of_nonpos h, errorF_of_nonpos (by linarith)]
    linarith
  · have h1 : (1 + 2 * s)⁻¹ ≤ (1 + s)⁻¹ := by
      gcongr
      linarith
    have h2 : 0 < (1 + s)⁻¹ := by positivity
    rw [errorF_of_nonneg h, errorF_of_nonneg (by linarith)]
    linarith

/-- The first equation of part (b): expand the square and use `[s]₊ - [-s]₊ = s`. -/
theorem edgeError_eq (Y Z s : ℝ) :
    edgeError Y Z s = s⁻ ^ 2 + 2 * Y * s + Y ^ 2 + Z * errorF s := by
  have h : s⁺ - s⁻ = s := posPart_sub_negPart s
  unfold edgeError
  linear_combination 2 * Y * h

end Lemma4_11

section Error

variable (J : FlowInstance V E) {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}
  (hy : J.IsOptimalPair y Pstar)

include hy

/-- **Lemma 4.11.** Let `Y = γ y_e` and `Z = γ g_e`. (a) The three terms of the error are
nonnegative, so `|[-s]₊ - Y| ≤ √E` and `2 Y [s]₊ ≤ E`. (b) `E = [-s]₊² + 2 Y s + Y² + Z F(s)`, and `E`
is convex in `s`. (c) `E_{2γ,e}(2 s) ≤ 4 E_{γ,e}(s)`. -/
theorem lemma_4_11 (e : SplitEdge J) {γ : ℝ} (hγ : 0 < γ) :
    let Y := γ * y e
    let Z := γ * J.slack y Pstar e
    (∀ s, (0 ≤ (s⁻ - Y) ^ 2 ∧ 0 ≤ 2 * Y * s⁺ ∧ 0 ≤ Z * errorF s) ∧
      |s⁻ - Y| ≤ √(edgeError Y Z s) ∧ 2 * Y * s⁺ ≤ edgeError Y Z s) ∧
    ((∀ s, edgeError Y Z s = s⁻ ^ 2 + 2 * Y * s + Y ^ 2 + Z * errorF s) ∧
      ConvexOn ℝ Set.univ (edgeError Y Z)) ∧
    ∀ s, edgeError (2 * γ * y e) (2 * γ * J.slack y Pstar e) (2 * s) ≤ 4 * edgeError Y Z s := by
  intro Y Z
  have hY : 0 ≤ Y := mul_nonneg hγ.le (hy.solution.2 e)
  have hZ : 0 ≤ Z := mul_nonneg hγ.le (hy.slack_nonneg e)
  have terms : ∀ s, 0 ≤ (s⁻ - Y) ^ 2 ∧ 0 ≤ 2 * Y * s⁺ ∧ 0 ≤ Z * errorF s := fun s =>
    ⟨sq_nonneg _, mul_nonneg (by linarith) (posPart_nonneg s),
      mul_nonneg hZ (Lemma4_11.errorF_pos s).le⟩
  refine ⟨fun s => ⟨terms s, ?_, ?_⟩, ⟨Lemma4_11.edgeError_eq Y Z, ?_⟩, fun s => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := terms s
    apply Real.abs_le_sqrt
    unfold edgeError
    linarith
  · obtain ⟨h1, h2, h3⟩ := terms s
    unfold edgeError
    linarith
  · have hlin : ConvexOn ℝ Set.univ fun s : ℝ => 2 * Y * s + Y ^ 2 :=
      ((LinearMap.mulLeft ℝ (2 * Y)).convexOn convex_univ).add_const (Y ^ 2)
    have hF : ConvexOn ℝ Set.univ fun s : ℝ => Z * errorF s := Lemma4_11.convexOn_errorF.smul hZ
    have h := (Lemma4_11.convexOn_negPart_sq.add hlin).add hF
    refine h.congr fun s _ => ?_
    simp only [Pi.add_apply]
    rw [Lemma4_11.edgeError_eq]
    ring
  · have h1 : (2 * s)⁻ = 2 * s⁻ := by
      rcases le_total s 0 with h | h
      · rw [negPart_of_nonpos h, negPart_of_nonpos (by linarith)]
        ring
      · rw [negPart_of_nonneg h, negPart_of_nonneg (by linarith)]
        ring
    have h2 : (2 * s)⁺ = 2 * s⁺ := by
      have h3 := posPart_sub_negPart (2 * s)
      have h4 := posPart_sub_negPart s
      linarith
    have h3 : Z * errorF (2 * s) ≤ Z * (2 * errorF s) :=
      mul_le_mul_of_nonneg_left (Lemma4_11.errorF_two_mul_le s) hZ
    calc edgeError (2 * γ * y e) (2 * γ * J.slack y Pstar e) (2 * s)
        = 4 * (s⁻ - Y) ^ 2 + 4 * (2 * Y * s⁺) + 2 * (Z * errorF (2 * s)) := by
          unfold edgeError
          rw [h1, h2]
          simp only [Y, Z]
          ring
      _ ≤ 4 * edgeError Y Z s := by
          unfold edgeError
          linarith

end Error

end MinCostFlowRandomizedNearLinear
