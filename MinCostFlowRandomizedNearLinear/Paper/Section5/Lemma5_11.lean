module

public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_11
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_8
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_10

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma5_11

open Lemma5_8 Lemma5_10

/-- `F(l - x) ≤ 4 x` for `x, l > 0` with `x l ≥ 3/8`. -/
theorem errorF_sub_le {x l : ℝ} (hx : 0 < x) (hl : 0 < l) (hxl : 3 / 8 ≤ x * l) :
    errorF (l - x) ≤ 4 * x := by
  rcases lt_or_ge l x with h | h
  · -- Here `x² > x l > 1/4`, so `x > 1/2`.
    have h1 : x * l ≤ x * x := mul_le_mul_of_nonneg_left h.le hx.le
    have h2 : 1 / 2 < x := by
      by_contra h3
      have h4 : x * x ≤ 1 / 2 * (1 / 2) :=
        mul_le_mul (not_lt.1 h3) (not_lt.1 h3) hx.le (by norm_num)
      linarith
    rw [errorF, negPart_of_nonpos (by linarith), posPart_of_nonpos (by linarith)]
    norm_num
    linarith
  · have h0 : 0 < 1 + (l - x) := by linarith
    rw [errorF, negPart_of_nonneg (by linarith), posPart_of_nonneg (by linarith), zero_add,
      div_le_iff₀ h0]
    rcases le_or_gt 1 x with h1 | h1
    · have h2 : x * 1 ≤ x * (1 + (l - x)) := mul_le_mul_of_nonneg_left (by linarith) hx.le
      linarith
    · have h2 : 0 ≤ x * (1 - x) := mul_nonneg hx.le (by linarith)
      linarith

/-- The inequality of Lemma 5.11, for the formula of Lemma 4.11(b) at `l - x`. -/
theorem trial_error_le {x l Y Z : ℝ} (hx : 0 < x) (hl : 0 < l) (hxl : 3 / 8 ≤ x * l) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) :
    (l - x)⁻ ^ 2 + 2 * Y * (l - x) + Y ^ 2 + Z * errorF (l - x) ≤
      4 * ((x - Y) ^ 2 + Z * x + Y * l) := by
  have h1 : (l - x)⁻ ^ 2 ≤ x ^ 2 := by
    refine pow_le_pow_left₀ (negPart_nonneg _) ?_ 2
    rw [negPart_def]
    exact max_le (by linarith) hx.le
  have h2 : Z * errorF (l - x) ≤ Z * (4 * x) :=
    mul_le_mul_of_nonneg_left (errorF_sub_le hx hl hxl) hZ
  have h3 : 0 ≤ Y * l := mul_nonneg hY hl.le
  linarith [sq_nonneg (x - Y)]

end Lemma5_11

open Lemma5_8 Lemma5_10 Lemma5_11

/-- **Lemma 5.11.** `Q (u - u_*) (w - q_*/Q) + x l = (x - Y)² + Z x + Y l ≥ E_{γ,e}(l - x) / 4`. -/
theorem lemma_5_11 [Nonempty V] {J : FlowInstance V E} {y : SplitEdge J → ℝ}
    {Pstar : SplitVertex J → ℝ} {γ : ℝ} {P : SplitVertex J → ℝ} (h : IsPriceState J y Pstar γ P)
    (e : SplitEdge J) (z : ℝ) :
    let Q : ℝ := bigQ J.logN
    let v := edgeRule Q (J.scaledCost γ P e) z
    let Y := γ * y e
    let Z := γ * J.slack y Pstar e
    Q * (v.u - J.idealFlow y γ P e) * (v.w - J.idealPrice Pstar γ P e / Q) + v.x * v.l =
        (v.x - Y) ^ 2 + Z * v.x + Y * v.l ∧
      edgeError Y Z (v.l - v.x) / 4 ≤ (v.x - Y) ^ 2 + Z * v.x + Y * v.l := by
  intro Q v Y Z
  have hγ := scale_pos h
  have hQ : 1 ≤ Q := one_le_bigQ _
  have hQ0 : Q ≠ 0 := by linarith
  have hY : 0 ≤ Y := mul_nonneg hγ.le (h.pair.solution.2 e)
  have hZ : 0 ≤ Z := mul_nonneg hγ.le (h.pair.slack_nonneg e)
  obtain ⟨hx, hl, hxl, -⟩ := edgeRule_spec hQ (J.scaledCost γ P e) z
  constructor
  · set s := J.scaledCost γ P e with hs
    set a := J.edgeScales γ P e with ha
    have ha0 : a ≠ 0 := (edgeScale_pos _).ne'
    have hu : v.u - J.idealFlow y γ P e = (v.x - Y) / a := by
      change (v.x - s⁻) / a - (Y - s⁻) / a = _
      ring
    have hw : v.w - J.idealPrice Pstar γ P e / Q = a * (v.x - v.l - Y + Z) / Q := by
      rw [idealPrice_eq J y]
      change a * (s - v.l + v.x) / Q - a * (s + Y - Z) / Q = _
      ring
    have hYZ : Y * Z = 0 := by
      linear_combination γ ^ 2 * h.pair.complementary e
    have hfirst : Q * (v.u - J.idealFlow y γ P e) * (v.w - J.idealPrice Pstar γ P e / Q) =
        (v.x - Y) * (v.x - v.l - Y + Z) := by
      rw [hu, hw]
      field_simp
    rw [hfirst]
    linear_combination -hYZ
  · have h1 : edgeError Y Z (v.l - v.x) = _ := (lemma_4_11 J h.pair e hγ).2.1.1 (v.l - v.x)
    have h2 := trial_error_le hx hl hxl hY hZ
    rw [h1]
    change _ ≤ 4 * ((v.x - Y) ^ 2 + Z * v.x + Y * v.l) at h2
    linarith

end MinCostFlowRandomizedNearLinear
