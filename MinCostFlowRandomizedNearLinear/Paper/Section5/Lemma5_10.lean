module

public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_8.EdgeScale

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma5_10

open Lemma5_8

/-- The splitting of `t` in the edge rule. With `λ = p²` and `ν = λ / (p + |t|)`, the numbers
`x = ([t]₊ + ν) / (1 + λ)` and `l = ([-t]₊ + ν) / λ` are positive, `(1 + λ) x - λ l = t`, and
`3/8 ≤ x l ≤ 1`. -/
theorem edgeRule_split {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    let ν := p ^ 2 / (p + |t|)
    let x := (t⁺ + ν) / (1 + p ^ 2)
    let l := (t⁻ + ν) / p ^ 2
    (0 < ν ∧ ν ≤ p) ∧ 0 < x ∧ 0 < l ∧ (1 + p ^ 2) * x - p ^ 2 * l = t ∧
      3 / 8 ≤ x * l ∧ x * l ≤ 1 := by
  intro ν x l
  have hq : 0 < p + |t| := by positivity
  have hν : 0 < ν := by positivity
  have hp2 : 0 < p ^ 2 := by positivity
  have hl1 : p ^ 2 ≤ 1 := pow_le_one₀ hp.le hp1
  have hνp : ν ≤ p := by
    rw [div_le_iff₀ hq, sq]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg t]) hp.le
  have htp := posPart_nonneg t
  have htn := negPart_nonneg t
  have hx : 0 < x := by positivity
  have hl : 0 < l := by positivity
  have hxe : (1 + p ^ 2) * x = t⁺ + ν := mul_div_cancel₀ _ (by positivity)
  have hle : p ^ 2 * l = t⁻ + ν := mul_div_cancel₀ _ (by positivity)
  -- One of `[t]₊` and `[-t]₊` is zero and the other is `|t|`.
  have hprod : (t⁺ + ν) * (t⁻ + ν) = ν * (|t| + ν) := by
    have h0 : t⁺ * t⁻ = 0 := posPart_mul_negPart_eq_zero t
    have h1 : t⁺ + t⁻ = |t| := posPart_add_negPart t
    rw [← h1]
    linear_combination h0
  -- With `ξ = p / (p + |t|)` the product is `(1 - ξ + ξ²) / (1 + λ)`.
  set ξ := p / (p + |t|) with hξ
  have hξ0 : 0 < ξ := by positivity
  have hξ1 : ξ ≤ 1 := (div_le_one hq).2 (by linarith [abs_nonneg t])
  have hνξ : ν = p * ξ := by
    simp only [ν, hξ]
    ring
  have htξ : ξ * |t| = p * (1 - ξ) := by
    have : ξ * (p + |t|) = p := div_mul_cancel₀ _ hq.ne'
    linear_combination this
  have hxl : (1 + p ^ 2) * (x * l) = 1 - ξ + ξ ^ 2 := by
    have h : p ^ 2 * ((1 + p ^ 2) * (x * l)) = p ^ 2 * (1 - ξ + ξ ^ 2) := by
      calc p ^ 2 * ((1 + p ^ 2) * (x * l)) = ((1 + p ^ 2) * x) * (p ^ 2 * l) := by ring
        _ = ν * (|t| + ν) := by rw [hxe, hle, hprod]
        _ = p ^ 2 * (1 - ξ + ξ ^ 2) := by
          rw [hνξ]
          linear_combination p * htξ
    exact mul_left_cancel₀ hp2.ne' h
  have hxl0 : 0 < x * l := mul_pos hx hl
  refine ⟨⟨hν, hνp⟩, hx, hl, ?_, ?_, ?_⟩
  · rw [hxe, hle]
    linear_combination posPart_sub_negPart t
  · -- The numerator is at least `3/4` and `1 + λ ≤ 2`.
    have h1 : 3 / 4 ≤ (1 + p ^ 2) * (x * l) := by
      rw [hxl]
      linarith [sq_nonneg (ξ - 1 / 2)]
    have h2 : (1 + p ^ 2) * (x * l) ≤ 2 * (x * l) :=
      mul_le_mul_of_nonneg_right (by linarith) hxl0.le
    linarith
  · -- The numerator is at most `1` and `1 + λ ≥ 1`.
    have h1 : (1 + p ^ 2) * (x * l) ≤ 1 := by
      rw [hxl]
      have : ξ * ξ ≤ 1 * ξ := mul_le_mul_of_nonneg_right hξ1 hξ0.le
      linarith [sq ξ]
    have h2 : 1 * (x * l) ≤ (1 + p ^ 2) * (x * l) :=
      mul_le_mul_of_nonneg_right (by linarith) hxl0.le
    linarith

/-- `[X - λ s]₊ = (1 + λ) X` for `X = [-s]₊`: if `s < 0` then `X = -s`, and otherwise both sides are
zero. -/
theorem posPart_negPart_sub {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) :
    (s⁻ - lam * s)⁺ = (1 + lam) * s⁻ := by
  rcases le_total s 0 with hs | hs
  · rw [negPart_of_nonpos hs, posPart_of_nonneg]
    · ring
    · linarith [mul_nonneg hlam (neg_nonneg.2 hs)]
  · rw [negPart_of_nonneg hs, posPart_of_nonpos]
    · ring
    · linarith [mul_nonneg hlam hs]

/-- Lemma 5.10 for any `Q ≥ 1`. -/
theorem edgeRule_spec {Q : ℝ} (hQ : 1 ≤ Q) (s z : ℝ) :
    let v := edgeRule Q s z
    0 < v.x ∧ 0 < v.l ∧ 3 / 8 ≤ v.x * v.l ∧ v.x * v.l ≤ 1 ∧ v.u + v.w = z ∧ |v.u| ≤ 1 + |z| := by
  intro v
  set a := edgeScale s with ha
  have ha0 : 0 < a := edgeScale_pos s
  have ha1 : a ≤ 1 := edgeScale_le_one s
  have hQ0 : 0 < Q := by linarith
  have hsQ : 1 ≤ √Q := Real.one_le_sqrt.2 hQ
  have hsQ0 : 0 < √Q := by linarith
  set p := a / √Q with hp
  have hp0 : 0 < p := by positivity
  have hpa : p ≤ a := div_le_self ha0.le hsQ
  have hlam : p ^ 2 = a ^ 2 / Q := by rw [hp, div_pow, Real.sq_sqrt hQ0.le]
  set t := s⁻ + a * z - p ^ 2 * s with ht
  obtain ⟨⟨hν0, hνp⟩, hx, hl, hsplit, h38, h1⟩ := edgeRule_split hp0 (hpa.trans ha1) t
  have hvx : v.x = (t⁺ + p ^ 2 / (p + |t|)) / (1 + p ^ 2) := rfl
  have hvl : v.l = (t⁻ + p ^ 2 / (p + |t|)) / p ^ 2 := rfl
  have hvu : v.u = (v.x - s⁻) / a := rfl
  have hvw : v.w = a * (s - v.l + v.x) / Q := rfl
  rw [← hvx] at hx hsplit h38 h1
  rw [← hvl] at hl hsplit h38 h1
  refine ⟨hx, hl, h38, h1, ?_, ?_⟩
  · have hw : v.w = p ^ 2 * (s - v.l + v.x) / a := by
      rw [hvw, hlam]
      field_simp
    rw [hvu, hw, ← add_div, div_eq_iff ha0.ne']
    linear_combination hsplit + ht
  · set ν := p ^ 2 / (p + |t|)
    have hlam0 : 0 ≤ p ^ 2 := sq_nonneg p
    have hxe : (1 + p ^ 2) * v.x = t⁺ + ν := by
      rw [hvx]
      exact mul_div_cancel₀ _ (by positivity)
    have hkey : (1 + p ^ 2) * |v.x - s⁻| ≤ a * |z| + a := by
      calc (1 + p ^ 2) * |v.x - s⁻| = |(1 + p ^ 2) * (v.x - s⁻)| := by
            rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + p ^ 2)]
        _ = |(t⁺ - (s⁻ - p ^ 2 * s)⁺) + ν| := by
            rw [posPart_negPart_sub hlam0]
            congr 1
            linear_combination hxe
        _ ≤ |t⁺ - (s⁻ - p ^ 2 * s)⁺| + |ν| := abs_add_le _ _
        _ ≤ |t - (s⁻ - p ^ 2 * s)| + ν := by
            rw [abs_of_pos hν0, posPart_def, posPart_def]
            exact add_le_add (abs_max_sub_max_le_abs _ _ _) le_rfl
        _ = a * |z| + ν := by
            rw [show t - (s⁻ - p ^ 2 * s) = a * z by rw [ht]; ring, abs_mul, abs_of_pos ha0]
        _ ≤ a * |z| + a := by linarith
    have hle : |v.x - s⁻| ≤ (1 + p ^ 2) * |v.x - s⁻| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    rw [hvu, abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
    linarith

end Lemma5_10

open Lemma5_8 Lemma5_10

/-- **Lemma 5.10.** `x, l > 0`, `u + w = z`, `|u| ≤ 1 + |z|` and `3/8 ≤ x l ≤ 1`. In particular
`z ↦ (u, w)` is a row rule. -/
theorem lemma_5_10 {h : ℕ} (hh : 64 ≤ h) (s : ℝ) :
    (∀ z, 0 < (edgeRule (bigQ h) s z).x ∧ 0 < (edgeRule (bigQ h) s z).l ∧
      3 / 8 ≤ (edgeRule (bigQ h) s z).x * (edgeRule (bigQ h) s z).l ∧
      (edgeRule (bigQ h) s z).x * (edgeRule (bigQ h) s z).l ≤ 1) ∧
    IsRowRule fun z => ((edgeRule (bigQ h) s z).u, (edgeRule (bigQ h) s z).w) := by
  -- The proof needs only `Q ≥ 1`, which holds for every `h`.
  have _ := hh
  have hQ := one_le_bigQ h
  exact ⟨fun z => ⟨(edgeRule_spec hQ s z).1, (edgeRule_spec hQ s z).2.1,
      (edgeRule_spec hQ s z).2.2.1, (edgeRule_spec hQ s z).2.2.2.1⟩,
    fun z => (edgeRule_spec hQ s z).2.2.2.2.1, fun z => (edgeRule_spec hQ s z).2.2.2.2.2⟩

end MinCostFlowRandomizedNearLinear
