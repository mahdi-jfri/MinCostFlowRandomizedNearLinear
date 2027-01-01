module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma4_18

/-- There are `n + 2` intervals and only `n + 1` fractional parts, so one interval contains none. -/
theorem exists_good {W : Type*} [Fintype W] (n : ℕ) (hW : Fintype.card W = n + 1) (q : W → ℝ) :
    ∃ j : ℕ, j ≤ n + 1 ∧
      ∀ v, Int.fract (q v) ∉ Set.Ico (j / (n + 2) : ℝ) (j / (n + 2) + 1 / (n + 2)) := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  -- The number of the interval that contains the fractional part of `q v`.
  let idx : W → ℕ := fun v => ⌊Int.fract (q v) * (n + 2)⌋₊
  have hcard : (Finset.univ.image idx).card < (Finset.range (n + 2)).card := by
    refine Finset.card_image_le.trans_lt ?_
    rw [Finset.card_univ, hW, Finset.card_range]
    omega
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨j, by have := Finset.mem_range.mp hj; omega, fun v hv => hj' ?_⟩
  refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
  have h1 : (j : ℝ) ≤ Int.fract (q v) * (n + 2) := (div_le_iff₀ hn).mp hv.1
  have h2 : Int.fract (q v) * (n + 2) < j + 1 := by
    have := hv.2
    rwa [← add_div, lt_div_iff₀ hn] at this
  exact (Nat.floor_eq_iff (h1.trans' (Nat.cast_nonneg j))).mpr ⟨h1, h2⟩

/-- If the fractional part of `q` is not in `[θ, θ + 1/(n+2))`, then the fractional part of `q - θ` is
at least `1/(n+2)`. -/
theorem fract_ge (n j : ℕ) (hj : j ≤ n + 1) (q : ℝ)
    (h : Int.fract q ∉ Set.Ico (j / (n + 2) : ℝ) (j / (n + 2) + 1 / (n + 2))) :
    1 / ((n : ℝ) + 2) ≤ Int.fract (q - j / (n + 2)) := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  by_contra hlt
  rw [not_le] at hlt
  have h0 := Int.fract_nonneg (q - (j / (n + 2) : ℝ))
  have hθ : (0 : ℝ) ≤ j / (n + 2) := by positivity
  have hle : (j / (n + 2) + 1 / (n + 2) : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hn]
    have : (j : ℝ) ≤ n + 1 := by exact_mod_cast hj
    linarith
  -- Then the fractional part of `q` is `θ` plus the fractional part of `q - θ`.
  have heq : Int.fract q = j / (n + 2) + Int.fract (q - j / (n + 2)) := by
    refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊q - (j / (n + 2) : ℝ)⌋, ?_⟩
    have := Int.floor_add_fract (q - (j / (n + 2) : ℝ))
    linarith
  exact h ⟨by linarith, by linarith⟩

end Lemma4_18

/-- **Lemma 4.18** (Common shift). Let `q` be `n + 1` real prices. Some `j` with `0 ≤ j ≤ n + 1` is
such that no fractional part of a price lies in `[θ, θ + 1/(n+2))`, for `θ = j/(n+2)`. For every such
`j`, the prices `⌊q_v - θ⌋` keep the sign of every reduced cost that is integral up to `1/(n+2)`. -/
theorem lemma_4_18 {W : Type*} [Fintype W] (n : ℕ) (hW : Fintype.card W = n + 1) (q : W → ℝ) :
    let good := fun j : ℕ => j ≤ n + 1 ∧
      ∀ v, Int.fract (q v) ∉ Set.Ico (j / (n + 2) : ℝ) (j / (n + 2) + 1 / (n + 2))
    (∃ j, good j) ∧ ∀ j, good j → ∀ (κ : ℤ) (v w : W),
      let q' := fun v => ⌊q v - (j / (n + 2) : ℝ)⌋
      (-(1 / ((n : ℝ) + 2)) < κ - q w + q v → 0 ≤ κ - q' w + q' v) ∧
      (κ - q w + q v < 1 / ((n : ℝ) + 2) → κ - q' w + q' v ≤ 0) := by
  intro good
  refine ⟨Lemma4_18.exists_good n hW q, fun j hj κ v w => ?_⟩
  intro q'
  have hv := Lemma4_18.fract_ge n j hj.1 (q v) (hj.2 v)
  have hw := Lemma4_18.fract_ge n j hj.1 (q w) (hj.2 w)
  have hv1 := Int.fract_lt_one (q v - (j / (n + 2) : ℝ))
  have hw1 := Int.fract_lt_one (q w - (j / (n + 2) : ℝ))
  have hv2 : (q' v : ℝ) + Int.fract (q v - (j / (n + 2) : ℝ)) = q v - j / (n + 2) :=
    Int.floor_add_fract _
  have hw2 : (q' w : ℝ) + Int.fract (q w - (j / (n + 2) : ℝ)) = q w - j / (n + 2) :=
    Int.floor_add_fract _
  constructor
  · intro h
    have h1 : ((-1 : ℤ) : ℝ) < ((κ - q' w + q' v : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2 := Int.cast_lt.mp h1
    omega
  · intro h
    have h1 : ((κ - q' w + q' v : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2 := Int.cast_lt.mp h1
    omega

end MinCostFlowRandomizedNearLinear
