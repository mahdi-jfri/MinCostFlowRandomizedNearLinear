module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_8
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_11
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Bounds for the trial amounts (Lemma 4.16)

The sizes of the parameters, the consequences of a small error, and nearest multiples.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma4_16

/-! ### The parameters -/

/-- The augmented instance has `k` arcs. -/
theorem card_arcs (J : FlowInstance V E) :
    Fintype.card (J.groups ⊕ V × Bool) = J.numArcs := by
  simp [FlowInstance.numArcs, Fintype.card_sum, Fintype.card_prod, mul_comm]

/-- `N ≥ 2^128 (2 + n + k)`. -/
theorem le_bigN (J : FlowInstance V E) :
    (2 : ℝ) ^ 128 * (2 + Fintype.card V + J.numArcs) ≤ J.bigN := by
  have h : 2 ^ 128 * (2 + Fintype.card V + J.numArcs) ≤ J.bigN := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_pow_clog one_lt_two _)
    omega
  exact_mod_cast h

/-- `N` is at least `2^128`. -/
theorem two_pow_le_bigN (J : FlowInstance V E) : (2 : ℝ) ^ 128 ≤ J.bigN := by
  have h := le_bigN J
  have h1 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ J.numArcs := Nat.cast_nonneg _
  linarith

/-- `D ≤ N`. -/
theorem bigD_le_bigN (J : FlowInstance V E) : (J.bigD : ℝ) ≤ J.bigN := by
  have h := le_bigN J
  have h1 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ J.numArcs := Nat.cast_nonneg _
  have h3 : (J.bigD : ℝ) = 2 ^ 18 * J.numArcs := by
    unfold FlowInstance.bigD
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h3]
  linarith

/-! ### Consequences of a small error -/

section Error

variable (J : FlowInstance V E) {y : SplitEdge J → ℝ}
  {Pstar : SplitVertex J → ℝ} (hy : J.IsOptimalPair y Pstar) {P : SplitVertex J → ℝ}
  (hE : J.error y Pstar ((J.bigN : ℝ) ^ 8) (J.scaledCost ((J.bigN : ℝ) ^ 8) P) ≤ J.bigD / 32)

include hy hE

/-- The error of one edge is at most `D`. -/
theorem edgeError_le (e : SplitEdge J) :
    edgeError ((J.bigN : ℝ) ^ 8 * y e) ((J.bigN : ℝ) ^ 8 * J.slack y Pstar e)
      (J.scaledCost ((J.bigN : ℝ) ^ 8) P e) ≤ J.bigD := by
  have hN := two_pow_le_bigN J
  have hγ : (0 : ℝ) < (J.bigN : ℝ) ^ 8 := by positivity
  have hnn : ∀ e, 0 ≤ edgeError ((J.bigN : ℝ) ^ 8 * y e) ((J.bigN : ℝ) ^ 8 * J.slack y Pstar e)
      (J.scaledCost ((J.bigN : ℝ) ^ 8) P e) := fun e => by
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (lemma_4_11 J hy e hγ).1 (J.scaledCost ((J.bigN : ℝ) ^ 8) P e)
    exact add_nonneg (add_nonneg h1 h2) h3
  have h := Finset.single_le_sum (fun e _ => hnn e) (Finset.mem_univ e)
  have hD : (0 : ℝ) ≤ J.bigD := Nat.cast_nonneg _
  refine h.trans (le_trans hE ?_)
  linarith

/-- `[-s_e]₊` differs from `γ y_e` by at most `√D ≤ N`. -/
theorem abs_negPart_sub_le (e : SplitEdge J) :
    |(J.scaledCost ((J.bigN : ℝ) ^ 8) P e)⁻ - (J.bigN : ℝ) ^ 8 * y e| ≤ J.bigN := by
  have hN := two_pow_le_bigN J
  have hγ : (0 : ℝ) < (J.bigN : ℝ) ^ 8 := by positivity
  have h := ((lemma_4_11 J hy e hγ).1 (J.scaledCost ((J.bigN : ℝ) ^ 8) P e)).2.1
  refine h.trans (Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩)
  have h1 : (1 : ℝ) ≤ J.bigN := le_trans (by norm_num) hN
  calc _ ≤ (J.bigD : ℝ) := edgeError_le J hy hE e
    _ ≤ J.bigN := bigD_le_bigN J
    _ ≤ (J.bigN : ℝ) ^ 2 := le_self_pow₀ h1 two_ne_zero

/-- `2 γ y_e [s_e]₊ ≤ D`. -/
theorem mul_posPart_le (e : SplitEdge J) :
    2 * ((J.bigN : ℝ) ^ 8 * y e) * (J.scaledCost ((J.bigN : ℝ) ^ 8) P e)⁺ ≤ J.bigD := by
  have hN := two_pow_le_bigN J
  have hγ : (0 : ℝ) < (J.bigN : ℝ) ^ 8 := by positivity
  exact ((lemma_4_11 J hy e hγ).1 (J.scaledCost ((J.bigN : ℝ) ^ 8) P e)).2.2.trans
    (edgeError_le J hy hE e)

end Error

/-! ### Nearest multiples -/

/-- A nearest multiple of `Δ` is at distance at most `Δ / 2`. -/
theorem abs_sub_le_of_isNearestMultiple {Δ x f : ℝ} (hΔ : 0 < Δ) (h : IsNearestMultiple Δ x f) :
    |f - x| ≤ Δ / 2 := by
  refine (h.2 (round (x / Δ) * Δ) ⟨_, rfl⟩).trans ?_
  have h1 : (round (x / Δ) : ℝ) * Δ - x = -(x / Δ - round (x / Δ)) * Δ := by
    field_simp
    ring
  rw [h1, abs_mul, abs_neg, abs_of_pos hΔ]
  have := mul_le_mul_of_nonneg_right (abs_sub_round (x / Δ)) hΔ.le
  linarith

/-- A nearest multiple is at least every multiple below the number. -/
theorem le_of_isNearestMultiple {Δ x f g : ℝ} (h : IsNearestMultiple Δ x f) (hg : OnGrid Δ g)
    (hx : g ≤ x) : g ≤ f := by
  by_contra hlt
  have h1 := h.2 g hg
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h1
  linarith

/-- A nearest multiple is at most every multiple above the number. -/
theorem ge_of_isNearestMultiple {Δ x f g : ℝ} (h : IsNearestMultiple Δ x f) (hg : OnGrid Δ g)
    (hx : x ≤ g) : f ≤ g := by
  by_contra hlt
  have h1 := h.2 g hg
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
  linarith

/-- Two different multiples of `Δ` differ by at least `Δ`. -/
theorem add_le_of_onGrid {Δ x y : ℝ} (hΔ : 0 < Δ) (hx : OnGrid Δ x) (hy : OnGrid Δ y)
    (h : x < y) : x + Δ ≤ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have h1 : a < b := by exact_mod_cast lt_of_mul_lt_mul_right h hΔ.le
  have h2 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h1
  calc (a : ℝ) * Δ + Δ = (a + 1) * Δ := by ring
    _ ≤ b * Δ := mul_le_mul_of_nonneg_right h2 hΔ.le

/-! ### Net inflows -/

/-- Every column of `B` has absolute sum at most two. So `‖B z‖₁ ≤ 2 ‖z‖₁`. -/
theorem sum_abs_incidence_le {W A : Type*} [Fintype W] [DecidableEq W] [Fintype A]
    (G : DirectedMultigraph W A) (z : A → ℝ) :
    ∑ v, |(incidence G *ᵥ z) v| ≤ 2 * ∑ i, |z i| := by
  have hcol : ∀ i, ∑ v, |incidence G v i| ≤ 2 := fun i => by
    calc ∑ v, |incidence G v i|
        ≤ ∑ v, ((if v = G.tgt i then (1 : ℝ) else 0) + if v = G.src i then 1 else 0) := by
          refine Finset.sum_le_sum fun v _ => ?_
          unfold incidence
          split_ifs <;> norm_num
      _ = 2 := by rw [Finset.sum_add_distrib]; simp; norm_num
  calc ∑ v, |(incidence G *ᵥ z) v|
      ≤ ∑ v, ∑ i, |incidence G v i| * |z i| := by
        refine Finset.sum_le_sum fun v _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp only [abs_mul]
    _ = ∑ i, (∑ v, |incidence G v i|) * |z i| := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ ∑ i, 2 * |z i| :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcol i) (abs_nonneg _)
    _ = 2 * ∑ i, |z i| := by rw [Finset.mul_sum]

end Lemma4_16

section Trial

variable (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) {y : SplitEdge J → ℝ}
  {Pstar : SplitVertex J → ℝ} (hy : J.IsOptimalPair y Pstar) {P : SplitVertex J → ℝ}
  (hE : J.error y Pstar ((J.bigN : ℝ) ^ 8) (J.scaledCost ((J.bigN : ℝ) ^ 8) P) ≤ J.bigD / 32)
  {f : J.groups ⊕ V × Bool → ℝ} (hf : J.IsTrialAmount P f)

include hJ hy hE hf

/-- The trial amounts differ from `y_{i,+}` by at most `N^-3 / 2 + N^-7`. -/
theorem Lemma4_16.abs_trial_sub_le (i : J.groups ⊕ V × Bool) :
    |f i - y (i, true)| ≤ ((J.bigN : ℝ) ^ 3)⁻¹ / 2 + ((J.bigN : ℝ) ^ 7)⁻¹ := by
  have hN := Lemma4_16.two_pow_le_bigN J
  have hN0 : (0 : ℝ) < J.bigN := lt_of_lt_of_le (by norm_num) hN
  obtain ⟨g, hg, hgy⟩ := (lemma_4_8 J hJ y).1 hy.solution
  have hyu : y (i, true) ≤ J.augmented.capacity i := (hgy i).1 ▸ hg.le_capacity i
  have h1 := Lemma4_16.abs_sub_le_of_isNearestMultiple (by positivity) (hf i)
  set a := (J.scaledCost ((J.bigN : ℝ) ^ 8) P (i, true))⁻ / (J.bigN : ℝ) ^ 8 with ha
  have h2 : |a - y (i, true)| ≤ ((J.bigN : ℝ) ^ 7)⁻¹ := by
    have h := Lemma4_16.abs_negPart_sub_le J hy hE (i, true)
    have h3 : a - y (i, true) = ((J.scaledCost ((J.bigN : ℝ) ^ 8) P (i, true))⁻ -
        (J.bigN : ℝ) ^ 8 * y (i, true)) / (J.bigN : ℝ) ^ 8 := by
      rw [ha]; field_simp
    rw [h3, abs_div, abs_of_pos (pow_pos hN0 8), div_le_iff₀ (pow_pos hN0 8)]
    refine h.trans_eq ?_
    field_simp
  -- Taking the minimum with `u_i` does not increase the difference, since `y_{i,+} ≤ u_i`.
  have h3 : |min (J.augmented.capacity i : ℝ) a - y (i, true)| ≤ ((J.bigN : ℝ) ^ 7)⁻¹ := by
    rw [abs_le] at h2 ⊢
    have h0 : (0 : ℝ) < ((J.bigN : ℝ) ^ 7)⁻¹ := by positivity
    refine ⟨?_, ?_⟩
    · rcases min_choice (J.augmented.capacity i : ℝ) a with h | h <;> rw [h] <;> linarith
    · linarith [min_le_right (J.augmented.capacity i : ℝ) a]
  calc |f i - y (i, true)| ≤ _ := abs_sub_le _ (min (J.augmented.capacity i : ℝ) a) _
    _ ≤ _ := add_le_add h1 h3

end Trial

end MinCostFlowRandomizedNearLinear
