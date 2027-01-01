module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9.Bounds
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9.Walks
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Matrix

/-!
# The minimizer, its prices and the bound on `g` (proof of Lemma 4.9)
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma4_9

variable {J : FlowInstance V E}

/-- The objective as a sum over the edges. -/
theorem quadraticCost_eq_sum (x : SplitEdge J → ℝ) :
    J.quadraticCost x = ∑ e, (J.offset e * x e + x e * x e / 2) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  rfl

/-- The minimizer exists: the feasible set is compact by Lemma 4.8 and contains `y⁰`, and the
objective is continuous. -/
theorem exists_minimizer (hJ : ∑ v, J.inflow v = 0) :
    ∃ y, J.IsSplitSolution y ∧ ∀ x, J.IsSplitSolution x → J.quadraticCost y ≤ J.quadraticCost x := by
  have hclosed : IsClosed {x | J.IsSplitSolution x} :=
    (isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_const).inter
      (isClosed_le continuous_const continuous_id)
  have hcompact : IsCompact {x | J.IsSplitSolution x} :=
    (isCompact_Icc (a := (0 : SplitEdge J → ℝ)) (b := fun _ => (J.bigN : ℝ))).of_isClosed_subset
      hclosed fun x hx => ⟨hx.2, le_bigN_of_isSplitSolution hJ hx⟩
  have hcont : Continuous J.quadraticCost := by
    rw [funext (quadraticCost_eq_sum (J := J))]
    fun_prop
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn ⟨_, isSplitSolution_midpoint⟩ hcont.continuousOn
  exact ⟨y, hy, fun x hx => hmin hx⟩

/-- The minimizer is unique, since the objective is strictly convex: at the middle of `x` and `y` it
is less than the mean of its values by `‖x - y‖₂² / 8`. -/
theorem minimizer_unique {x y : SplitEdge J → ℝ} (hx : J.IsSplitSolution x)
    (hy : J.IsSplitSolution y)
    (hx' : ∀ z, J.IsSplitSolution z → J.quadraticCost x ≤ J.quadraticCost z)
    (hy' : ∀ z, J.IsSplitSolution z → J.quadraticCost y ≤ J.quadraticCost z) : x = y := by
  have hz : J.IsSplitSolution ((1 / 2 : ℝ) • (x + y)) := by
    refine ⟨?_, fun e => ?_⟩
    · rw [mulVec_smul, mulVec_add, hx.1, hy.1, ← two_smul ℝ, smul_smul]
      norm_num
    · have h1 : 0 ≤ x e := hx.2 e
      have h2 : 0 ≤ y e := hy.2 e
      simp only [Pi.zero_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      positivity
  have h1 := hx' _ hz
  have h2 := hy' _ hz
  have h3 : J.quadraticCost ((1 / 2 : ℝ) • (x + y)) =
      J.quadraticCost x / 2 + J.quadraticCost y / 2 - (∑ e, (x e - y e) ^ 2) / 8 := by
    simp only [quadraticCost_eq_sum, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have h4 : ∑ e, (x e - y e) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun e _ => sq_nonneg _)
  funext e
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sq_nonneg (x e - y e)).1 h4 e
    (Finset.mem_univ e)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)

/-- The objective along the line `y + t ξ`. Its derivative at `t = 0` is `ξᵀ (η + y)`. -/
theorem quadraticCost_add_smul (y ξ : SplitEdge J → ℝ) (t : ℝ) :
    J.quadraticCost (y + t • ξ) =
      J.quadraticCost y + t * (∑ e, ξ e * (J.offset + y) e + t * ((∑ e, ξ e ^ 2) / 2)) := by
  simp only [quadraticCost_eq_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- If `B_s ξ = 0`, and `y_e > 0` wherever `ξ_e < 0`, then `y + t ξ` is feasible for all small
`t > 0`. So the derivative of the objective along `ξ` is nonnegative at the minimizer `y`. -/
theorem derivative_nonneg {y ξ : SplitEdge J → ℝ} (hy : J.IsSplitSolution y)
    (hmin : ∀ x, J.IsSplitSolution x → J.quadraticCost y ≤ J.quadraticCost x)
    (hB : J.splitIncidence *ᵥ ξ = 0) (hξ : ∀ e, ξ e < 0 → 0 < y e) :
    0 ≤ ∑ e, ξ e * (J.offset + y) e := by
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have hfeas : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ e, 0 ≤ y e + t * ξ e := by
    refine Filter.eventually_all.2 fun e => ?_
    rcases lt_or_ge (ξ e) 0 with h | h
    · have hc : Continuous fun t : ℝ => y e + t * ξ e := by fun_prop
      have h0 : 0 < y e + 0 * ξ e := by simpa using hξ e h
      exact ((hc.tendsto 0).eventually_const_lt h0).filter_mono nhdsWithin_le_nhds |>.mono
        fun t ht => ht.le
    · filter_upwards [hpos] with t ht
      have h0 : 0 ≤ y e := hy.2 e
      positivity
  have hc : Continuous fun t : ℝ =>
      ∑ e, ξ e * (J.offset + y) e + t * ((∑ e, ξ e ^ 2) / 2) := by fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [zero_mul, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [hpos, hfeas] with t ht hf
  have h1 := hmin (y + t • ξ) ⟨by rw [mulVec_add, mulVec_smul, hB, smul_zero, add_zero, hy.1], hf⟩
  rw [quadraticCost_add_smul] at h1
  exact nonneg_of_mul_nonneg_right (by linarith) ht

/-- No simple cycle of the auxiliary graph has negative length. -/
theorem simple_cycle_nonneg {y : SplitEdge J → ℝ} (hy : J.IsSplitSolution y)
    (hmin : ∀ x, J.IsSplitSolution x → J.quadraticCost y ≤ J.quadraticCost x)
    (u : SplitVertex J) (l : List (SplitEdge J × Bool))
    (hl : IsWalk J.splitGraph (fun e => 0 < y e) u l u)
    (hd : (l.map (tail J.splitGraph)).Nodup) : 0 ≤ (l.map (len (J.offset + y))).sum := by
  by_cases hb : ∃ e, (e, true) ∈ l ∧ (e, false) ∈ l
  · obtain ⟨e, h1, h2⟩ := hb
    exact (length_eq_zero_of_both hl hd h1 h2).ge
  · have hb' := not_exists.1 hb
    have hd' := List.Nodup.of_map _ hd
    rw [← sum_usage hd' hb']
    exact derivative_nonneg hy hmin (incidence_mulVec_usage hl hd' hb') fun e he =>
      hl.of_mem_false (mem_of_usage_neg he)

/-- Prices for the minimizer `y`. -/
theorem exists_optimalPair {y : SplitEdge J → ℝ} (hy : J.IsSplitSolution y)
    (hmin : ∀ x, J.IsSplitSolution x → J.quadraticCost y ≤ J.quadraticCost x) :
    ∃ P, J.IsOptimalPair y P := by
  obtain ⟨P, h1, h2⟩ := exists_prices (simple_cycle_nonneg hy hmin)
  have hs : ∀ e, J.slack y P e =
      (J.offset + y) e - (P (J.splitGraph.tgt e) - P (J.splitGraph.src e)) := fun e => by
    rw [← transpose_mulVec_apply]
    rfl
  have hg : ∀ e, 0 ≤ J.slack y P e := fun e => by
    have := h1 e
    rw [hs]
    linarith
  refine ⟨P, hy, hmin, hg, fun e => ?_⟩
  rcases (hy.2 e : 0 ≤ y e).eq_or_lt with h | h
  · rw [← h, Pi.zero_apply, zero_mul]
  · have h3 := h2 e h
    have h4 : J.slack y P e = 0 := le_antisymm (by rw [hs]; linarith) (hg e)
    rw [h4, mul_zero]

/-- The bound on `g`: we have `(y⁰)ᵀ g = (y⁰ - y)ᵀ (η + y) ≤ N^8`, and `y⁰_e ≥ 1 / 2`. -/
theorem slack_le (hJ : ∑ v, J.inflow v = 0) {y : SplitEdge J → ℝ} {P : SplitVertex J → ℝ}
    (hy : J.IsOptimalPair y P) (e : SplitEdge J) : J.slack y P e ≤ (J.bigN : ℝ) ^ 9 := by
  have hN : (2 : ℝ) ≤ J.bigN := le_trans (by norm_num) (two_pow_le_bigN J)
  have h1 : y ⬝ᵥ J.slack y P = 0 := Finset.sum_eq_zero fun e _ => hy.complementary e
  have h2 : J.midpoint ⬝ᵥ J.slack y P = (J.midpoint - y) ⬝ᵥ (J.offset + y) := by
    calc J.midpoint ⬝ᵥ J.slack y P = (J.midpoint - y) ⬝ᵥ J.slack y P := by
          rw [sub_dotProduct, h1, sub_zero]
      _ = (J.midpoint - y) ⬝ᵥ (J.offset + y) := by
          rw [FlowInstance.slack, dotProduct_sub, midpoint_sub_dotProduct hy.solution, sub_zero]
  have h3 : ∀ e, |(J.offset + y) e| ≤ 2 * (J.bigN : ℝ) ^ 6 := fun e => by
    have h4 := abs_offset_le J e
    have h5 := le_bigN_of_isSplitSolution hJ hy.solution e
    have h6 : 0 ≤ y e := hy.solution.2 e
    have h7 : (J.bigN : ℝ) ≤ (J.bigN : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    calc |(J.offset + y) e| ≤ |J.offset e| + |y e| := abs_add_le _ _
      _ ≤ 2 * (J.bigN : ℝ) ^ 6 := by
          rw [abs_of_nonneg h6]
          linarith
  have h4 := dotProduct_le (a := J.midpoint - y) (by positivity)
    (abs_midpoint_sub_le hJ hy.solution) h3
  calc J.slack y P e ≤ 2 * (J.midpoint ⬝ᵥ J.slack y P) :=
        le_two_mul_midpoint_dotProduct hJ hy.slack_nonneg e
    _ ≤ 2 * ((J.bigN : ℝ) ^ 2 * (J.bigN : ℝ) ^ 6) := by
        rw [h2]
        linarith
    _ ≤ J.bigN * ((J.bigN : ℝ) ^ 2 * (J.bigN : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ = (J.bigN : ℝ) ^ 9 := by ring

end Lemma4_9

end MinCostFlowRandomizedNearLinear
