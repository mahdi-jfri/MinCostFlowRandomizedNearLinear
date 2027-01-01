module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_5
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_8
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sizes of the numbers of a split instance (proofs of Lemmas 4.9 and 4.12)
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_9

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (J : FlowInstance V E)

theorem le_bigN : 2 ^ 128 * (2 + Fintype.card V + J.numArcs + J.augmented.maxCapacity +
    J.augmented.maxCost + J.augmented.maxInflow) ≤ J.bigN :=
  Nat.le_pow_clog (by norm_num) _

theorem two_pow_le_bigN : (2 : ℝ) ^ 128 ≤ J.bigN := by
  have h := le_bigN J
  have h2 : 2 ^ 128 ≤ J.bigN := by omega
  exact_mod_cast h2

/-- `4 k ≤ N`. -/
theorem four_mul_numArcs_le : 4 * (J.numArcs : ℝ) ≤ J.bigN := by
  have h := le_bigN J
  have h2 : 4 * J.numArcs ≤ J.bigN := by omega
  exact_mod_cast h2

/-- `D ≤ N`. -/
theorem bigD_le_bigN : (J.bigD : ℝ) ≤ J.bigN := by
  have h := le_bigN J
  have h2 : J.bigD ≤ J.bigN := by
    unfold FlowInstance.bigD
    omega
  exact_mod_cast h2

theorem capacity_le_bigN (i : J.groups ⊕ V × Bool) : (J.augmented.capacity i : ℝ) ≤ J.bigN := by
  have h := le_bigN J
  have h1 : J.augmented.capacity i ≤ J.augmented.maxCapacity :=
    Finset.le_sup (f := J.augmented.capacity) (Finset.mem_univ i)
  have h2 : J.augmented.capacity i ≤ J.bigN := by omega
  exact_mod_cast h2

theorem abs_cost_le_bigN (i : J.groups ⊕ V × Bool) : |(J.augmented.cost i : ℝ)| ≤ J.bigN := by
  have h := le_bigN J
  have h1 : (J.augmented.cost i).natAbs ≤ J.augmented.maxCost :=
    Finset.le_sup (f := fun i => (J.augmented.cost i).natAbs) (Finset.mem_univ i)
  have h2 : (J.augmented.cost i).natAbs ≤ J.bigN := by omega
  have h3 : |J.augmented.cost i| ≤ (J.bigN : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  exact_mod_cast h3

/-- `|η_e| ≤ N^6`. -/
theorem abs_offset_le (e : SplitEdge J) : |J.offset e| ≤ (J.bigN : ℝ) ^ 6 := by
  unfold FlowInstance.offset
  split_ifs
  · rw [abs_mul, abs_of_nonneg (by positivity), pow_succ _ 5]
    exact mul_le_mul_of_nonneg_left (abs_cost_le_bigN J e.1) (by positivity)
  · rw [abs_zero]
    positivity

/-- The split instance has `2 k` edges. -/
theorem card_splitEdge : (Fintype.card (SplitEdge J) : ℝ) = 2 * J.numArcs := by
  have h : Fintype.card (SplitEdge J) = 2 * J.numArcs := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_coe,
      FlowInstance.numArcs]
    ring
  exact_mod_cast h

variable {J}

/-- Every entry of `y⁰` is at least `1 / 2`. -/
theorem half_le_midpoint (hJ : ∑ v, J.inflow v = 0) (e : SplitEdge J) : 1 / 2 ≤ J.midpoint e := by
  have h : (1 : ℝ) ≤ J.augmented.capacity e.1 := by exact_mod_cast (lemma_4_5 J hJ).1 e.1
  unfold FlowInstance.midpoint
  linarith

/-- The midpoint `y⁰` is a nonnegative solution. -/
theorem isSplitSolution_midpoint : J.IsSplitSolution J.midpoint :=
  ⟨rfl, fun e => by unfold FlowInstance.midpoint; positivity⟩

/-- Every entry of a nonnegative solution is at most `N`. -/
theorem le_bigN_of_isSplitSolution (hJ : ∑ v, J.inflow v = 0) {x : SplitEdge J → ℝ}
    (hx : J.IsSplitSolution x) (e : SplitEdge J) : x e ≤ J.bigN := by
  obtain ⟨f, hf, h⟩ := (lemma_4_8 J hJ x).1 hx
  have h1 := capacity_le_bigN J e.1
  have h2 := hf.nonneg e.1
  have h3 := hf.le_capacity e.1
  obtain ⟨i, b⟩ := e
  cases b
  · rw [(h i).2]
    linarith
  · rw [(h i).1]
    linarith

/-- `|y⁰_e - y_e| ≤ N` for every nonnegative solution `y`. -/
theorem abs_midpoint_sub_le (hJ : ∑ v, J.inflow v = 0) {y : SplitEdge J → ℝ}
    (hy : J.IsSplitSolution y) (e : SplitEdge J) : |J.midpoint e - y e| ≤ J.bigN := by
  have h1 := le_bigN_of_isSplitSolution hJ hy e
  have h2 := le_bigN_of_isSplitSolution hJ isSplitSolution_midpoint e
  have h3 : 0 ≤ y e := hy.2 e
  have h4 : 0 ≤ J.midpoint e := isSplitSolution_midpoint.2 e
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

variable (J) in
/-- `(B_sᵀ P)_e = P_v - P_p` for an edge `e = p v`. -/
theorem transpose_mulVec_apply (P : SplitVertex J → ℝ) (e : SplitEdge J) :
    (J.splitIncidenceᵀ *ᵥ P) e = P (J.splitGraph.tgt e) - P (J.splitGraph.src e) := by
  simp [mulVec, dotProduct, FlowInstance.splitIncidence, incidence, sub_mul,
    Finset.sum_sub_distrib]

/-- Since `B_s (y⁰ - y) = 0`, the vector `y⁰ - y` is orthogonal to `B_sᵀ P`. -/
theorem midpoint_sub_dotProduct {y : SplitEdge J → ℝ} (hy : J.IsSplitSolution y)
    (P : SplitVertex J → ℝ) : (J.midpoint - y) ⬝ᵥ (J.splitIncidenceᵀ *ᵥ P) = 0 := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, mulVec_sub,
    isSplitSolution_midpoint.1, hy.1, sub_self, dotProduct_zero]

/-- If `|a_e| ≤ N` and `|b_e| ≤ 2 M` for all edges, then `aᵀ b ≤ 2k · N · 2M ≤ N² M`. -/
theorem dotProduct_le {a b : SplitEdge J → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ e, |a e| ≤ J.bigN) (hb : ∀ e, |b e| ≤ 2 * M) : a ⬝ᵥ b ≤ (J.bigN : ℝ) ^ 2 * M := by
  have h0 : (0 : ℝ) ≤ J.bigN := Nat.cast_nonneg _
  calc a ⬝ᵥ b ≤ ∑ _e : SplitEdge J, (J.bigN : ℝ) * (2 * M) := by
        refine Finset.sum_le_sum fun e _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (ha e) (hb e) (abs_nonneg _) h0
    _ = 4 * J.numArcs * (J.bigN * M) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_splitEdge]
        ring
    _ ≤ J.bigN * (J.bigN * M) :=
        mul_le_mul_of_nonneg_right (four_mul_numArcs_le J) (by positivity)
    _ = (J.bigN : ℝ) ^ 2 * M := by ring

/-- One entry of `x ≥ 0` is at most twice the product `(y⁰)ᵀ x`, since `y⁰_e ≥ 1 / 2`. -/
theorem le_two_mul_midpoint_dotProduct (hJ : ∑ v, J.inflow v = 0) {x : SplitEdge J → ℝ}
    (hx : ∀ e, 0 ≤ x e) (e : SplitEdge J) : x e ≤ 2 * (J.midpoint ⬝ᵥ x) := by
  have h1 : J.midpoint e * x e ≤ J.midpoint ⬝ᵥ x :=
    Finset.single_le_sum (f := fun e => J.midpoint e * x e)
      (fun e _ => mul_nonneg (isSplitSolution_midpoint.2 e) (hx e)) (Finset.mem_univ e)
  have h2 := mul_le_mul_of_nonneg_right (half_le_midpoint hJ e) (hx e)
  linarith

end MinCostFlowRandomizedNearLinear.Lemma4_9
