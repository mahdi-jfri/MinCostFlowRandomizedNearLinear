module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9.Pair

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Lemma 4.9** (Fixed optimal pair). The minimizer `y` exists and is unique, there are prices
`P` that form an optimal pair with it, and every optimal pair has `0 ≤ y_e ≤ N` and
`0 ≤ g_e ≤ N^9`. -/
theorem lemma_4_9 [Nonempty V] (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) :
    (∃! y, J.IsSplitSolution y ∧ ∀ x, J.IsSplitSolution x → J.quadraticCost y ≤ J.quadraticCost x) ∧
    (∃ y P, J.IsOptimalPair y P) ∧
    ∀ y P, J.IsOptimalPair y P → ∀ e, (0 ≤ y e ∧ y e ≤ J.bigN) ∧
      (0 ≤ J.slack y P e ∧ J.slack y P e ≤ (J.bigN : ℝ) ^ 9) := by
  obtain ⟨y, hy, hmin⟩ := Lemma4_9.exists_minimizer hJ
  refine ⟨⟨y, ⟨hy, hmin⟩, fun x hx => Lemma4_9.minimizer_unique hx.1 hy hx.2 hmin⟩,
    ⟨y, Lemma4_9.exists_optimalPair hy hmin⟩, fun y P h e => ?_⟩
  exact ⟨⟨h.solution.2 e, Lemma4_9.le_bigN_of_isSplitSolution hJ h.solution e⟩,
    h.slack_nonneg e, Lemma4_9.slack_le hJ h e⟩

end MinCostFlowRandomizedNearLinear
