module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

-- Some helper lemmas do not need every instance of the `variable` line.
set_option linter.unusedSectionVars false

namespace Lemma4_3

/-- The net inflow at `v`, as a sum over all arcs. -/
theorem netInflow_apply (G : DirectedMultigraph V E) (f : E → ℝ) (v : V) :
    (incidence G *ᵥ f) v =
      ∑ i, ((if v = G.tgt i then 1 else 0) - (if v = G.src i then 1 else 0)) * f i := rfl

/-- The net inflow of a vertex set is the flow that enters it minus the flow that leaves it. An arc
with both ends in the set counts in neither sum. -/
theorem netInflow_set (G : DirectedMultigraph V E) (f : E → ℝ) (A : Finset V) :
    ∑ v ∈ A, (incidence G *ᵥ f) v =
      ∑ i, ((if G.tgt i ∈ A then 1 else 0) - (if G.src i ∈ A then 1 else 0)) * f i := by
  simp_rw [netInflow_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- Each column of `B` sums to zero, so the net inflows sum to zero. -/
theorem netInflow_sum (G : DirectedMultigraph V E) (f : E → ℝ) :
    ∑ v, (incidence G *ᵥ f) v = 0 := by
  rw [netInflow_set]
  simp

/-- `qᵀ B f` is the sum of `(q_w - q_v) f_i` over the arcs `i = vw`. -/
theorem price_netInflow (G : DirectedMultigraph V E) (f : E → ℝ) (q : V → ℝ) :
    ∑ v, q v * (incidence G *ᵥ f) v = ∑ i, (q (G.tgt i) - q (G.src i)) * f i := by
  simp_rw [netInflow_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp [mul_sub, Finset.sum_sub_distrib]

/-- Part (a). Every term of `(c - Bᵀ q)ᵀ (f' - f)` is nonnegative. -/
theorem minCost_of_certifying (I : FlowInstance V E) (f : E → ℝ) (q : V → ℝ)
    (hf : I.IsFeasible f) (hq : I.IsCertifying f q) : I.IsMinCost f := by
  refine ⟨hf, fun f' hf' => ?_⟩
  have hB : ∑ i, (q (I.graph.tgt i) - q (I.graph.src i)) * f' i =
      ∑ i, (q (I.graph.tgt i) - q (I.graph.src i)) * f i := by
    rw [← price_netInflow, ← price_netInflow, hf.netInflow, hf'.netInflow]
  have hterm : ∀ i, 0 ≤ ((I.cost i : ℝ) - q (I.graph.tgt i) + q (I.graph.src i)) *
      (f' i - f i) := by
    intro i
    rcases lt_trichotomy (f' i) (f i) with h | h | h
    · have h1 := hq _ _ _ (.backward i ((hf'.nonneg i).trans_lt h))
      push_cast at h1
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp [h]
    · have h1 := hq _ _ _ (.forward i (h.trans_le (hf'.le_capacity i)))
      exact mul_nonneg h1 (by linarith)
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm i
  have heq : ∑ i, ((I.cost i : ℝ) - q (I.graph.tgt i) + q (I.graph.src i)) * (f' i - f i) =
      (∑ i, (I.cost i : ℝ) * f' i - ∑ i, (I.cost i : ℝ) * f i) -
      (∑ i, (q (I.graph.tgt i) - q (I.graph.src i)) * f' i -
        ∑ i, (q (I.graph.tgt i) - q (I.graph.src i)) * f i) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq, hB, sub_self, sub_zero] at hsum
  simpa [FlowInstance.flowCost, dotProduct] using hsum

/-- Part (b) for a vertex set: a feasible flow has `b(A) ≥ -u(∂⁺A)`. -/
theorem inflow_ge (I : FlowInstance V E) (f : E → ℝ) (hf : I.IsFeasible f) (A : Finset V) :
    -∑ i ∈ outBoundary I.graph A, (I.capacity i : ℤ) ≤ ∑ v ∈ A, I.inflow v := by
  have h : ∑ v ∈ A, (I.inflow v : ℝ) =
      ∑ i, ((if I.graph.tgt i ∈ A then 1 else 0) - (if I.graph.src i ∈ A then 1 else 0)) * f i := by
    rw [← netInflow_set, hf.netInflow]
  have h2 : -∑ i ∈ outBoundary I.graph A, (I.capacity i : ℝ) ≤ ∑ v ∈ A, (I.inflow v : ℝ) := by
    rw [h, outBoundary, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := hf.nonneg i
    have h1 := hf.le_capacity i
    by_cases hs : I.graph.src i ∈ A <;> by_cases ht : I.graph.tgt i ∈ A <;> simp [hs, ht, h0, h1]
  exact_mod_cast h2

end Lemma4_3

/-- **Lemma 4.3.** (a) A feasible flow with certifying prices has minimum cost. (b) If there is an
infeasibility certificate, then no feasible flow exists. -/
theorem lemma_4_3 (I : FlowInstance V E) :
    (∀ f q, I.IsFeasible f → I.IsCertifying f q → I.IsMinCost f) ∧
    ((I.IsUnbalanced ∨ ∃ A, I.IsBlockingSet A) → ∀ f, ¬ I.IsFeasible f) := by
  refine ⟨Lemma4_3.minCost_of_certifying I, ?_⟩
  rintro (h | ⟨A, hA⟩) f hf
  · apply h
    have h0 := Lemma4_3.netInflow_sum I.graph f
    rw [hf.netInflow] at h0
    beta_reduce at h0
    exact_mod_cast h0
  · exact absurd hA (not_lt.mpr (Lemma4_3.inflow_ge I f hf A))

end MinCostFlowRandomizedNearLinear
