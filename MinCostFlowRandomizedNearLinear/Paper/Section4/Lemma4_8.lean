module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_5

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma4_8

/-- Both edges of an arc `i` leave `p_i`, so the net inflow at `p_i` is `-(x_{i,+} + x_{i,-})`. -/
theorem split_private (J : FlowInstance V E) (x : SplitEdge J → ℝ) (i : J.groups ⊕ V × Bool) :
    (J.splitIncidence *ᵥ x) (.inr i) = -(x (i, true) + x (i, false)) := by
  rw [FlowInstance.splitIncidence, Lemma4_3.netInflow_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · simp [FlowInstance.splitGraph]
  · intro j _ hj
    simp [FlowInstance.splitGraph, hj.symm]
  · simp

/-- The net inflow at a vertex `v` of the augmented graph is the sum of `x_{i,+}` over the arcs with
head `v` plus the sum of `x_{i,-}` over the arcs with tail `v`. -/
theorem split_old (J : FlowInstance V E) (x : SplitEdge J → ℝ) (v : Option V) :
    (J.splitIncidence *ᵥ x) (.inl v) =
      ∑ i, ((if v = J.augmented.graph.tgt i then 1 else 0) * x (i, true) +
        (if v = J.augmented.graph.src i then 1 else 0) * x (i, false)) := by
  rw [FlowInstance.splitIncidence, Lemma4_3.netInflow_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [FlowInstance.splitGraph]

/-- For `x_{i,+} = f_i` and `x_{i,-} = u_i - f_i`, the net inflow at `v` is `(B f)_v` plus the total
capacity of the arcs with tail `v`. -/
theorem split_old_of_flow (J : FlowInstance V E) (x : SplitEdge J → ℝ)
    (f : J.groups ⊕ V × Bool → ℝ)
    (hx : ∀ i, x (i, true) = f i ∧ x (i, false) = J.augmented.capacity i - f i) (v : Option V) :
    (J.splitIncidence *ᵥ x) (.inl v) = (incidence J.augmented.graph *ᵥ f) v +
      ∑ i, (if v = J.augmented.graph.src i then 1 else 0) * (J.augmented.capacity i : ℝ) := by
  rw [split_old, Lemma4_3.netInflow_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hx i).1, (hx i).2]
  ring

/-- `d_v` is `b_v` plus the total capacity of the arcs with tail `v`, because the formula above holds
for `y⁰` with `f = u / 2`, and `B u / 2 = b` by Lemma 4.5. -/
theorem splitInflow_old (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) (v : Option V) :
    J.splitInflow (.inl v) = J.augmented.inflow v +
      ∑ i, (if v = J.augmented.graph.src i then 1 else 0) * (J.augmented.capacity i : ℝ) := by
  rw [FlowInstance.splitInflow,
    split_old_of_flow J J.midpoint (fun i => (J.augmented.capacity i : ℝ) / 2), (lemma_4_5 J hJ).2.2]
  intro i
  refine ⟨rfl, ?_⟩
  simp only [FlowInstance.midpoint]
  ring

/-- `d` at the private vertex `p_i` is `-u_i`. -/
theorem splitInflow_private (J : FlowInstance V E) (i : J.groups ⊕ V × Bool) :
    J.splitInflow (.inr i) = -(J.augmented.capacity i : ℝ) := by
  rw [FlowInstance.splitInflow, split_private]
  simp only [FlowInstance.midpoint]
  ring

end Lemma4_8

/-- **Lemma 4.8.** The nonnegative solutions `x` of `B_s x = d` are exactly the vectors with
`x_{i,+} = f_i` and `x_{i,-} = u_i - f_i`, for a feasible flow `f` of the augmented instance. -/
theorem lemma_4_8 (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) (x : SplitEdge J → ℝ) :
    J.IsSplitSolution x ↔ ∃ f, J.augmented.IsFeasible f ∧
      ∀ i, x (i, true) = f i ∧ x (i, false) = J.augmented.capacity i - f i := by
  constructor
  · rintro ⟨hB, hx⟩
    have hsum : ∀ i, x (i, false) = J.augmented.capacity i - x (i, true) := by
      intro i
      have h := congrFun hB (.inr i)
      rw [Lemma4_8.split_private, Lemma4_8.splitInflow_private] at h
      linarith
    refine ⟨fun i => x (i, true), ⟨?_, fun i => hx (i, true), fun i => ?_⟩,
      fun i => ⟨rfl, hsum i⟩⟩
    · funext v
      have h := congrFun hB (.inl v)
      rw [Lemma4_8.split_old_of_flow J x _ (fun i => ⟨rfl, hsum i⟩),
        Lemma4_8.splitInflow_old J hJ] at h
      exact add_right_cancel h
    · have h0 : 0 ≤ x (i, false) := hx (i, false)
      rw [hsum i] at h0
      linarith
  · rintro ⟨f, hf, hx⟩
    refine ⟨?_, ?_⟩
    · funext v
      rcases v with v | i
      · rw [Lemma4_8.split_old_of_flow J x f hx, Lemma4_8.splitInflow_old J hJ, hf.netInflow]
      · rw [Lemma4_8.split_private, Lemma4_8.splitInflow_private, (hx i).1, (hx i).2]
        ring
    · rintro ⟨i, s⟩
      cases s
      · rw [(hx i).2]
        exact sub_nonneg.mpr (hf.le_capacity i)
      · rw [(hx i).1]
        exact hf.nonneg i

end MinCostFlowRandomizedNearLinear
