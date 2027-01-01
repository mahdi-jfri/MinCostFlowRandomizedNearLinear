module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_3

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

-- Some helper lemmas do not need every instance of the `variable` line.
set_option linter.unusedSectionVars false

namespace Lemma4_5

/-- Arcs of capacity zero were removed, so every group has positive capacity. -/
theorem grouped_capacity_pos (J : FlowInstance V E) (g : J.groups) : 0 < J.grouped.capacity g := by
  obtain ⟨i, hi, hg⟩ := Finset.mem_image.mp g.2
  have hi' : 0 < J.capacity i := (Finset.mem_filter.mp hi).2
  exact hi'.trans_le (Finset.single_le_sum (f := J.capacity) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hg⟩))

/-- `capacityInflow` is the net inflow of the vector of capacities. -/
theorem capacityInflow_eq (I : FlowInstance V E) (v : V) :
    (I.capacityInflow v : ℝ) = (incidence I.graph *ᵥ fun i => (I.capacity i : ℝ)) v := by
  rw [Lemma4_3.netInflow_apply, FlowInstance.capacityInflow]
  push_cast
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_mul, ite_mul, one_mul, zero_mul, eq_comm]

/-- The two root arcs at `v` change the net inflow by `[δ_v]₊ - [-δ_v]₊ = δ_v`. -/
theorem root_arcs (J : FlowInstance V E) (v : V) :
    (J.augmented.capacity (.inr (v, true)) : ℝ) - J.augmented.capacity (.inr (v, false)) =
      J.rootExcess v := by
  have h : ((1 + (J.rootExcess v).toNat : ℕ) : ℤ) - ((1 + (-J.rootExcess v).toNat : ℕ) : ℤ) =
      J.rootExcess v := by omega
  exact_mod_cast h

/-- The net inflow of the capacities at a vertex `v ≠ r` is `(B' u')_v + δ_v`. -/
theorem capacity_some (J : FlowInstance V E) (v : V) :
    (incidence J.augmented.graph *ᵥ fun i => (J.augmented.capacity i : ℝ)) (some v) =
      J.grouped.capacityInflow v + J.rootExcess v := by
  rw [Lemma4_3.netInflow_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    capacityInflow_eq, Lemma4_3.netInflow_apply, ← root_arcs]
  congr 1
  · refine Finset.sum_congr rfl fun g _ => ?_
    simp only [FlowInstance.augmented, FlowInstance.grouped, Sum.elim_inl, Option.some.injEq]
    congr
  · rw [Finset.sum_eq_single v]
    · simp [FlowInstance.augmented, sub_eq_add_neg]
    · intro w _ hw
      simp [FlowInstance.augmented, hw.symm]
    · simp

/-- The net inflow of the capacities at the root is `-∑_v δ_v`. -/
theorem capacity_none (J : FlowInstance V E) :
    (incidence J.augmented.graph *ᵥ fun i => (J.augmented.capacity i : ℝ)) none =
      -∑ v, (J.rootExcess v : ℝ) := by
  rw [Lemma4_3.netInflow_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_eq_zero (by intro g _; simp [FlowInstance.augmented]), zero_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← root_arcs]
  simp [FlowInstance.augmented]
  ring

/-- `B u = 2 b`. -/
theorem capacity_netInflow (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) (v : Option V) :
    (incidence J.augmented.graph *ᵥ fun i => (J.augmented.capacity i : ℝ)) v =
      2 * J.augmented.inflow v := by
  have hδ : ∀ v, (J.rootExcess v : ℝ) = 2 * J.inflow v - J.grouped.capacityInflow v := by
    intro v
    simp [FlowInstance.rootExcess]
  cases v with
  | none =>
    have hb : ∑ v, (J.inflow v : ℝ) = 0 := by exact_mod_cast hJ
    rw [capacity_none]
    simp_rw [hδ, capacityInflow_eq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hb, Lemma4_3.netInflow_sum]
    simp [FlowInstance.augmented]
  | some v =>
    rw [capacity_some, hδ]
    simp [FlowInstance.augmented]

/-- Every vertex is joined to the root, so the graph is connected. -/
theorem connected (J : FlowInstance V E) : IsConnected J.augmented.graph := by
  have h : ∀ x, Relation.EqvGen (fun a b => ∃ e, J.augmented.graph.src e = a ∧
      J.augmented.graph.tgt e = b) x none := by
    intro x
    cases x with
    | none => exact .refl _
    | some v => exact .rel _ _ ⟨.inr (v, false), rfl, rfl⟩
  exact fun x y => (h x).trans _ _ _ ((h y).symm _ _)

end Lemma4_5

/-- **Lemma 4.5.** In an augmented instance all capacities are positive integers, the graph is
connected, and `B u / 2 = b`. -/
theorem lemma_4_5 (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) :
    (∀ i, 0 < J.augmented.capacity i) ∧ IsConnected J.augmented.graph ∧
    incidence J.augmented.graph *ᵥ (fun i => (J.augmented.capacity i : ℝ) / 2) =
      fun v => (J.augmented.inflow v : ℝ) := by
  refine ⟨?_, Lemma4_5.connected J, ?_⟩
  · rintro (g | a)
    · exact Lemma4_5.grouped_capacity_pos J g
    · exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right _ _)
  · funext v
    have h := Lemma4_5.capacity_netInflow J hJ v
    rw [Lemma4_3.netInflow_apply] at h ⊢
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, h]
    ring

end MinCostFlowRandomizedNearLinear
