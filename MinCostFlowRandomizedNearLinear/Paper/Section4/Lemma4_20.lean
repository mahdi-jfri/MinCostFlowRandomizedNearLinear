module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_20.Reached

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Lemma 4.20.** Let `f` be a feasible flow of an augmented instance with certifying prices `q`.
(a) If `f` is zero on all root arcs, then its restriction to the grouped instance is feasible, and the
restriction of `q` certifies it. (b) Otherwise the reached set is an infeasibility certificate for
the grouped instance. -/
theorem lemma_4_20 (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) (f : J.groups ⊕ V × Bool → ℝ)
    (q : Option V → ℝ) (hf : J.augmented.IsFeasible f) (hq : J.augmented.IsCertifying f q) :
    ((∀ a, f (.inr a) = 0) → J.grouped.IsFeasible (fun g => f (.inl g)) ∧
      J.grouped.IsCertifying (fun g => f (.inl g)) (fun v => q (some v))) ∧
    ((∃ a, f (.inr a) ≠ 0) → J.grouped.IsBlockingSet (J.reachedSet f)) := by
  refine ⟨fun h0 => ⟨⟨?_, fun g => hf.nonneg _, fun g => hf.le_capacity (.inl g)⟩, ?_⟩, ?_⟩
  · -- Root arcs carry no flow.
    funext v
    have h1 := congrFun hf.netInflow (some v)
    rw [Lemma4_20.incidence_augmented_some, h0, h0, sub_self, add_zero] at h1
    exact h1
  · exact fun x x' κ h => hq _ _ _ (Lemma4_20.residualStep_some J h)
  rintro ⟨⟨a, s⟩, ha⟩
  -- The net inflow at `r` is zero, so some arc `v r` carries flow.
  have hroot : ∑ v, f (.inr (v, false)) = ∑ v, f (.inr (v, true)) := by
    have h1 := congrFun hf.netInflow none
    rw [Lemma4_20.incidence_augmented_none] at h1
    exact sub_eq_zero.1 (h1.trans (by simp [FlowInstance.augmented]))
  obtain ⟨v, hv⟩ : ∃ v, 0 < f (.inr (v, false)) := by
    by_contra hno
    push Not at hno
    have h1 : ∀ v, f (.inr (v, false)) = 0 := fun v => le_antisymm (hno v) (hf.nonneg _)
    have h2 : ∑ v, f (.inr (v, true)) = 0 := by rw [← hroot]; simp [h1]
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hf.nonneg (.inr (v, true))).1 h2 a
      (Finset.mem_univ a)
    cases s
    · exact ha (h1 a)
    · exact ha h3
  set A := J.reachedSet f with hA
  -- Grouped arcs that leave `A` are full, and grouped arcs that enter `A` are empty.
  have harc : ∀ g : J.groups, ((if J.grouped.graph.tgt g ∈ A then (1 : ℝ) else 0) -
      (if J.grouped.graph.src g ∈ A then 1 else 0)) * f (.inl g) =
      -(if J.grouped.graph.src g ∈ A ∧ J.grouped.graph.tgt g ∉ A then
        (J.grouped.capacity g : ℝ) else 0) := fun g => by
    by_cases hs : J.grouped.graph.src g ∈ A <;> by_cases ht : J.grouped.graph.tgt g ∈ A
    · simp [hs, ht]
    · have hfull : f (.inl g) = J.grouped.capacity g := by
        by_contra hne
        exact ht (Lemma4_20.mem_reachedSet_of_step J hs
          (.forward g (lt_of_le_of_ne (hf.le_capacity (.inl g)) hne)))
      simp [hs, ht, hfull]
    · have hempty : f (.inl g) = 0 := by
        by_contra hne
        exact hs (Lemma4_20.mem_reachedSet_of_step J ht
          (.backward g (lt_of_le_of_ne (hf.nonneg _) (Ne.symm hne))))
      simp [hs, ht, hempty]
    · simp [hs, ht]
  -- `b(A) = (B f)(A)`.
  have hb : ∑ v ∈ A, (J.inflow v : ℝ) = -∑ g ∈ outBoundary J.grouped.graph A,
      (J.grouped.capacity g : ℝ) - ∑ v ∈ A, f (.inr (v, false)) := by
    calc ∑ v ∈ A, (J.inflow v : ℝ)
        = ∑ v ∈ A, (incidence J.augmented.graph *ᵥ f) (some v) :=
          Finset.sum_congr rfl fun v _ => (congrFun hf.netInflow (some v)).symm
      _ = ∑ v ∈ A, ((incidence J.grouped.graph *ᵥ fun g => f (.inl g)) v -
            f (.inr (v, false))) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [Lemma4_20.incidence_augmented_some, Lemma4_20.root_arc_eq_zero J hf hq hv, zero_sub,
            sub_eq_add_neg]
      _ = _ := by
          rw [Finset.sum_sub_distrib, Lemma4_20.sum_incidence, Finset.sum_congr rfl fun g _ => harc g,
            Finset.sum_neg_distrib, outBoundary, Finset.sum_filter]
  have hpos : 0 < ∑ v ∈ A, f (.inr (v, false)) :=
    Finset.sum_pos' (fun v _ => hf.nonneg _) ⟨v, Lemma4_20.mem_reachedSet_of_pos J hv, hv⟩
  have hfin : ((∑ v ∈ A, J.inflow v : ℤ) : ℝ) <
      ((-∑ g ∈ outBoundary J.grouped.graph A, (J.grouped.capacity g : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact Int.cast_lt.1 hfin

end MinCostFlowRandomizedNearLinear
