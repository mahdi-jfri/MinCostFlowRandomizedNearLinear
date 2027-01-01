module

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

namespace Lemma4_21

/-- Go through the arcs of a set one by one, and give each arc as much of the amount `a` as its
capacity allows. If `a` is at most the total capacity, then the whole amount is given away. -/
theorem exists_fill [DecidableEq E] (u : E → ℕ) (S : Finset E) :
    ∀ a, a ≤ ∑ i ∈ S, u i → ∃ f : E → ℕ, (∀ i, f i ≤ u i) ∧ ∑ i ∈ S, f i = a := by
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simpa [eq_comm] using ha⟩
  | insert e S he ih =>
    intro a ha
    rw [Finset.sum_insert he] at ha
    obtain ⟨f, hf, hsum⟩ := ih (a - min a (u e)) (by omega)
    refine ⟨Function.update f e (min a (u e)), fun i => ?_, ?_⟩
    · rcases eq_or_ne i e with rfl | hi
      · rw [Function.update_self]
        exact min_le_right _ _
      · rw [Function.update_of_ne hi]
        exact hf i
    · rw [Finset.sum_insert he, Function.update_self, Finset.sum_update_of_notMem he, hsum]
      omega

/-- An arc of positive capacity is in a group. -/
theorem key_mem (J : FlowInstance V E) (i : E) (hi : J.capacity i ≠ 0) : J.arcKey i ∈ J.groups :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩)

/-- A sum over the arcs, with a factor that depends only on the group, is a sum over the groups. The
arcs of capacity zero must not count. -/
theorem sum_groups {R : Type*} [CommRing R] (J : FlowInstance V E) (φ : V × V × ℤ → R) (x : E → R)
    (hx : ∀ i, J.capacity i = 0 → x i = 0) :
    ∑ i, φ (J.arcKey i) * x i = ∑ g : J.groups, φ g.1 * ∑ i with J.arcKey i = g.1, x i := by
  have h1 : ∀ g : V × V × ℤ, φ g * ∑ i with J.arcKey i = g, x i =
      ∑ i, if J.arcKey i = g then φ (J.arcKey i) * x i else 0 := by
    intro g
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [h]
    · rfl
  rw [Finset.sum_coe_sort J.groups fun g => φ g * ∑ i with J.arcKey i = g, x i]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hx i (by_contra fun h0 => h (key_mem J i h0)), mul_zero]

/-- Net inflows do not change when the amount of each group is spread over its arcs. -/
theorem netInflow_groups (J : FlowInstance V E) (x : E → ℝ) (f : J.groups → ℝ)
    (hx : ∀ i, J.capacity i = 0 → x i = 0)
    (hf : ∀ g : J.groups, ∑ i with J.arcKey i = g.1, x i = f g) :
    incidence J.graph *ᵥ x = incidence J.grouped.graph *ᵥ f := by
  funext v
  rw [Lemma4_3.netInflow_apply, Lemma4_3.netInflow_apply]
  have h := sum_groups J
    (fun g => ((if v = g.2.1 then 1 else 0) - (if v = g.1 then 1 else 0) : ℝ)) x hx
  simp_rw [hf] at h
  exact h

/-- Part (a). -/
theorem expand (J : FlowInstance V E) (f : J.groups → ℕ) (q : V → ℝ)
    (hf : J.grouped.IsFeasible (fun g => (f g : ℝ)))
    (hq : J.grouped.IsCertifying (fun g => (f g : ℝ)) q) :
    ∃ f' : E → ℕ, J.IsFeasible (fun i => (f' i : ℝ)) ∧
      J.IsCertifying (fun i => (f' i : ℝ)) q := by
  classical
  have hcap : ∀ g : J.groups, f g ≤ ∑ i with J.arcKey i = g.1, J.capacity i := fun g =>
    Nat.cast_le.mp (hf.le_capacity g)
  choose F hFle hFsum using fun g => exists_fill J.capacity _ (f g) (hcap g)
  -- An arc gets its part of the amount of its group. An arc without a group has capacity zero.
  let f' : E → ℕ := fun i => if h : J.arcKey i ∈ J.groups then F ⟨_, h⟩ i else 0
  have hle : ∀ i, f' i ≤ J.capacity i := by
    intro i
    simp only [f']
    split_ifs with h
    · exact hFle _ i
    · exact Nat.zero_le _
  have hsum : ∀ g : J.groups, ∑ i with J.arcKey i = g.1, f' i = f g := by
    intro g
    rw [← hFsum g]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hk : J.arcKey i = g.1 := (Finset.mem_filter.mp hi).2
    have hm : J.arcKey i ∈ J.groups := hk ▸ g.2
    have hg : (⟨J.arcKey i, hm⟩ : J.groups) = g := Subtype.ext hk
    simp only [f', dite_eq_left hm, hg]
  refine ⟨f', ⟨?_, fun i => Nat.cast_nonneg _, fun i => Nat.cast_le.mpr (hle i)⟩, ?_⟩
  · rw [netInflow_groups J _ (fun g => (f g : ℝ)) ?_ ?_, hf.netInflow]
    · rfl
    · intro i hi
      exact_mod_cast Nat.le_zero.mp (hi ▸ hle i)
    · intro g
      exact_mod_cast hsum g
  · rintro _ _ _ (⟨i, hi⟩ | ⟨i, hi⟩)
    · -- If an arc has room, then its group has room.
      have hi' : f' i < J.capacity i := Nat.cast_lt.mp hi
      have hm := key_mem J i (by omega)
      have hroom : f ⟨_, hm⟩ < J.grouped.capacity ⟨_, hm⟩ := by
        rw [← hsum]
        exact Finset.sum_lt_sum (fun j _ => hle j)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, hi'⟩
      exact hq _ _ _ (.forward (I := J.grouped) ⟨_, hm⟩ (Nat.cast_lt.mpr hroom))
    · -- If an arc has positive flow, then its group has positive flow.
      have hi' : 0 < f' i := Nat.cast_pos.mp hi
      have hm := key_mem J i (by have := hle i; omega)
      have hpos : 0 < f ⟨_, hm⟩ := by
        rw [← hsum]
        exact hi'.trans_le (Finset.single_le_sum (f := f') (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))
      exact hq _ _ _ (.backward (I := J.grouped) ⟨_, hm⟩ (Nat.cast_pos.mpr hpos))

/-- The total capacity of the arcs that leave `A` is the same in both instances. -/
theorem outBoundary_capacity (J : FlowInstance V E) (A : Finset V) :
    ∑ i ∈ outBoundary J.graph A, (J.capacity i : ℤ) =
      ∑ g ∈ outBoundary J.grouped.graph A, (J.grouped.capacity g : ℤ) := by
  have h := sum_groups J (fun g => if g.1 ∈ A ∧ g.2.1 ∉ A then (1 : ℤ) else 0)
    (fun i => (J.capacity i : ℤ)) (fun i hi => by simp [hi])
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [outBoundary, outBoundary, Finset.sum_filter, Finset.sum_filter]
  refine h.trans (Finset.sum_congr rfl fun g _ => ?_)
  simp [FlowInstance.grouped]

end Lemma4_21

/-- **Lemma 4.21**, without its running time. (a) An integral feasible flow of the grouped instance
with certifying prices `q` gives an integral feasible flow of the original instance with the same
certifying prices. (b) An infeasibility certificate `A` of the grouped instance is one of the original
instance. -/
theorem lemma_4_21 (J : FlowInstance V E) (hJ : ∑ v, J.inflow v = 0) :
    (∀ (f : J.groups → ℕ) (q : V → ℝ), J.grouped.IsFeasible (fun g => (f g : ℝ)) →
      J.grouped.IsCertifying (fun g => (f g : ℝ)) q →
      ∃ f' : E → ℕ, J.IsFeasible (fun i => (f' i : ℝ)) ∧
        J.IsCertifying (fun i => (f' i : ℝ)) q) ∧
    ∀ A, J.grouped.IsBlockingSet A → J.IsBlockingSet A := by
  refine ⟨Lemma4_21.expand J, fun A hA => ?_⟩
  unfold FlowInstance.IsBlockingSet at hA ⊢
  rw [Lemma4_21.outBoundary_capacity]
  exact hA

end MinCostFlowRandomizedNearLinear
