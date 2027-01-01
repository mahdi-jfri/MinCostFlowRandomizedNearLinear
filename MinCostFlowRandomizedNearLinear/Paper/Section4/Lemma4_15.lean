module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_15.Temp

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Lemma 4.15** (Euler rounding), without its running time. A vector `f` of multiples of `2^-l`
within the capacities, whose net inflows differ from `b` by less than one in total, can be rounded to
an integral feasible flow that keeps the amounts of all empty and full arcs. -/
theorem lemma_4_15 (I : FlowInstance V E) (hb : ∑ v, I.inflow v = 0) (l : ℕ) (f : E → ℝ)
    (hf : ∀ i, OnGrid ((2 ^ l)⁻¹) (f i)) (h0 : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ I.capacity i)
    (h1 : ∑ v, |(incidence I.graph *ᵥ f) v - I.inflow v| < 1) :
    ∃ f' : E → ℕ, I.IsFeasible (fun i => (f' i : ℝ)) ∧
      ∀ i, f i = 0 ∨ f i = I.capacity i → (f' i : ℝ) = f i := by
  classical
  -- The excess of each vertex, and the amounts with the temporary arcs.
  set e : V → ℝ := fun v => (incidence I.graph *ᵥ f) v - I.inflow v with he
  set g : E ⊕ V → ℝ := Sum.elim f fun v => |e v| with hg
  set T : Finset (E ⊕ V) := Finset.univ.map Function.Embedding.inr
  have hT : ∀ g : E ⊕ V → ℝ, ∑ a ∈ T, g a = ∑ v, g (.inr v) := fun g => Finset.sum_map _ _ _
  have hsum : ∑ v, e v = 0 := by
    have h2 : ∑ v, (I.inflow v : ℝ) = 0 := by exact_mod_cast hb
    simp only [he, Finset.sum_sub_distrib, Lemma4_15.sum_incidence_mulVec, h2, sub_zero]
  have hsome : ∀ v, (incidence (Lemma4_15.tempGraph I.graph e) *ᵥ g) (some v) = I.inflow v :=
    fun v => by rw [hg, Lemma4_15.incidence_tempGraph_excess, he]; ring
  have hnone : (incidence (Lemma4_15.tempGraph I.graph e) *ᵥ g) none = 0 := by
    rw [hg, Lemma4_15.incidence_tempGraph_none, hsum]
  have hgrid : ∀ a, OnGrid ((2 ^ l)⁻¹) (g a) := by
    rintro (i | v)
    · exact hf i
    · choose m hm using hf
      have h2 : e v = ((Lemma4_15.net I.graph m v - I.inflow v * 2 ^ l : ℤ) : ℝ) * (2 ^ l)⁻¹ := by
        simp only [he]
        rw [show f = fun i => (m i : ℝ) * (2 ^ l)⁻¹ from funext hm, Lemma4_15.incidence_mulVec_eq]
        push_cast
        field_simp
      refine ⟨|Lemma4_15.net I.graph m v - I.inflow v * 2 ^ l|, ?_⟩
      change |e v| = _
      rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ l)⁻¹), Int.cast_abs]
  obtain ⟨g', k1, k2, k3, k4, k5, k6⟩ := Lemma4_15.rounds (Lemma4_15.tempGraph I.graph e) T
    (Sum.elim I.capacity fun _ => 1) l g hgrid
    (by
      rintro (i | v)
      · exact h0 i
      · exact abs_nonneg _)
    (by
      rintro (i | v)
      · exact hu i
      · have h2 := Finset.single_le_sum (f := fun v => |e v|) (fun v _ => abs_nonneg _)
          (Finset.mem_univ v)
        change |e v| ≤ ((1 : ℕ) : ℝ)
        rw [Nat.cast_one]
        exact h2.trans h1.le)
    (by
      rintro (_ | v)
      · exact ⟨0, by rw [hnone, Int.cast_zero]⟩
      · exact ⟨_, hsome v⟩)
  choose z hz using k1
  -- The total amount on the temporary arcs is a nonnegative integer less than one.
  have htemp : ∀ v, g' (.inr v) = 0 := by
    rw [hT, hT] at k5
    have h2 : ∑ v, g' (.inr v) < 1 := lt_of_le_of_lt k5 h1
    have h3 : ∑ v, g' (.inr v) = 0 := by
      have h4 : 0 ≤ ∑ v, g' (.inr v) := Finset.sum_nonneg fun v _ => k2 _
      simp only [hz] at h2 h4 ⊢
      rw [← Int.cast_sum] at h2 h4 ⊢
      have h5 : ∑ v, z (.inr v) < 1 := by exact_mod_cast h2
      have h6 : 0 ≤ ∑ v, z (.inr v) := by exact_mod_cast h4
      rw [show ∑ v, z (.inr v) = 0 by omega, Int.cast_zero]
    exact fun v => (Finset.sum_eq_zero_iff_of_nonneg fun v _ => k2 (.inr v)).1 h3 v
      (Finset.mem_univ v)
  have hnat : ∀ i, ((z (.inl i)).toNat : ℝ) = g' (.inl i) := fun i => by
    have h2 : 0 ≤ z (.inl i) := by
      have := k2 (.inl i)
      rw [hz] at this
      exact_mod_cast this
    rw [hz]
    exact_mod_cast Int.toNat_of_nonneg h2
  refine ⟨fun i => (z (.inl i)).toNat, ⟨?_, fun i => Nat.cast_nonneg _, fun i => ?_⟩,
    fun i hi => ?_⟩
  · funext v
    simp only [hnat]
    have h2 := congrFun k4 (some v)
    rw [hsome, Lemma4_15.incidence_tempGraph_some] at h2
    simpa [htemp] using h2
  · rw [hnat]
    exact k3 (.inl i)
  · -- Empty and full arcs have integral amounts, so they never change.
    rw [hnat]
    refine k6 (.inl i) ?_
    rcases hi with h | h
    · exact ⟨0, by rw [Int.cast_zero]; exact h⟩
    · exact ⟨I.capacity i, by rw [Int.cast_natCast]; exact h⟩

end MinCostFlowRandomizedNearLinear
