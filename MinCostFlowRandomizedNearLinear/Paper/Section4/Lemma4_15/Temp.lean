module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_15.Round

/-!
# All rounds, and the temporary arcs (Lemma 4.15)

The rounds one after the other, and the graph with the temporary vertex and arcs.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma4_15

/-- All rounds, for `j = l, …, 1`: the amounts become integers. Amounts that are integers from the
beginning never change. -/
theorem rounds {W A : Type*} [DecidableEq W] [Fintype A] [DecidableEq A]
    (G : DirectedMultigraph W A) (T : Finset A) (u : A → ℕ) (l : ℕ) :
    ∀ f : A → ℝ, (∀ a, OnGrid ((2 ^ l)⁻¹) (f a)) → (∀ a, 0 ≤ f a) → (∀ a, f a ≤ u a) →
      (∀ v, ∃ b : ℤ, (incidence G *ᵥ f) v = b) →
      ∃ f' : A → ℝ, (∀ a, ∃ z : ℤ, f' a = z) ∧ (∀ a, 0 ≤ f' a) ∧ (∀ a, f' a ≤ u a) ∧
        incidence G *ᵥ f' = incidence G *ᵥ f ∧ ∑ a ∈ T, f' a ≤ ∑ a ∈ T, f a ∧
        ∀ a, (∃ z : ℤ, f a = z) → f' a = f a := by
  induction l with
  | zero =>
    intro f hf h0 hu _
    exact ⟨f, fun a => (hf a).imp fun z hz => by simpa using hz, h0, hu, rfl, le_rfl,
      fun _ _ => rfl⟩
  | succ j ih =>
    intro f hf h0 hu hb
    obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := round G T u j f hf h0 hu hb
    obtain ⟨f', k1, k2, k3, k4, k5, k6⟩ := ih g h1 h2 h3 (by rw [h4]; exact hb)
    refine ⟨f', k1, k2, k3, k4.trans h4, k5.trans h5, fun a ⟨z, hz⟩ => ?_⟩
    -- An integer is an even multiple of `2^-(j+1)`.
    have h7 : g a = f a := h6 a ⟨z * 2 ^ j, by rw [hz]; push_cast; field_simp⟩
    rw [k6 a ⟨z, h7.trans hz⟩, h7]

/-- The graph with the temporary vertex `none`. The temporary arc of a vertex `v` goes from `v` to
`none` if the excess `e_v` is positive, and from `none` to `v` otherwise. The paper adds no arc if the
excess is zero. Here this arc has amount zero, so no round changes it. -/
noncomputable def tempGraph (G : DirectedMultigraph V E) (e : V → ℝ) :
    DirectedMultigraph (Option V) (E ⊕ V) where
  src := Sum.elim (fun i => some (G.src i)) fun v => if 0 < e v then some v else none
  tgt := Sum.elim (fun i => some (G.tgt i)) fun v => if 0 < e v then none else some v

omit [Fintype V] [Fintype E] in
/-- The columns of the original arcs do not change. -/
theorem incidence_tempGraph_inl (G : DirectedMultigraph V E) (e : V → ℝ) (v : V) (i : E) :
    incidence (tempGraph G e) (some v) (.inl i) = incidence G v i :=
  congrArg₂ (· - ·) (if_congr Option.some_inj rfl rfl) (if_congr Option.some_inj rfl rfl)

/-- The net inflow at an old vertex. -/
theorem incidence_tempGraph_some (G : DirectedMultigraph V E) (e : V → ℝ) (g : E ⊕ V → ℝ) (v : V) :
    (incidence (tempGraph G e) *ᵥ g) (some v) = (incidence G *ᵥ fun i => g (.inl i)) v +
      ∑ w, incidence (tempGraph G e) (some v) (.inr w) * g (.inr w) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, incidence_tempGraph_inl]

/-- With the amounts `|e_v|` on the temporary arcs, the net inflow at an old vertex drops by its
excess. -/
theorem incidence_tempGraph_excess (G : DirectedMultigraph V E) (e : V → ℝ) (f : E → ℝ) (v : V) :
    (incidence (tempGraph G e) *ᵥ Sum.elim f fun w => |e w|) (some v) =
      (incidence G *ᵥ f) v - e v := by
  rw [incidence_tempGraph_some, sub_eq_add_neg]
  congr 1
  rw [Finset.sum_eq_single v]
  · by_cases h : 0 < e v
    · simp [incidence, tempGraph, h, abs_of_pos h]
    · simp [incidence, tempGraph, h, abs_of_nonpos (not_lt.1 h)]
  · intro w _ hw
    by_cases h : 0 < e w <;> simp [incidence, tempGraph, h, Ne.symm hw]
  · simp

/-- With the amounts `|e_v|` on the temporary arcs, the net inflow at the temporary vertex is the sum
of the excesses. -/
theorem incidence_tempGraph_none (G : DirectedMultigraph V E) (e : V → ℝ) (f : E → ℝ) :
    (incidence (tempGraph G e) *ᵥ Sum.elim f fun w => |e w|) none = ∑ v, e v := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : ∀ i, incidence (tempGraph G e) none (.inl i) = 0 := fun i => by
    simp [incidence, tempGraph]
  simp only [h1, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : 0 < e w
  · simp [incidence, tempGraph, h, abs_of_pos h]
  · simp [incidence, tempGraph, h, abs_of_nonpos (not_lt.1 h)]

/-- The columns of `B` sum to zero, so all net inflows together are zero. -/
theorem sum_incidence_mulVec (G : DirectedMultigraph V E) (f : E → ℝ) :
    ∑ v, (incidence G *ᵥ f) v = 0 := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_mul]
  simp [incidence, Finset.sum_sub_distrib]

end Lemma4_15

end MinCostFlowRandomizedNearLinear
