module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The reached set (Lemma 4.20)

Net inflows of the augmented instance, simple paths, and the vertices that residual steps reach.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma4_20

/-- A path of steps can be taken simple: no vertex occurs twice. -/
theorem exists_simple_path {W : Type*} {r : W → W → Prop} {a b : W}
    (h : Relation.ReflTransGen r a b) :
    ∃ l : List W, (a :: l).IsChain r ∧ (a :: l).Nodup ∧ (a :: l).getLast (by simp) = b := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp, rfl⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hl, hnd, hlast⟩ := ih
    by_cases ha : a ∈ c :: l
    · -- The path from `c` visits `a`. Keep only what comes after `a`.
      obtain ⟨s, t, hst⟩ := List.append_of_mem ha
      refine ⟨t, ?_, ?_, ?_⟩
      · rw [hst] at hl
        exact hl.right_of_append
      · rw [hst] at hnd
        exact hnd.of_append_right
      · rw [← hlast]
        simp only [hst]
        rw [List.getLast_append_of_ne_nil]
    · exact ⟨c :: l, List.isChain_cons_cons.2 ⟨hac, hl⟩, List.nodup_cons.2 ⟨ha, hnd⟩, by
        rw [List.getLast_cons (by simp)]; exact hlast⟩

/-- If prices rise by at most `M` along every step, then they rise by at most `M` times the number of
steps along a path. -/
theorem price_le_of_chain {W : Type*} {r : W → W → Prop} {q : W → ℝ} {M : ℝ}
    (hr : ∀ x x', r x x' → q x' ≤ q x + M) :
    ∀ (l : List W) (a : W), (a :: l).IsChain r →
      q ((a :: l).getLast (by simp)) ≤ q a + l.length * M
  | [], a, _ => by simp
  | c :: l, a, h => by
    rw [List.isChain_cons_cons] at h
    have h1 := price_le_of_chain hr l c h.2
    have h2 := hr a c h.1
    rw [List.getLast_cons (by simp)]
    push_cast [List.length_cons]
    linarith

/-- The net inflow of the augmented instance at a vertex `v ≠ r`. -/
theorem incidence_augmented_some (J : FlowInstance V E) (f : J.groups ⊕ V × Bool → ℝ) (v : V) :
    (incidence J.augmented.graph *ᵥ f) (some v) =
      (incidence J.grouped.graph *ᵥ fun g => f (.inl g)) v +
        (f (.inr (v, true)) - f (.inr (v, false))) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  · refine Finset.sum_congr rfl fun g _ => ?_
    refine congrArg (· * f (.inl g)) ?_
    exact congrArg₂ (· - ·) (if_congr Option.some_inj rfl rfl) (if_congr Option.some_inj rfl rfl)
  · simp [incidence, FlowInstance.augmented, Finset.sum_add_distrib, sub_eq_add_neg]

/-- The net inflow of the augmented instance at the root. -/
theorem incidence_augmented_none (J : FlowInstance V E) (f : J.groups ⊕ V × Bool → ℝ) :
    (incidence J.augmented.graph *ᵥ f) none =
      ∑ v, f (.inr (v, false)) - ∑ v, f (.inr (v, true)) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    incidence, FlowInstance.augmented, Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

/-- The net inflow of a vertex set: every arc counts once if it enters the set, and minus once if it
leaves the set. -/
theorem sum_incidence {W A : Type*} [DecidableEq W] [Fintype A]
    (G : DirectedMultigraph W A) (f : A → ℝ) (S : Finset W) :
    ∑ v ∈ S, (incidence G *ᵥ f) v =
      ∑ i, ((if G.tgt i ∈ S then 1 else 0) - (if G.src i ∈ S then 1 else 0)) * f i := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  simp [incidence, Finset.sum_sub_distrib]

/-- A residual step along a grouped arc is a residual step of the whole flow. -/
theorem residualStep_some (J : FlowInstance V E) {f : J.groups ⊕ V × Bool → ℝ} {x x' : V} {κ : ℤ}
    (h : J.grouped.ResidualStep (fun g => f (.inl g)) x x' κ) :
    J.augmented.ResidualStep f (some x) (some x') κ := by
  cases h with
  | forward i h => exact .forward (I := J.augmented) (.inl i) h
  | backward i h => exact .backward (I := J.augmented) (.inl i) h

omit [Fintype V] in
/-- The cost of a residual step along a grouped arc is at most `‖c'‖_∞`. -/
theorem cost_le (J : FlowInstance V E) {f : J.groups → ℝ} {x x' : V} {κ : ℤ}
    (h : J.grouped.ResidualStep f x x' κ) : (κ : ℝ) ≤ J.grouped.maxCost := by
  have hc : ∀ i, (J.grouped.cost i).natAbs ≤ J.grouped.maxCost := fun i =>
    Finset.le_sup (f := fun i => (J.grouped.cost i).natAbs) (Finset.mem_univ i)
  have h1 : κ ≤ (J.grouped.maxCost : ℤ) := by
    cases h with
    | forward i _ => have := hc i; omega
    | backward i _ => have := hc i; omega
  exact_mod_cast h1

section Reached

variable (J : FlowInstance V E) {f : J.groups ⊕ V × Bool → ℝ}

/-- What it means to be in the reached set. -/
theorem mem_reachedSet {x : V} : x ∈ J.reachedSet f ↔ ∃ v, 0 < f (.inr (v, false)) ∧
    Relation.ReflTransGen (fun a b => ∃ κ, J.grouped.ResidualStep (fun g => f (.inl g)) a b κ)
      v x := by
  classical
  simp [FlowInstance.reachedSet]

/-- The reached set contains every vertex `v` with `f_{vr} > 0`. -/
theorem mem_reachedSet_of_pos {v : V} (h : 0 < f (.inr (v, false))) : v ∈ J.reachedSet f := by
  exact (mem_reachedSet J).2 ⟨v, h, .refl⟩

/-- No residual step along a grouped arc leaves the reached set. -/
theorem mem_reachedSet_of_step {x x' : V} {κ : ℤ} (hx : x ∈ J.reachedSet f)
    (h : J.grouped.ResidualStep (fun g => f (.inl g)) x x' κ) : x' ∈ J.reachedSet f := by
  obtain ⟨v, hv, hp⟩ := (mem_reachedSet J).1 hx
  exact (mem_reachedSet J).2 ⟨v, hv, hp.tail ⟨κ, h⟩⟩

/-- The claim in the proof of Lemma 4.20: no flow enters the reached set from the root. Otherwise a
simple path of grouped arcs and two root arcs form a closed walk of residual steps with cost at most
`(n - 1) ‖c'‖_∞ - 2 L_c < 0`. -/
theorem root_arc_eq_zero {q : Option V → ℝ} (hf : J.augmented.IsFeasible f)
    (hq : J.augmented.IsCertifying f q) {x : V} (hx : x ∈ J.reachedSet f) :
    f (.inr (x, true)) = 0 := by
  by_contra hne
  have hpos : 0 < f (.inr (x, true)) := lt_of_le_of_ne (hf.nonneg _) (Ne.symm hne)
  obtain ⟨v, hv, hp⟩ := (mem_reachedSet J).1 hx
  obtain ⟨l, hl, hnd, hlast⟩ := exists_simple_path hp
  have h1 := price_le_of_chain (q := fun v => q (some v)) (M := J.grouped.maxCost)
    (fun a b ⟨κ, h⟩ => by
      have h2 := hq _ _ _ (residualStep_some J h)
      have h3 := cost_le J h
      linarith) l v hl
  rw [hlast] at h1
  -- The simple path has at most `n - 1` steps.
  have hlen : ((l.length : ℝ) + 1) * J.grouped.maxCost ≤ Fintype.card V * J.grouped.maxCost := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have := hnd.length_le_card
    rw [List.length_cons] at this
    exact_mod_cast this
  -- The steps from `x` to `r` and from `r` to `v`, each of cost `-L_c`.
  have h2 := hq _ _ _ (.backward (I := J.augmented) (.inr (x, true)) hpos)
  have h3 := hq _ _ _ (.backward (I := J.augmented) (.inr (v, false)) hv)
  have hL : (J.rootCost : ℝ) = 1 + Fintype.card V * J.grouped.maxCost := by
    simp [FlowInstance.rootCost]
  simp only [FlowInstance.augmented, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false,
    Int.cast_neg, Int.cast_natCast, hL] at h2 h3
  have h4 : (0 : ℝ) ≤ Fintype.card V * J.grouped.maxCost := by positivity
  have h5 : (0 : ℝ) ≤ J.grouped.maxCost := Nat.cast_nonneg _
  linarith

end Reached

end Lemma4_20

end MinCostFlowRandomizedNearLinear
