module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Instances

/-!
# Trial amounts and the reached set (Section 4)

The amounts of Lemma 4.16 and the set of Lemma 4.20.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- `f` is a nearest multiple of `Δ` to `x`. -/
def IsNearestMultiple (Δ x f : ℝ) : Prop :=
  OnGrid Δ f ∧ ∀ g, OnGrid Δ g → |f - x| ≤ |g - x|

/-- The amounts `f` that Lemma 4.16 defines from prices `P`: for each arc `i` of the augmented
instance, `f_i` is a nearest multiple of `N^-3` to `min(u_i, [-s_{i,+}]₊ / γ)`, for `γ = N^8`. -/
def FlowInstance.IsTrialAmount (J : FlowInstance V E) (P : SplitVertex J → ℝ)
    (f : J.groups ⊕ V × Bool → ℝ) : Prop :=
  ∀ i, IsNearestMultiple (((J.bigN : ℝ) ^ 3)⁻¹)
    (min (J.augmented.capacity i : ℝ)
      ((J.scaledCost ((J.bigN : ℝ) ^ 8) P (i, true))⁻ / (J.bigN : ℝ) ^ 8)) (f i)

open Classical in
/-- The set `A` of Lemma 4.20: the vertices of the grouped instance that can be reached by residual
steps along arcs of the grouped instance from some vertex `v` with `f_{vr} > 0`. -/
noncomputable def FlowInstance.reachedSet (J : FlowInstance V E) (f : J.groups ⊕ V × Bool → ℝ) :
    Finset V :=
  Finset.univ.filter fun x => ∃ v, 0 < f (.inr (v, false)) ∧
    Relation.ReflTransGen (fun a b => ∃ κ, J.grouped.ResidualStep (fun g => f (.inl g)) a b κ) v x

end MinCostFlowRandomizedNearLinear
