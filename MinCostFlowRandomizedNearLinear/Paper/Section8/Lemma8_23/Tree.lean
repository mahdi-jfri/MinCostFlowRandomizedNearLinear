module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms

/-! # Leaf sets in a cut tree -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

namespace Lemma8_23

variable {V : Type*} [Fintype V] (T : CutTree V)

theorem mem_leaves {x : T.Node} {v : V} : v ∈ T.leaves x ↔ T.IsAbove x (T.leaf v) := by
  simp [CutTree.leaves]

theorem parent_ne_self {x : T.Node} : T.parent x ≠ some x := by
  intro h
  have hall : ∀ y, Relation.ReflTransGen (fun a b => T.parent a = some b) x y → y = x := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ h' ih =>
      rw [ih, h] at h'
      exact (Option.some.inj h').symm
  have hroot := hall _ (T.below_root x)
  rw [(T.parent_none x).mpr hroot.symm] at h
  exact absurd h (by simp)

theorem leaves_mono {x y : T.Node} (h : T.IsAbove y x) : T.leaves x ⊆ T.leaves y := by
  intro v hv
  rw [mem_leaves] at hv ⊢
  exact hv.trans h

theorem isAbove_parent {x x' : T.Node} (h : T.parent x = some x') : T.IsAbove x' x :=
  .single h

/-- The nodes above a node form a chain. -/
theorem isAbove_total {x y a : T.Node} (hx : T.IsAbove x a) (hy : T.IsAbove y a) :
    T.IsAbove y x ∨ T.IsAbove x y :=
  Relation.ReflTransGen.total_of_right_unique
    (fun _ _ _ h h' => Option.some.inj (h.symm.trans h')) hx hy

/-- Above a node there is only the node itself, or the parent and what is above it. -/
theorem eq_or_isAbove_parent {x x' y : T.Node} (hx : T.parent x = some x') (h : T.IsAbove y x) :
    y = x ∨ T.IsAbove y x' := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨b, hb, h'⟩
  · exact .inl rfl
  · rw [hx] at hb
    exact .inr (Option.some.inj hb ▸ h')

/-- The leaf set of a leaf. -/
theorem leaves_leaf (v : V) : T.leaves (T.leaf v) = {v} := by
  ext u
  rw [mem_leaves, Finset.mem_singleton]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with h' | ⟨c, _, h'⟩
    · exact (T.leaf_injective h').symm
    · exact absurd h' ((T.leaf_iff _).mp ⟨v, rfl⟩ c)
  · rintro rfl
    exact .refl

end Lemma8_23

end MinCostFlowRandomizedNearLinear
