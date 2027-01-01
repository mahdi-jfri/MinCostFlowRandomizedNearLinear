module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import Mathlib.Order.WellFounded

/-!
# Lemma 5.3: facts about cut trees

A cut tree in which every node with children has at least two of them has fewer than `2 n` nodes, and the
leaf set of a nonroot node is not empty and does not have all leaves. Along the path from the root to a leaf,
the price differences sum to the price of the leaf minus the price of the root.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestTrees

variable {V : Type*} [Fintype V] {T : CutTree V}

theorem mem_leaves {x : T.Node} {v : V} : v ∈ T.leaves x ↔ T.IsAbove x (T.leaf v) := by
  classical
  simp [CutTree.leaves]

omit [Fintype V] in
theorem above_parent {x x' : T.Node} (h : T.parent x = some x') : T.IsAbove x' x :=
  .single h

omit [Fintype V] in
/-- The path upwards from `x` starts at `x` or goes through the parent of `x`. -/
theorem above_cases {x x' y : T.Node} (hx : T.parent x = some x') (h : T.IsAbove y x) :
    y = x ∨ T.IsAbove y x' := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, h⟩
  · exact .inl h.symm
  · obtain rfl : x' = z := Option.some.inj (hx.symm.trans hz)
    exact .inr h

omit [Fintype V] in
theorem above_root {y : T.Node} (h : T.IsAbove y T.root) : y = T.root := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, h⟩
  · exact h.symm
  · rw [(T.parent_none T.root).mpr rfl] at hz
    cases hz

omit [Fintype V] in
/-- No node lies above its own parent. -/
theorem not_above {x x' : T.Node} (hx : T.parent x = some x') : ¬T.IsAbove x x' := by
  have h := T.below_root x
  induction h using Relation.ReflTransGen.head_induction_on generalizing x' with
  | refl =>
    rw [(T.parent_none T.root).mpr rfl] at hx
    cases hx
  | @head a b hab _ ih =>
    obtain rfl : b = x' := Option.some.inj (Eq.trans (Eq.symm hab) hx)
    intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, h⟩
    · subst h
      exact ih hx .refl
    · exact ih hz (h.tail hab)

omit [Fintype V] in
/-- Two nodes above the same node lie one above the other. -/
theorem above_total {x y a : T.Node} (hx : T.IsAbove x a) (hy : T.IsAbove y a) :
    T.IsAbove x y ∨ T.IsAbove y x := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inr hy
  | head hab h ih =>
    rcases above_cases hab hy with rfl | h'
    · exact .inl (.head hab h)
    · exact ih h'

omit [Fintype V] in
open scoped Classical in
/-- "The sum … telescopes along the path from the root to the leaf `v`." -/
theorem telescope (g : T.Node → ℝ) (x : T.Node) :
    ∑ y, (if T.IsAbove y x then (T.parent y).elim 0 fun y' => g y - g y' else 0) = g x - g T.root := by
  have h := T.below_root x
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rw [sub_self]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · rw [above_root h, (T.parent_none T.root).mpr rfl]
      rfl
    · rfl
  | @head a b hab _ ih =>
    have hab : T.parent a = some b := hab
    have e : ∀ y, (if T.IsAbove y a then (T.parent y).elim 0 fun y' => g y - g y' else 0) =
        (if y = a then g a - g b else 0) +
          if T.IsAbove y b then (T.parent y).elim 0 fun y' => g y - g y' else 0 := by
      intro y
      by_cases hy : y = a
      · subst hy
        rw [ite_eq_left .refl, ite_eq_left rfl, ite_eq_right (not_above hab), hab, add_zero]
        rfl
      · rw [ite_eq_right hy, zero_add]
        refine ite_congr (propext ⟨fun h => ?_, fun h => .head hab h⟩) (fun _ => rfl) fun _ => rfl
        exact (above_cases hab h).resolve_left hy
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
    ring

/-- Below every node there is a leaf. -/
theorem leaves_nonempty (x : T.Node) : (T.leaves x).Nonempty := by
  have hwf : WellFounded (Relation.TransGen fun a b : T.Node => T.parent a = some b) := by
    have : Std.Irrefl (Relation.TransGen fun a b : T.Node => T.parent a = some b) := ⟨fun a h => by
      obtain ⟨b, hb, h⟩ := Relation.TransGen.head'_iff.mp h
      exact not_above hb h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction x using hwf.induction with
  | _ x ih =>
    by_cases h : ∃ v, T.leaf v = x
    · obtain ⟨v, rfl⟩ := h
      exact ⟨v, mem_leaves.mpr .refl⟩
    · rw [T.leaf_iff x] at h
      push Not at h
      obtain ⟨y, hy⟩ := h
      obtain ⟨v, hv⟩ := ih y (.single hy)
      exact ⟨v, mem_leaves.mpr ((mem_leaves.mp hv).tail hy)⟩

/-- "Every `C_x` with `x` nonroot is a nonempty proper subset." -/
theorem exists_not_mem_leaves (hT : T.IsBranching) {x : T.Node} (hx : x ≠ T.root) :
    ∃ v, v ∉ T.leaves x := by
  classical
  obtain ⟨x', hx'⟩ : ∃ x', T.parent x = some x' :=
    Option.ne_none_iff_exists'.mp fun h => hx ((T.parent_none x).mp h)
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (hT x' ⟨x, hx'⟩) x
  have hy : T.parent y = some x' := by simpa using hy
  obtain ⟨v, hv⟩ := leaves_nonempty y
  refine ⟨v, fun hv' => ?_⟩
  rcases above_total (mem_leaves.mp hv) (mem_leaves.mp hv') with h | h
  · rcases above_cases hx' h with h | h
    · exact hyx h
    · exact not_above hy h
  · rcases above_cases hy h with h | h
    · exact hyx h.symm
    · exact not_above hx' h

/-- "A tree with `n'` leaves has fewer than `2 n'` nonroot nodes." It has at most `2 n' - 1` nodes. -/
theorem card_nodes (hT : T.IsBranching) : Fintype.card T.Node + 1 ≤ 2 * Fintype.card V := by
  classical
  have h1 : ∑ y : T.Node, (Finset.univ.filter fun x => T.parent x = some y).card + 1 =
      Fintype.card T.Node := by
    have e : ∀ x : T.Node, (Finset.univ.filter fun y => T.parent x = some y).card =
        if x = T.root then 0 else 1 := by
      intro x
      split_ifs with hx
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ h
        rw [(T.parent_none x).mpr hx] at h
        cases h
      · obtain ⟨x', hx'⟩ : ∃ x', T.parent x = some x' :=
          Option.ne_none_iff_exists'.mp fun h => hx ((T.parent_none x).mp h)
        rw [Finset.card_eq_one]
        refine ⟨x', Finset.ext fun y => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hx',
          Option.some.injEq]
        exact eq_comm
    have e' := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset T.Node)) (t := (Finset.univ : Finset T.Node))
      fun x y => T.parent x = some y
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e'
    rw [← e', Finset.sum_congr rfl fun x _ => e x]
    have h2 := Finset.sum_erase_add (Finset.univ : Finset T.Node) (fun x => if x = T.root then 0 else 1)
      (Finset.mem_univ T.root)
    rw [ite_eq_left rfl, add_zero] at h2
    rw [← h2, Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx),
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_add_one (Finset.mem_univ _),
      Finset.card_univ]
  have h2 : (Finset.univ.filter fun y : T.Node => ∃ v, T.leaf v = y).card = Fintype.card V := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ T.leaf_injective]
    congr 1
    ext y
    simp
  have h3 : 2 * (Finset.univ.filter fun y : T.Node => ¬∃ v, T.leaf v = y).card ≤
      ∑ y : T.Node, (Finset.univ.filter fun x => T.parent x = some y).card := by
    rw [mul_comm, ← smul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ 2 fun y hy => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have hy : ¬∃ v, T.leaf v = y := by simpa using hy
    rw [T.leaf_iff y] at hy
    push Not at hy
    exact hT y hy
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T.Node))
    fun y => ∃ v, T.leaf v = y
  rw [Finset.card_univ] at h4
  omega

end TestTrees

end MinCostFlowRandomizedNearLinear
