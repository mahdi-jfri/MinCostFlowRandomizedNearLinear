module

public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_3

/-!
# Lemma 6.6: helpers on parents, roots and the entries of `A`
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma6_6

open RowTree Lemma6_3

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
variable {X : CalcData R C} (hX : X.IsValid)
include hX

/-! ## The number `H` -/

omit [DecidableEq C] in
theorem one_le_H : 1 ≤ X.H := by
  have h1 : (1 : ℝ) ≤ X.L := by exact_mod_cast hX.L_range.1
  exact (Real.one_le_sqrt.2 h1).trans (le_up _)

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] hX in
theorem L_le_H_sq : (X.L : ℝ) ≤ X.H ^ 2 := by
  calc (X.L : ℝ) = √X.L ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    _ ≤ X.H ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_up _) 2

omit [DecidableEq C] in
theorem H_pos : 0 < X.H :=
  zero_lt_one.trans_le (one_le_H hX)

/-! ## Parents and roots -/

theorem parent_irrefl (x : X.Node) : ¬X.IsParent x x := by
  obtain ⟨T, hT, hx⟩ := exists_tree x
  exact fun h => not_parent_root (nodup_node (tree_nodup (hX.tree_some _ _ hT)) hx)
    (self_mem_nodes _) h.2

theorem node_parent_unique {x y z : X.Node} (hy : X.IsParent y x) (hz : X.IsParent z x) :
    y = z := by
  obtain ⟨T, hT, hyT⟩ := exists_tree y
  obtain ⟨T', hT', hzT⟩ := exists_tree z
  have hc : y.1.1 = z.1.1 := hy.1.trans hz.1.symm
  rw [← hc, hT, Option.some.injEq] at hT'
  subst hT'
  exact Subtype.ext (Prod.ext hc
    (parent_unique (tree_nodup (hX.tree_some _ _ hT)) hyT hzT hy.2 hz.2))

theorem root_no_parent {x y : X.Node} {j : C} (hx : X.IsRoot x j) : ¬X.IsParent y x := by
  intro h
  obtain ⟨T, hT, hy⟩ := exists_tree y
  rw [h.1, hx.1, hx.2, Option.some.injEq] at hT
  subst hT
  exact not_parent_root (tree_nodup (hX.tree_some _ _ hx.2)) hy h.2

omit hX [Fintype R] in
theorem root_unique {x y : X.Node} {j : C} (hx : X.IsRoot x j) (hy : X.IsRoot y j) : x = y :=
  Subtype.ext (Prod.ext (hx.1.trans hy.1.symm) (Option.some.inj (hx.2.symm.trans hy.2)))

omit hX [Fintype R] in
theorem root_or_parent (x : X.Node) : X.IsRoot x x.1.1 ∨ ∃ y : X.Node, X.IsParent y x := by
  obtain ⟨T, hT, hx⟩ := exists_tree x
  rcases exists_parent hx with h | ⟨y, hy, hp⟩
  · exact .inl ⟨rfl, h ▸ hT⟩
  · exact .inr ⟨⟨(x.1.1, y), mem_nodes.2 (nodesOf_some hT ▸ hy)⟩, rfl, hp⟩

/-- A node is a leaf or has exactly two children, whose leaves are disjoint. -/
theorem leaf_or_children (x : X.Node) : (∃ i, x.1.2 = leaf i) ∨
    ∃ y z : X.Node, y ≠ z ∧ (∀ w, X.IsParent x w ↔ w = y ∨ w = z) ∧
      x.1.2.rows = y.1.2.rows ∪ z.1.2.rows ∧ Disjoint y.1.2.rows z.1.2.rows := by
  obtain ⟨T, hT, hx⟩ := exists_tree x
  obtain ⟨⟨j, t⟩, hm⟩ := x
  cases t with
  | leaf i => exact .inl ⟨i, rfl⟩
  | node a b =>
    have hd := rows_disjoint (nodup_node (tree_nodup (hX.tree_some _ _ hT)) hx)
    have ha : (j, a) ∈ X.nodes :=
      mem_nodes.2 (nodesOf_some hT ▸ child_mem hx ⟨a, b, rfl, .inl rfl⟩)
    have hb : (j, b) ∈ X.nodes :=
      mem_nodes.2 (nodesOf_some hT ▸ child_mem hx ⟨a, b, rfl, .inr rfl⟩)
    refine .inr ⟨⟨(j, a), ha⟩, ⟨(j, b), hb⟩, ?_, ?_, rfl, hd⟩
    · intro h
      have hab : a = b := congrArg (fun w : X.Node => w.1.2) h
      exact nodes_disjoint hd (self_mem_nodes a) (hab ▸ self_mem_nodes a)
    · rintro ⟨⟨k, c⟩, hc⟩
      constructor
      · rintro ⟨hk, a', b', he, h⟩
        cases he
        cases hk
        rcases h with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · rintro (h | h) <;> cases h
        · exact ⟨rfl, a, b, rfl, .inl rfl⟩
        · exact ⟨rfl, a, b, rfl, .inr rfl⟩

/-! ## The entries of `A` -/

omit hX

omit [Fintype R] in
theorem A_inl_inl (i : R) (j : C) : X.A (.inl i) (.inl j) = 0 := rfl

omit [Fintype R] in
theorem A_leaf {i : R} {x : X.Node} (h : x.1.2 = leaf i) :
    X.A (.inl i) (.inr x) = SignType.sign (X.M i x.1.1) / (16 * X.H) := by
  simp only [CalcData.A, h, ite_true]

omit [Fintype R] in
theorem A_not_leaf {i : R} {x : X.Node} (h : x.1.2 ≠ leaf i) : X.A (.inl i) (.inr x) = 0 := by
  simp only [CalcData.A, h, ite_false]

omit [Fintype R] in
theorem A_diag (x : X.Node) : X.A (.inr x) (.inr x) = -(1 / 16) := by
  simp only [CalcData.A, ite_true]

omit [Fintype R] in
theorem A_other {x y : X.Node} (h : x ≠ y) (hp : ¬X.IsParent y x) :
    X.A (.inr x) (.inr y) = 0 := by
  simp only [CalcData.A, h, hp, ite_false]

omit [Fintype R] in
theorem A_root {x : X.Node} {j : C} (h : X.IsRoot x j) : X.A (.inr x) (.inl j) = X.p x := by
  simp only [CalcData.A, h, ite_true]

omit [Fintype R] in
theorem A_not_root {x : X.Node} {j : C} (h : ¬X.IsRoot x j) : X.A (.inr x) (.inl j) = 0 := by
  simp only [CalcData.A, h, ite_false]

include hX in
theorem A_parent {x y : X.Node} (hp : X.IsParent y x) :
    X.A (.inr x) (.inr y) = X.p x / (16 * X.p y) := by
  have h : x ≠ y := by
    rintro rfl
    exact parent_irrefl hX x hp
  simp only [CalcData.A, h, hp, ite_false, ite_true]

omit [Fintype R] in
theorem leaf_of_ne_zero {i : R} {x : X.Node} (h : X.A (.inl i) (.inr x) ≠ 0) : x.1.2 = leaf i :=
  not_not.1 fun h' => h (A_not_leaf h')

omit [Fintype R] in
theorem root_of_ne_zero {x : X.Node} {j : C} (h : X.A (.inr x) (.inl j) ≠ 0) : X.IsRoot x j :=
  not_not.1 fun h' => h (A_not_root h')

omit [Fintype R] in
theorem parent_of_ne_zero {x y : X.Node} (h : X.A (.inr x) (.inr y) ≠ 0) (hxy : x ≠ y) :
    X.IsParent y x :=
  not_not.1 fun h' => h (A_other hxy h')

end Lemma6_6

end MinCostFlowRandomizedNearLinear
