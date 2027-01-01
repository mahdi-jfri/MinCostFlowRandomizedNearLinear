module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Pipeline
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Trees

/-!
# Lemma 5.3: the tests of one tree are the leaf sets of its nonroot nodes
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

open TestTrees

/-- Grouping pairs `(x, g v)`, where `x` runs over a list `f v` without repetition. -/
theorem values_flatMap {Y Z : Type*} (l : List Z) (f : Z → List ℕ) (g : Z → Y)
    (hf : ∀ v ∈ l, (f v).Nodup) (k : ℕ) :
    values (l.flatMap fun v => (f v).map fun x => (x, g v)) k =
      (l.filter fun v => decide (k ∈ f v)).map g := by
  have h1 : ∀ (a : List ℕ) (y : Y), a.Nodup →
      values (a.map fun x => (x, y)) k = if k ∈ a then [y] else [] := by
    intro a y
    induction a with
    | nil => intro _; simp [values]
    | cons x a ih =>
      intro ha
      obtain ⟨hx, ha⟩ := List.nodup_cons.mp ha
      have h2 := ih ha
      unfold values at h2 ⊢
      rw [List.map_cons, List.filterMap_cons, h2]
      by_cases hk : x = k
      · subst hk
        simp [hx]
      · simp [hk, Ne.symm hk]
  induction l with
  | nil => simp [values]
  | cons v l ih =>
    have h2 := ih fun v hv => hf v (by simp [hv])
    have h3 := h1 (f v) (g v) (hf v (by simp))
    unfold values at h2 h3 ⊢
    rw [List.flatMap_cons, List.filterMap_append, h2, h3, List.filter_cons]
    by_cases hk : k ∈ f v <;> simp [hk]

/-- The path upwards, with at most `k` nodes. -/
def up (par : List (Option ℕ)) : ℕ → Option ℕ → List ℕ
  | 0, _ => []
  | _ + 1, none => []
  | k + 1, some x => x :: up par k (par.getD x none)

theorem nodePath_eq (κ : ℕ) (par : List (Option ℕ)) (v : ℕ) :
    nodePath κ par v = up par (κ + 1) (some v) := by
  have h : ∀ (l : List ℕ) (s : Option ℕ × List ℕ),
      (l.foldl (fun s _ => pathStep par s) s).2 = (up par l.length s.1).reverse ++ s.2 := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons a l ih =>
      rintro ⟨o, p⟩
      rw [List.foldl_cons, ih]
      cases o with
      | none =>
        have : ∀ k, up par k none = [] := fun k => by cases k <;> rfl
        simp [pathStep, this]
      | some x => simp [pathStep, up]
  unfold nodePath
  rw [h]
  simp

section Stored

variable {n : ℕ} {T : CutTree (Fin n)} {par : List (Option ℕ)} {num : T.Node ≃ Fin par.length}
  (hpar : ∀ x, par.getD (num x) none = (T.parent x).map fun x' => (num x' : ℕ))

include hpar

open scoped Classical in
theorem up_spec (x : T.Node) : ∀ k, (Finset.univ.filter fun y => T.IsAbove y x).card ≤ k →
    (up par k (some (num x))).Nodup ∧
      ∀ a, a ∈ up par k (some (num x)) ↔ ∃ y, T.IsAbove y x ∧ (num y : ℕ) = a := by
  have h := T.below_root x
  have hpos : ∀ x : T.Node, 0 < (Finset.univ.filter fun y => T.IsAbove y x).card := fun x =>
    Finset.card_pos.mpr ⟨x, by simpa using .refl⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro k hk
    cases k with
    | zero => exact absurd (hpos T.root) (by omega)
    | succ k =>
      have h1 : up par k (par.getD (num T.root) none) = [] := by
        rw [hpar, (T.parent_none T.root).mpr rfl]
        cases k <;> rfl
      rw [up, h1]
      refine ⟨by simp, fun a => ?_⟩
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨T.root, .refl, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rw [above_root hy]
  | @head x x' hx _ ih =>
    have hx : T.parent x = some x' := hx
    intro k hk
    cases k with
    | zero => exact absurd (hpos x) (by omega)
    | succ k =>
      have h1 : (Finset.univ.filter fun y => T.IsAbove y x') ⊂ Finset.univ.filter fun y => T.IsAbove y x := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact .head hx hy
        · have h2 : x ∈ Finset.univ.filter fun y => T.IsAbove y x := by simpa using .refl
          rw [← h] at h2
          exact not_above hx (by simpa using h2)
      obtain ⟨h2, h3⟩ := ih k (by have := Finset.card_lt_card h1; omega)
      have h4 : par.getD (num x) none = some (num x' : ℕ) := by rw [hpar, hx]; rfl
      rw [up, h4]
      refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, h2⟩, fun a => ?_⟩
      · obtain ⟨y, hy, hyx⟩ := (h3 _).mp h
        obtain rfl : y = x := num.injective (Fin.ext hyx)
        exact not_above hx hy
      · rw [List.mem_cons, h3]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact ⟨x, .refl, rfl⟩
          · exact ⟨y, .head hx hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          rcases above_cases hx hy with rfl | h
          · exact .inl rfl
          · exact .inr ⟨y, h, rfl⟩

/-- The list `nodePath` has the numbers of all nodes above a leaf. -/
theorem nodePath_spec (hleaf : ∀ v, (num (T.leaf v) : ℕ) = v) {κ : ℕ} (v : Fin n)
    (hdepth : T.depth v ≤ κ) : (nodePath κ par v).Nodup ∧
      ∀ x, (num x : ℕ) ∈ nodePath κ par v ↔ v ∈ T.leaves x := by
  classical
  have h1 : (Finset.univ.filter fun y => T.IsAbove y (T.leaf v)).card ≤ κ + 1 := by
    refine le_trans (Finset.card_le_card (t := insert T.root
      (Finset.univ.filter fun y => T.IsAbove y (T.leaf v) ∧ y ≠ T.root)) fun y hy => ?_)
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      by_cases h : y = T.root
      · exact .inl h
      · exact .inr ⟨hy, h⟩
    · refine le_trans (le_of_eq ?_) hdepth
      rw [CutTree.depth]
  obtain ⟨h2, h3⟩ := up_spec hpar (T.leaf v) (κ + 1) h1
  rw [hleaf] at h2 h3
  rw [nodePath_eq]
  refine ⟨h2, fun x => ?_⟩
  rw [h3, mem_leaves]
  exact ⟨fun ⟨y, hy, h⟩ => num.injective (Fin.ext h) ▸ hy, fun h => ⟨x, h, rfl⟩⟩

omit hpar in
/-- The tests of a tree, in the order of the numbers of the nodes. -/
theorem treeTests_eq (κ : ℕ) (vs : List ℕ) (par : List (Option ℕ))
    (h : ∀ v < vs.length, (nodePath κ par v).Nodup) : treeTests κ vs par =
      ((List.range par.length).filter fun x => (par.getD x none).isSome).map fun x =>
        ((List.range vs.length).filter fun v => decide (x ∈ nodePath κ par v)).map fun v =>
          vs.getD v 0 := by
  unfold treeTests nodeLeaves
  rw [← List.filterMap_eq_filter, List.map_filterMap]
  refine List.filterMap_congr fun x hx => ?_
  rw [getD_bucket _ (List.mem_range.mp hx), values_flatMap _ _ _ fun v hv => h v (List.mem_range.mp hv)]
  by_cases h : (par.getD x none).isSome <;> simp [Option.guard]

end Stored

end TestProgram

end MinCostFlowRandomizedNearLinear
