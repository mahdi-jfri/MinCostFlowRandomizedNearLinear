module

public import Mathlib.Data.Fintype.EquivFin
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_23.Tree

/-!
# The cut tree of a family of sets

The groups of `ℱ_i` are a family of sets in which any two sets are disjoint or nested. When it contains `V` and
the single vertices, its sets are the nodes of a cut tree, and the parent of a set is the least set that
properly contains it.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

namespace Lemma8_3

variable {V : Type*} [Fintype V]

/-- A family of sets that is the family of leaf sets of a tree. -/
structure IsLaminar (F : Finset (Finset V)) : Prop where
  /-- The sets are not empty. -/
  nonempty : ∀ C ∈ F, C.Nonempty
  /-- The set `V` is in the family. -/
  univ_mem : Finset.univ ∈ F
  /-- The single vertices are in the family. -/
  singleton_mem : ∀ v, {v} ∈ F
  /-- Two sets with a common vertex are nested. -/
  nested : ∀ C ∈ F, ∀ C' ∈ F, ∀ v, v ∈ C → v ∈ C' → C ⊆ C' ∨ C' ⊆ C

section Construction

variable {F : Finset (Finset V)} (hF : IsLaminar F)

/-- The set of a node. The nodes are the numbers below the size of the family. -/
noncomputable def setOf (F : Finset (Finset V)) (x : Fin F.card) : Finset V :=
  (F.equivFin.symm x).1

theorem setOf_mem (x : Fin F.card) : setOf F x ∈ F := (F.equivFin.symm x).2

theorem setOf_injective : Function.Injective (setOf F) :=
  Subtype.val_injective.comp F.equivFin.symm.injective

theorem exists_setOf {C : Finset V} (hC : C ∈ F) : ∃ x, setOf F x = C :=
  ⟨F.equivFin ⟨C, hC⟩, by simp [setOf]⟩

/-- `y` is the least node above `x`. -/
def IsNext (F : Finset (Finset V)) (x y : Fin F.card) : Prop :=
  setOf F x ⊂ setOf F y ∧ ∀ y', setOf F x ⊂ setOf F y' → setOf F y ⊆ setOf F y'

theorem isNext_unique {x y y' : Fin F.card} (h : IsNext F x y) (h' : IsNext F x y') : y = y' :=
  setOf_injective ((h.2 _ h'.1).antisymm (h'.2 _ h.1))

open scoped Classical in
/-- The parent of a node. -/
noncomputable def parentOf (F : Finset (Finset V)) (x : Fin F.card) : Option (Fin F.card) :=
  if h : ∃ y, IsNext F x y then some h.choose else none

theorem parentOf_eq_some {x y : Fin F.card} : parentOf F x = some y ↔ IsNext F x y := by
  unfold parentOf
  constructor
  · intro h
    split_ifs at h with h'
    rw [← Option.some.inj h]
    exact h'.choose_spec
  · intro h
    have h' : ∃ y, IsNext F x y := ⟨y, h⟩
    rw [dite_eq_left h', isNext_unique h'.choose_spec h]

include hF

/-- Every set other than `V` has a parent. -/
theorem exists_isNext {x : Fin F.card} (hx : setOf F x ≠ Finset.univ) : ∃ y, IsNext F x y := by
  classical
  obtain ⟨r, hr⟩ := exists_setOf hF.univ_mem
  obtain ⟨y, hy, hmin⟩ := (Finset.univ.filter fun y => setOf F x ⊂ setOf F y).exists_min_image
    (fun y => (setOf F y).card) ⟨r, by
      rw [Finset.mem_filter, hr]
      exact ⟨Finset.mem_univ _, (Finset.subset_univ _).ssubset_of_ne hx⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hmin
  refine ⟨y, hy, fun y' hy' => ?_⟩
  obtain ⟨v, hv⟩ := hF.nonempty _ (setOf_mem x)
  rcases hF.nested _ (setOf_mem y) _ (setOf_mem y') v (hy.1 hv) (hy'.1 hv) with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmin y' hy')).ge

/-- The nodes above `x` are the nodes whose sets contain the set of `x`. -/
theorem above_iff {x y : Fin F.card} :
    Relation.ReflTransGen (fun a b => parentOf F a = some b) x y ↔ setOf F x ⊆ setOf F y := by
  constructor
  · intro h
    induction h with
    | refl => exact subset_rfl
    | tail _ h ih => exact ih.trans (parentOf_eq_some.mp h).1.1
  · intro h
    induction hn : Fintype.card V - (setOf F x).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases eq_or_ne x y with rfl | hne
      · exact .refl
      have hss : setOf F x ⊂ setOf F y := h.ssubset_of_ne fun h' => hne (setOf_injective h')
      have hx : setOf F x ≠ Finset.univ := fun h' => by
        rw [h'] at hss
        exact hss.2 (Finset.subset_univ _)
      obtain ⟨p, hp⟩ := exists_isNext hF hx
      have h1 := Finset.card_lt_card hp.1
      have h2 := Finset.card_le_univ (setOf F p)
      exact .head (parentOf_eq_some.mpr hp) (ih _ (by omega) (hp.2 y hss) rfl)

/-- A set with more than one vertex has a child. -/
theorem exists_child {x : Fin F.card} (hx : ∀ v, setOf F x ≠ {v}) : ∃ y, IsNext F y x := by
  classical
  obtain ⟨v, hv⟩ := hF.nonempty _ (setOf_mem x)
  obtain ⟨l, hl⟩ := exists_setOf (hF.singleton_mem v)
  obtain ⟨y, hy, hmax⟩ := (Finset.univ.filter fun y => setOf F y ⊂ setOf F x).exists_max_image
    (fun y => (setOf F y).card) ⟨l, by
      rw [Finset.mem_filter, hl]
      exact ⟨Finset.mem_univ _,
        (Finset.singleton_subset_iff.mpr hv).ssubset_of_ne (hx v).symm⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hmax
  refine ⟨y, hy, fun y' hy' => ?_⟩
  obtain ⟨u, hu⟩ := hF.nonempty _ (setOf_mem y)
  rcases hF.nested _ (setOf_mem x) _ (setOf_mem y') u (hy.1 hu) (hy'.1 hu) with h | h
  · exact h
  · by_contra hnot
    have := hmax y' (h.ssubset_of_ne fun h' => hnot h'.ge)
    exact absurd (Finset.card_lt_card hy') (not_lt.mpr this)

/-- The family is the family of leaf sets of a cut tree. -/
theorem exists_tree :
    ∃ T : CutTree V, (∀ x, T.leaves x ∈ F) ∧ ∀ C ∈ F, ∃! x, T.leaves x = C := by
  classical
  choose leaf hleaf using fun v => exists_setOf (hF.singleton_mem v)
  obtain ⟨root, hroot⟩ := exists_setOf hF.univ_mem
  let T : CutTree V :=
    { Node := Fin F.card
      parent := parentOf F
      leaf := leaf
      root := root
      parent_none := fun x => by
        constructor
        · intro h
          by_contra hne
          obtain ⟨y, hy⟩ := exists_isNext hF (x := x) fun h' =>
            hne (setOf_injective (h'.trans hroot.symm))
          rw [parentOf_eq_some.mpr hy] at h
          exact absurd h (by simp)
        · rintro rfl
          rcases h : parentOf F x with _ | y
          · rfl
          · have := (parentOf_eq_some.mp h).1
            rw [hroot] at this
            exact absurd (Finset.subset_univ _) this.2
      below_root := fun x => (above_iff hF).mpr (by rw [hroot]; exact Finset.subset_univ _)
      leaf_injective := fun v v' h => by
        have := hleaf v
        rw [h, hleaf v'] at this
        exact (Finset.singleton_injective this).symm
      leaf_iff := fun x => by
        constructor
        · rintro ⟨v, rfl⟩ y hy
          have := (parentOf_eq_some.mp hy).1
          rw [hleaf, Finset.ssubset_singleton_iff] at this
          exact (hF.nonempty _ (setOf_mem y)).ne_empty this
        · intro h
          by_contra hne
          obtain ⟨y, hy⟩ := exists_child hF (x := x) fun v hv =>
            hne ⟨v, setOf_injective ((hleaf v).trans hv.symm)⟩
          exact h y (parentOf_eq_some.mpr hy) }
  have hleaves : ∀ x : Fin F.card, T.leaves x = setOf F x := by
    intro x
    ext v
    rw [Lemma8_23.mem_leaves]
    refine (above_iff hF).trans ?_
    change setOf F (leaf v) ⊆ _ ↔ _
    rw [hleaf, Finset.singleton_subset_iff]
  refine ⟨T, fun x => (hleaves x).symm ▸ setOf_mem x, fun C hC => ?_⟩
  obtain ⟨x, hx⟩ := exists_setOf hC
  exact ⟨x, (hleaves x).trans hx, fun y hy =>
    setOf_injective (((hleaves y).symm.trans hy).trans hx.symm)⟩

end Construction

end Lemma8_3

end MinCostFlowRandomizedNearLinear
