module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import MinCostFlowRandomizedNearLinear.Paper.Section8Defs

/-!
# The nodes of a split network (for Lemma 8.7)

The nodes of a copy form a laminar family. We show that every node that is not a top has a parent, that
the children of a node partition it, and that there are at most `2 n` nodes.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace SplitData

variable (S : SplitData V)

open scoped Classical in
/-- The node at level `j` that contains `v`. -/
noncomputable def cls (j : ℕ) (v : V) : Finset V :=
  group S.P S.i j v ∩ block S.cand v

theorem mem_cls {j : ℕ} {v v' : V} :
    v' ∈ S.cls j v ↔ (∀ l, j ≤ l → l ≤ S.i → S.P l v v') ∧ S.cand v v' := by
  simp [cls, group, block]

theorem self_mem_cls (j : ℕ) (v : V) : v ∈ S.cls j v :=
  S.mem_cls.2 ⟨fun l _ _ => (S.P l).refl v, S.cand.refl v⟩

theorem cls_eq_of_mem {j : ℕ} {v v' : V} (h : v' ∈ S.cls j v) : S.cls j v' = S.cls j v := by
  obtain ⟨h1, h2⟩ := S.mem_cls.1 h
  ext x
  rw [mem_cls, mem_cls]
  exact ⟨fun hx => ⟨fun l hl hl' => (S.P l).trans (h1 l hl hl') (hx.1 l hl hl'),
      S.cand.trans h2 hx.2⟩,
    fun hx => ⟨fun l hl hl' => (S.P l).trans ((S.P l).symm (h1 l hl hl')) (hx.1 l hl hl'),
      S.cand.trans (S.cand.symm h2) hx.2⟩⟩

theorem cls_mono {j j' : ℕ} (h : j ≤ j') (v : V) : S.cls j v ⊆ S.cls j' v := fun x hx => by
  rw [mem_cls] at *
  exact ⟨fun l hl hl' => hx.1 l (h.trans hl) hl', hx.2⟩

theorem mem_nodes_iff_cls {C : Finset V} :
    C ∈ S.nodes ↔ ∃ j, (1 ≤ j ∧ j ≤ S.i) ∧ ∃ v, S.cls j v = C := by
  simp [nodes, cls]

theorem cls_mem_nodes {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ S.i) (v : V) : S.cls j v ∈ S.nodes :=
  S.mem_nodes_iff_cls.2 ⟨j, ⟨h1, h2⟩, v, rfl⟩

variable {S}

theorem nodes_nonempty {C : Finset V} (h : C ∈ S.nodes) : C.Nonempty := by
  obtain ⟨j, -, v, rfl⟩ := S.mem_nodes_iff_cls.1 h
  exact ⟨v, S.self_mem_cls j v⟩

/-- A node that contains `v` is the node of `v` at some level. -/
theorem exists_eq_cls {C : Finset V} (h : C ∈ S.nodes) {v : V} (hv : v ∈ C) :
    ∃ j, (1 ≤ j ∧ j ≤ S.i) ∧ C = S.cls j v := by
  obtain ⟨j, hj, v', rfl⟩ := S.mem_nodes_iff_cls.1 h
  exact ⟨j, hj, (S.cls_eq_of_mem hv).symm⟩

/-- Two nodes that share a vertex are nested. -/
theorem nested {C C' : Finset V} (h : C ∈ S.nodes) (h' : C' ∈ S.nodes) {v : V} (hv : v ∈ C)
    (hv' : v ∈ C') : C ⊆ C' ∨ C' ⊆ C := by
  obtain ⟨j, -, rfl⟩ := exists_eq_cls h hv
  obtain ⟨j', -, rfl⟩ := exists_eq_cls h' hv'
  rcases le_total j j' with hj | hj
  · exact .inl (S.cls_mono hj v)
  · exact .inr (S.cls_mono hj v)

theorem subset_top {C : Finset V} (h : C ∈ S.nodes) {v : V} (hv : v ∈ C) :
    C ⊆ S.cls S.i v := by
  obtain ⟨j, hj, rfl⟩ := exists_eq_cls h hv
  exact S.cls_mono hj.2 v

/-- A node without a parent is a top. -/
theorem eq_top_of_no_parent {C : Finset V} (h : C ∈ S.nodes) (hp : ¬∃ C', S.IsParent C' C)
    {v : V} (hv : v ∈ C) : C = S.cls S.i v := by
  classical
  by_contra hne
  obtain ⟨j, hj, -⟩ := exists_eq_cls h hv
  have htop : S.cls S.i v ∈ S.nodes.filter fun D => C ⊂ D :=
    Finset.mem_filter.2 ⟨S.cls_mem_nodes (hj.1.trans hj.2) le_rfl v,
      (subset_top h hv).ssubset_of_ne hne⟩
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image _ Finset.card ⟨_, htop⟩
  obtain ⟨hD1, hD2⟩ := Finset.mem_filter.1 hD
  refine hp ⟨D, h, hD1, hD2, fun D' hD' hCD' => ?_⟩
  rcases nested hD1 hD' (hD2.1 hv) (hCD'.1 hv) with h1 | h1
  · exact h1
  · rw [Finset.eq_of_subset_of_card_le h1 (hmin D' (Finset.mem_filter.2 ⟨hD', hCD'⟩))]

/-- Every vertex of a node with more than one vertex is in exactly one child of the node. -/
theorem existsUnique_child {C : Finset V} (h : C ∈ S.nodes) (hs : ∀ v, {v} ∈ S.nodes) {v : V}
    (hv : v ∈ C) (hC : C ≠ {v}) : ∃! C', S.IsParent C C' ∧ v ∈ C' := by
  classical
  have hmem : ({v} : Finset V) ∈ S.nodes.filter fun D => v ∈ D ∧ D ⊂ C :=
    Finset.mem_filter.2 ⟨hs v, Finset.mem_singleton_self v,
      (Finset.singleton_subset_iff.2 hv).ssubset_of_ne hC.symm⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨_, hmem⟩
  obtain ⟨hD1, hD2, hD3⟩ := Finset.mem_filter.1 hD
  refine ⟨D, ⟨⟨hD1, h, hD3, fun D' hD' hDD' => ?_⟩, hD2⟩, ?_⟩
  · rcases nested h hD' hv (hDD'.1 hD2) with h1 | h1
    · exact h1
    · by_contra h2
      have h3 := hmax D' (Finset.mem_filter.2 ⟨hD', hDD'.1 hD2, h1, h2⟩)
      exact absurd (Finset.card_lt_card hDD') (by omega)
  · rintro D' ⟨⟨h1, -, h2, h3⟩, h4⟩
    rcases nested h1 hD1 h4 hD2 with h5 | h5
    · by_contra hne
      exact hD3.2 (h3 D hD1 (h5.ssubset_of_ne hne))
    · by_contra hne
      have h6 := hmax D' (Finset.mem_filter.2 ⟨h1, h4, h2⟩)
      exact absurd (Finset.card_lt_card (h5.ssubset_of_ne (Ne.symm hne))) (by omega)

open scoped Classical in
/-- A sum over a node with more than one vertex is the sum over its children. -/
theorem sum_children {C : Finset V} (h : C ∈ S.nodes) (hs : ∀ v, {v} ∈ S.nodes)
    (hC : ∀ v, C ≠ {v}) (g : V → ℝ) :
    ∑ C' ∈ S.nodes with S.IsParent C C', ∑ v ∈ C', g v = ∑ v ∈ C, g v := by
  have e : C = (S.nodes.filter fun C' => S.IsParent C C').biUnion id := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, id]
    constructor
    · intro hv
      obtain ⟨C', h1, -⟩ := existsUnique_child h hs hv (hC v)
      exact ⟨C', ⟨h1.1.1, h1.1⟩, h1.2⟩
    · rintro ⟨C', ⟨-, h1⟩, h2⟩
      exact h1.2.2.1.1 h2
  conv_rhs => rw [e]
  rw [Finset.sum_biUnion]
  · rfl
  · intro C1 h1 C2 h2 hne
    refine Finset.disjoint_left.2 fun v hv1 hv2 => hne ?_
    have h1 := (Finset.mem_filter.1 h1).2
    have h2 := (Finset.mem_filter.1 h2).2
    exact (existsUnique_child h hs (h1.2.2.1.1 hv1) (hC v)).unique ⟨h1, hv1⟩ ⟨h2, hv2⟩

variable (S)

open scoped Classical in
/-- Every vertex is in at most one node per level. -/
theorem card_nodes_mem_le (v : V) : (S.nodes.filter fun C => v ∈ C).card ≤ S.i := by
  have h : (S.nodes.filter fun C => v ∈ C) ⊆ (Finset.Icc 1 S.i).image fun j => S.cls j v := by
    intro C hC
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hC
    obtain ⟨j, hj, rfl⟩ := exists_eq_cls h1 h2
    exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 hj, rfl⟩
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  simp

open scoped Classical in
/-- The nodes of one level. -/
noncomputable def level (j : ℕ) : Finset (Finset V) :=
  Finset.univ.image (S.cls j)

open scoped Classical in
/-- From one level to the next, every new node has at least two children. So the number of new nodes
is at most the drop in the number of nodes. -/
theorem card_level_succ (j : ℕ) :
    (S.level (j + 1) \ S.level j).card + (S.level (j + 1)).card ≤ (S.level j).card := by
  -- the node at level `j + 1` above a node at level `j`
  let f : Finset V → Finset V := fun D => D.biUnion (S.cls (j + 1))
  have hf : ∀ v, f (S.cls j v) = S.cls (j + 1) v := fun v => by
    ext x
    simp only [f, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, hy, hx⟩
      rwa [S.cls_eq_of_mem (S.cls_mono (Nat.le_succ j) v hy)] at hx
    · exact fun hx => ⟨v, S.self_mem_cls j v, hx⟩
  have hmaps : ∀ D ∈ S.level j, f D ∈ S.level (j + 1) := fun D hD => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hD
    rw [hf]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← Finset.filter_notMem_eq_sdiff,
    Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun C hC => ?_
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hC
  have hv : S.cls j v ∈ (S.level j).filter fun D => f D = S.cls (j + 1) v :=
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), hf v⟩
  split_ifs with hnew
  · exact Finset.card_pos.2 ⟨_, hv⟩
  · -- a new node contains a vertex outside of the node of `v` at level `j`
    have hne : S.cls j v ≠ S.cls (j + 1) v := fun h =>
      hnew (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))
    obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset
      ((S.cls_mono (Nat.le_succ j) v).ssubset_of_ne hne)
    have hx2 : S.cls j x ∈ (S.level j).filter fun D => f D = S.cls (j + 1) v :=
      Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), by
        rw [hf, S.cls_eq_of_mem hx]⟩
    exact Finset.one_lt_card.2 ⟨_, hv, _, hx2, fun h => hx' (h ▸ S.self_mem_cls j x)⟩

open scoped Classical in
/-- There are at most `2 n` nodes. -/
theorem card_nodes_le : S.nodes.card ≤ 2 * Fintype.card V := by
  have h : ∀ j, ((Finset.Icc 1 (j + 1)).biUnion S.level).card + (S.level (j + 1)).card ≤
      2 * Fintype.card V := by
    intro j
    induction j with
    | zero =>
      have : (S.level 1).card ≤ Fintype.card V := Finset.card_image_le
      simp only [zero_add, Finset.Icc_self, Finset.singleton_biUnion]
      omega
    | succ j ih =>
      have h1 := S.card_level_succ (j + 1)
      have h2 : (Finset.Icc 1 (j + 1 + 1)).biUnion S.level ⊆
          (Finset.Icc 1 (j + 1)).biUnion S.level ∪ (S.level (j + 1 + 1) \ S.level (j + 1)) := by
        intro C hC
        obtain ⟨k, hk, hC⟩ := Finset.mem_biUnion.1 hC
        rw [Finset.mem_Icc] at hk
        by_cases hk' : k ≤ j + 1
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_Icc.2 ⟨hk.1, hk'⟩, hC⟩)
        · obtain rfl : k = j + 1 + 1 := by omega
          by_cases hC' : C ∈ S.level (j + 1)
          · exact Finset.mem_union_left _
              (Finset.mem_biUnion.2 ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, hC'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hC, hC'⟩)
      have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
      omega
  have e : S.nodes = (Finset.Icc 1 S.i).biUnion S.level := rfl
  rw [e]
  rcases Nat.eq_zero_or_pos S.i with h0 | h0
  · simp [h0]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have := h j
    rw [hj]
    exact (Nat.le_add_right _ _).trans this

variable {S}

/-- The single vertices are nodes. -/
theorem singleton_mem_split_nodes {H : CutGraph V E} (hS : S.IsValid H) (v : V) : {v} ∈ S.nodes := by
  have h : S.cls 1 v = {v} := by
    ext x
    rw [mem_cls, Finset.mem_singleton]
    constructor
    · intro hx
      have := hx.1 1 le_rfl hS.i_range.1
      rw [hS.bot] at this
      exact this.symm
    · rintro rfl
      exact ⟨fun l _ _ => (S.P l).refl _, S.cand.refl _⟩
  exact h ▸ S.cls_mem_nodes le_rfl hS.i_range.1 v

end SplitData

end MinCostFlowRandomizedNearLinear
