module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_23
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_28
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_3.Laminar

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace Lemma8_3

open Lemma8_19_transitions Lemma8_23

/-- When `𝒫_i` has one block, the groups of `ℱ_i` are the leaf sets of a tree. -/
theorem groups_isLaminar {P : ℕ → Setoid V} {i : ℕ} (hbot : P 1 = ⊥) (hi : 1 ≤ i) (htop : P i = ⊤)
    {F : Finset (Finset V)} (hF : ∀ C, C ∈ F ↔ ∃ j v, 1 ≤ j ∧ j ≤ i ∧ C = group P i j v) [Nonempty V] :
    IsLaminar F where
  nonempty C hC := by
    obtain ⟨j, v, _, _, rfl⟩ := (hF C).mp hC
    exact ⟨v, Lemma8_23.self_mem_group P i j v⟩
  univ_mem := by
    obtain ⟨v⟩ := ‹Nonempty V›
    refine (hF _).mpr ⟨i, v, hi, le_rfl, (Finset.eq_univ_iff_forall.mpr fun u => ?_).symm⟩
    refine (Lemma8_23.mem_group P i).mpr fun l h1 h2 => ?_
    rw [le_antisymm h2 h1, htop]
    trivial
  singleton_mem v := (hF _).mpr ⟨1, v, le_rfl, hi, (group_one P i hbot hi v).symm⟩
  nested C hC C' hC' v hv hv' := by
    obtain ⟨j, u, _, _, rfl⟩ := (hF C).mp hC
    obtain ⟨j', u', _, _, rfl⟩ := (hF C').mp hC'
    rw [← Lemma8_23.group_eq_of_mem P i hv, ← Lemma8_23.group_eq_of_mem P i hv']
    rcases Nat.le_total j j' with h | h
    · exact .inl (Lemma8_23.group_mono P i h v)
    · exact .inr (Lemma8_23.group_mono P i h v)

section Output

variable {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H)

include hH h𝓡

/-- "The algorithm stops with a partition `𝒫_i` with one block, where `i ≤ κ₀`. After suppression the
forest `ℱ_i` is a cut tree." -/
theorem exists_output : ∃ T, 𝓡.IsOutput o T := by
  classical
  have h : ∃ i, 1 ≤ i ∧ 𝓡.partsOf o i i = ⊤ := ⟨H.κ₀, κ₀_pos hH, lemma_8_19_transitions hH h𝓡 o⟩
  obtain ⟨hi, htop⟩ := Nat.find_spec h
  have hmin : ∀ j, 1 ≤ j → j < Nat.find h → 𝓡.partsOf o j j ≠ ⊤ := fun j h1 h2 h3 =>
    Nat.find_min h h2 ⟨h1, h3⟩
  set i := Nat.find h
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := hH.two_le; omega)
  let F : Finset (Finset V) := (Finset.Icc 1 i).biUnion fun j => groupsAt (𝓡.partsOf o i) i j
  have hF : ∀ C, C ∈ F ↔ ∃ j v, 1 ≤ j ∧ j ≤ i ∧ C = group (𝓡.partsOf o i) i j v := by
    intro C
    simp only [F, Finset.mem_biUnion, Finset.mem_Icc, Lemma8_23.mem_groupsAt]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, v, rfl⟩
      exact ⟨j, v, h1, h2, rfl⟩
    · rintro ⟨j, v, h1, h2, rfl⟩
      exact ⟨j, ⟨h1, h2⟩, v, rfl⟩
  obtain ⟨T, hT, hT'⟩ := exists_tree (groups_isLaminar (parts_one o.value hi) hi htop hF)
  refine ⟨T, i, hi, htop, fun j h1 h2 => ?_, fun x => (hF _).mp (hT x), fun j v h1 h2 =>
    hT' _ ((hF _).mpr ⟨j, v, h1, h2, rfl⟩)⟩
  rw [partsOf_eq o h1 h2.le]
  exact hmin j h1 h2

omit hH h𝓡 in
/-- "After suppression every node with children has at least two." -/
theorem isBranching {P : ℕ → Setoid V} {i : ℕ} {T : CutTree V} (hT : IsSuppressed P i T) :
    T.IsBranching := by
  classical
  rintro x ⟨x', hx'⟩
  -- Some leaf `v` is below `x` and not below the child `x'`. So `x` has another child above `v`.
  have hne : T.leaves x ≠ T.leaves x' := fun h =>
    parent_ne_self T (hx'.trans (congrArg some (leaves_injective hT h)))
  obtain ⟨v, hv, hv'⟩ := Finset.exists_of_ssubset
    ((leaves_mono T (isAbove_parent T hx')).ssubset_of_ne hne.symm)
  rcases Relation.ReflTransGen.cases_tail ((mem_leaves T).mp hv) with h | ⟨c, hc, hcx⟩
  · exact absurd hx' ((T.leaf_iff x).mp ⟨v, h.symm⟩ x')
  · refine Finset.one_lt_card.mpr ⟨x', by simpa using hx', c, by simpa using hcx, ?_⟩
    rintro rfl
    exact hv' ((mem_leaves T).mpr hc)

omit hH h𝓡 in
/-- "Every leaf has at most one node per level above it, including itself." -/
theorem depth_le {P : ℕ → Setoid V} {i : ℕ} {T : CutTree V} (hT : IsSuppressed P i T) (v : V) :
    T.depth v ≤ i := by
  classical
  have hcard : (Finset.Icc 1 i).card = i := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [CutTree.depth, ← hcard]
  refine Finset.card_le_card_of_injOn (level hT) (fun x _ => ?_) fun x hx y hy hxy => ?_
  · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(level_spec hT x).1, (level_spec hT x).2.1⟩)
  · have h1 := (mem_leaves T).mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
    have h2 := (mem_leaves T).mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
    refine leaves_injective hT ?_
    rw [leaves_eq_level hT h1, leaves_eq_level hT h2, hxy]

end Output

end Lemma8_3

section Results

variable {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H)

include hH h𝓡

variable (z : V → ℝ) {i : ℕ} (hi : 1 ≤ i)

include hi

omit o z hi in
/-- **Lemma 8.3** (Linear extension), without its running time. For `m = K`, the output of Algorithm 6 is
for every outcome a cut tree in which every node with children has at least two of them and every
leaf has at most `κ₀` nonroot nodes above it, including itself. For every outcome there is an extension
rule `ℰ`, such that `E |ℰ z|_𝒯 ≤ Q₀ |z|_H` for every fixed `z`. -/
theorem lemma_8_3 (hm : H.m = H.K) :
    (∀ o, ∃ T, 𝓡.IsOutput o T) ∧
    ∀ T : Outcome H → CutTree V, (∀ o, 𝓡.IsOutput o (T o)) →
      (∀ o, (T o).IsBranching ∧ ∀ v, (T o).depth v ≤ H.κ₀) ∧
      ∃ f : ∀ o, (V → ℝ) →ₗ[ℝ] ((T o).Node → ℝ), (∀ o, (T o).IsExtensionRule (f o)) ∧
        ∀ z, average (fun o => (T o).variation H (f o z)) ≤ H.Q₀ * H.variation z := by
  refine ⟨Lemma8_3.exists_output hH h𝓡, fun T hT => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨i, _, _, hmin, hleaves, hunique⟩ := hT o
    have hS : Lemma8_23.IsSuppressed (𝓡.partsOf o i) i (T o) := ⟨hleaves, hunique⟩
    exact ⟨Lemma8_3.isBranching hS, fun v =>
      (Lemma8_3.depth_le hS v).trans (Lemma8_23.index_le hH h𝓡 o hmin)⟩
  · -- "The extension rule is the one of Lemma 8.23."
    choose f hf hf' using fun o => lemma_8_23 hH h𝓡 o (hT o)
    exact ⟨f, hf, fun z => (Lemma8_17.average_mono fun o => hf' o z).trans
      (lemma_8_28 hH h𝓡 z (Lemma8_23.κ₀_pos hH) hm le_rfl)⟩

end Results

end MinCostFlowRandomizedNearLinear
