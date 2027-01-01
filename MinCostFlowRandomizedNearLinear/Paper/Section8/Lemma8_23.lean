module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_19_transitions
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_23.Prices
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_23.Tree

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace Lemma8_23

/-- The family of leaf sets of `T` is the family of groups of `ℱ_i`, without repetition: `T` is `ℱ_i` after
suppression. -/
structure IsSuppressed (P : ℕ → Setoid V) (i : ℕ) (T : CutTree V) : Prop where
  /-- Every leaf set is a group. -/
  leaves_eq : ∀ x, ∃ j v, 1 ≤ j ∧ j ≤ i ∧ T.leaves x = group P i j v
  /-- Every group belongs to exactly one node. -/
  unique : ∀ j v, 1 ≤ j → j ≤ i → ∃! x, T.leaves x = group P i j v

section Suppressed

variable {P : ℕ → Setoid V} {i : ℕ} {T : CutTree V} (hT : IsSuppressed P i T)

include hT

theorem leaves_injective : Function.Injective T.leaves := by
  intro x y h
  obtain ⟨j, v, h1, h2, h3⟩ := hT.leaves_eq x
  exact (hT.unique j v h1 h2).unique h3 (h ▸ h3)

theorem exists_level (x : T.Node) : ∃ j, 1 ≤ j ∧ j ≤ i ∧ ∃ v, T.leaves x = group P i j v := by
  obtain ⟨j, v, h1, h2, h3⟩ := hT.leaves_eq x
  exact ⟨j, h1, h2, v, h3⟩

open scoped Classical in
/-- The level of the node of `ℱ_i` that remains after suppression: the lowest level at which the leaf set
is a group. -/
noncomputable def level (x : T.Node) : ℕ :=
  Nat.find (exists_level hT x)

theorem level_spec (x : T.Node) : 1 ≤ level hT x ∧ level hT x ≤ i ∧
    ∃ v, T.leaves x = group P i (level hT x) v := by
  classical
  exact Nat.find_spec (exists_level hT x)

theorem level_le {x : T.Node} {j : ℕ} {v : V} (h1 : 1 ≤ j) (h2 : j ≤ i)
    (h : T.leaves x = group P i j v) : level hT x ≤ j := by
  classical
  exact Nat.find_min' (exists_level hT x) ⟨h1, h2, v, h⟩

theorem leaves_eq_level {x : T.Node} {v : V} (hv : v ∈ T.leaves x) :
    T.leaves x = group P i (level hT x) v := by
  obtain ⟨u, hu⟩ := (level_spec hT x).2.2
  rw [hu] at hv ⊢
  exact (Lemma8_23.group_eq_of_mem P i hv).symm

/-- The nodes of `ℱ_i` between a remaining node and its remaining parent have the leaf set of the lower
one. -/
theorem group_between {x x' : T.Node} (hx : T.parent x = some x') {v : V} (hv : v ∈ T.leaves x) :
    level hT x < level hT x' ∧
      ∀ l, level hT x ≤ l → l < level hT x' → group P i l v = T.leaves x := by
  have hv' := leaves_mono T (isAbove_parent T hx) hv
  have hsub := leaves_mono T (isAbove_parent T hx)
  have hne : T.leaves x ≠ T.leaves x' := fun h =>
    parent_ne_self T (hx.trans (congrArg some (leaves_injective hT h).symm))
  have hgx := leaves_eq_level hT hv
  have hgx' := leaves_eq_level hT hv'
  have hlt : level hT x < level hT x' := by
    by_contra h
    refine hne (hsub.antisymm ?_)
    rw [hgx, hgx']
    exact Lemma8_23.group_mono P i (not_lt.mp h) v
  refine ⟨hlt, fun l h1 h2 => ?_⟩
  have hl1 : 1 ≤ l := (level_spec hT x).1.trans h1
  have hl2 : l ≤ i := h2.le.trans (level_spec hT x').2.1
  obtain ⟨y, hy, _⟩ := hT.unique l v hl1 hl2
  have hvy : v ∈ T.leaves y := by
    rw [hy]
    exact Lemma8_23.self_mem_group P i l v
  have hxy : T.leaves x ⊆ T.leaves y := by
    rw [hy, hgx]
    exact Lemma8_23.group_mono P i h1 v
  have hyx' : T.leaves y ⊆ T.leaves x' := by
    rw [hy, hgx']
    exact Lemma8_23.group_mono P i h2.le v
  rw [← hy]
  rcases isAbove_total T ((mem_leaves T).mp hv) ((mem_leaves T).mp hvy) with h | h
  · rcases eq_or_isAbove_parent T hx h with rfl | h
    · rfl
    · have h3 : T.leaves x' = group P i l v := by
        rw [← hy]
        exact (leaves_mono T h).antisymm hyx'
      exact absurd (level_le hT hl1 hl2 h3) (not_le.mpr h2)
  · exact (leaves_mono T h).antisymm hxy

/-- "In `ℱ_i` the links above the two nodes have equal weight. So by the triangle inequality suppression
does not increase the variation of any prices." -/
theorem variation_le (H : CutGraph V E) (z : ℕ → Finset V → ℝ) :
    T.variation H (fun x => z (level hT x) (T.leaves x)) ≤ forestVariation H P i z := by
  classical
  have hterm : ∀ x : T.Node, ((T.parent x).elim 0 fun x' => (H.cut (T.leaves x) : ℝ) *
      |z (level hT x) (T.leaves x) - z (level hT x') (T.leaves x')|) ≤
      ∑ l ∈ Finset.Ico 1 i,
        if T.leaves x ∈ groupsAt P i l then linkTerm P i H z l (T.leaves x) else 0 := by
    intro x
    have hnonneg : ∀ l, 0 ≤ if T.leaves x ∈ groupsAt P i l then linkTerm P i H z l (T.leaves x)
        else 0 := fun l => by
      split_ifs
      · exact linkTerm_nonneg P i H z l _
      · exact le_rfl
    rcases hp : T.parent x with _ | x'
    · exact Finset.sum_nonneg fun l _ => hnonneg l
    · simp only [Option.elim]
      obtain ⟨v, hv⟩ : (T.leaves x).Nonempty := by
        obtain ⟨u, hu⟩ := (level_spec hT x).2.2
        exact ⟨u, hu ▸ Lemma8_23.self_mem_group P i _ u⟩
      have hv' := leaves_mono T (isAbove_parent T hp) hv
      obtain ⟨hlt, hbetween⟩ := group_between hT hp hv
      let g : ℕ → ℝ := fun l => z l (group P i l v)
      have htri : |z (level hT x) (T.leaves x) - z (level hT x') (T.leaves x')| ≤
          ∑ l ∈ Finset.Ico (level hT x) (level hT x'), |g l - g (l + 1)| := by
        have h1 : z (level hT x) (T.leaves x) = g (level hT x) := by
          simp only [g, ← leaves_eq_level hT hv]
        have h2 : z (level hT x') (T.leaves x') = g (level hT x') := by
          simp only [g, ← leaves_eq_level hT hv']
        rw [h1, h2, abs_sub_comm, ← Finset.sum_Ico_sub g hlt.le]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_sub_comm]
      calc _ ≤ (H.cut (T.leaves x) : ℝ) *
            ∑ l ∈ Finset.Ico (level hT x) (level hT x'), |g l - g (l + 1)| :=
            mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)
        _ = ∑ l ∈ Finset.Ico (level hT x) (level hT x'),
            if T.leaves x ∈ groupsAt P i l then linkTerm P i H z l (T.leaves x) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l hl => ?_
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hl
            rw [← hbetween l h1 h2, ite_eq_left (Lemma8_23.group_mem_groupsAt P i l v), linkTerm_group]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico (level_spec hT x).1 (level_spec hT x').2.1)
            fun l _ _ => hnonneg l
  calc T.variation H (fun x => z (level hT x) (T.leaves x))
      ≤ ∑ x : T.Node, ∑ l ∈ Finset.Ico 1 i,
        if T.leaves x ∈ groupsAt P i l then linkTerm P i H z l (T.leaves x) else 0 :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = ∑ l ∈ Finset.Ico 1 i, ∑ x : T.Node,
        if T.leaves x ∈ groupsAt P i l then linkTerm P i H z l (T.leaves x) else 0 := Finset.sum_comm
    _ ≤ _ := by
        rw [forestVariation_eq]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [← Finset.sum_filter,
          ← Finset.sum_image (f := linkTerm P i H z l) (leaves_injective hT).injOn]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC => ?_) fun C _ _ =>
          linkTerm_nonneg P i H z l C
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
        exact (Finset.mem_filter.mp hx).2

end Suppressed

section Stop

variable {H : CutGraph V E} (hH : H.IsValid)

include hH

theorem κ₀_pos : 1 ≤ H.κ₀ :=
  Nat.clog_pos (by norm_num) (by
    have := hH.two_le
    have : 2 ≤ H.size := this.trans (Nat.le_add_right _ _)
    omega)

/-- The algorithm stops with a partition `𝒫_i`, where `i ≤ κ₀`. -/
theorem index_le {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H) {i : ℕ}
    (hmin : ∀ j, 1 ≤ j → j < i → 𝓡.partsOf o i j ≠ ⊤) : i ≤ H.κ₀ := by
  by_contra h
  refine hmin H.κ₀ (κ₀_pos hH) (not_le.mp h) ?_
  rw [partsOf_eq o (κ₀_pos hH) (not_le.mp h).le]
  exact lemma_8_19_transitions hH h𝓡 o

end Stop

end Lemma8_23

section Results

variable {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H)

include hH h𝓡

/-- **Lemma 8.23.** For every outcome, the output of Algorithm 6 has an extension rule `ℰ` with
`|ℰ z|_𝒯 ≤ 𝒞_{κ₀}` for every `z`. -/
theorem lemma_8_23 {T : CutTree V} (hT : 𝓡.IsOutput o T) :
    ∃ f : (V → ℝ) →ₗ[ℝ] (T.Node → ℝ), T.IsExtensionRule f ∧
      ∀ z, T.variation H (f z) ≤ 𝓡.variationAt o z H.κ₀ := by
  obtain ⟨i, hi, htop, hmin, hleaves, hunique⟩ := hT
  have hS : Lemma8_23.IsSuppressed (𝓡.partsOf o i) i T := ⟨hleaves, hunique⟩
  have hiκ := Lemma8_23.index_le hH h𝓡 o hmin
  refine ⟨{ toFun := fun z x => 𝓡.zhat o z (Lemma8_23.level hS x) (T.leaves x)
            map_add' := fun x y => ?_
            map_smul' := fun a x => ?_ }, fun z v => ?_, fun z => ?_⟩
  · funext u
    have := Lemma8_23.f_linear (𝓡 := 𝓡) o (Lemma8_23.level hS u) 1 1 x y (𝓡.first (T.leaves u))
    simp only [one_mul] at this
    exact this
  · funext u
    have := Lemma8_23.f_linear (𝓡 := 𝓡) o (Lemma8_23.level hS u) a 0 x x (𝓡.first (T.leaves u))
    simp only [zero_mul, add_zero] at this
    exact this
  · -- A leaf is the group of its vertex at level `1`.
    have hbot : 𝓡.partsOf o i 1 = ⊥ := Lemma8_19_transitions.parts_one o.value hi
    have hleaf : T.leaves (T.leaf v) = group (𝓡.partsOf o i) i 1 v := by
      rw [Lemma8_23.leaves_leaf, Lemma8_23.group_one _ _ hbot hi]
    have hlevel : Lemma8_23.level hS (T.leaf v) = 1 :=
      le_antisymm (Lemma8_23.level_le hS le_rfl hi hleaf) (Lemma8_23.level_spec hS _).1
    change 𝓡.zhat o z (Lemma8_23.level hS (T.leaf v)) (T.leaves (T.leaf v)) = z v
    rw [hlevel, hleaf, Lemma8_23.zhat_group o z h𝓡 le_rfl hi]
    rfl
  · -- "Their variation is at most `𝒞_i`", and `𝒞_{κ₀} = 𝒞_i`.
    rw [Lemma8_23.variationAt_eq_of_top o z h𝓡 hi hiκ htop]
    exact Lemma8_23.variation_le hS H (𝓡.zhat o z)

end Results

end MinCostFlowRandomizedNearLinear
