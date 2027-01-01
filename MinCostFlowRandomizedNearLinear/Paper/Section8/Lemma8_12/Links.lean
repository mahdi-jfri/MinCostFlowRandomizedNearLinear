module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_9.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# The links of the copies

The common part of Lemmas 8.12 and 8.18. If the copies of the link above every group `C` have total
capacity at most `c w(∂C) / R`, then the links of a split network contribute at most `c / R` times the
variation in the forest (`networkVariation_le`).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

open scoped Classical

/-! ## Groups -/

section Groups

variable {H : CutGraph V E} {P : ℕ → Setoid V} {i j : ℕ}

theorem mem_group {v v' : V} : v' ∈ group P i j v ↔ ∀ l, j ≤ l → l ≤ i → P l v v' := by
  simp [group]

theorem self_mem_group (v : V) : v ∈ group P i j v :=
  mem_group.2 fun l _ _ => (P l).refl v

theorem group_eq_of_mem {v v' : V} (h : v' ∈ group P i j v) : group P i j v' = group P i j v := by
  rw [mem_group] at h
  ext x
  rw [mem_group, mem_group]
  exact ⟨fun hx l h1 h2 => (P l).trans (h l h1 h2) (hx l h1 h2),
    fun hx l h1 h2 => (P l).trans ((P l).symm (h l h1 h2)) (hx l h1 h2)⟩

theorem group_mono {j' : ℕ} (h : j ≤ j') (v : V) : group P i j v ⊆ group P i j' v := by
  intro x hx
  rw [mem_group] at hx ⊢
  exact fun l h1 h2 => hx l (h.trans h1) h2

theorem group_mem_groupsAt (v : V) : group P i j v ∈ groupsAt P i j :=
  Finset.mem_image_of_mem _ (Finset.mem_univ v)

theorem mem_groupsAt {C : Finset V} : C ∈ groupsAt P i j ↔ ∃ v, group P i j v = C := by
  simp [groupsAt]

/-- The group of level `j + 1` above the group of `v` of level `j`, as in `forestVariation`. -/
theorem parentGroup (v : V) :
    (Finset.univ.filter fun v' => ∃ x ∈ group P i j v, v' ∈ group P i (j + 1) x) =
      group P i (j + 1) v := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, hy⟩
    rwa [group_eq_of_mem (group_mono (Nat.le_succ j) v hx)] at hy
  · exact fun hy => ⟨v, self_mem_group v, hy⟩

theorem forestVariation_nonneg (z : ℕ → Finset V → ℝ) : 0 ≤ forestVariation H P i z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem priceSize_nonneg (z : ℕ → Finset V → ℝ) : 0 ≤ priceSize H P i z :=
  add_nonneg (H.variation_nonneg _) (div_nonneg (forestVariation_nonneg z) (Nat.cast_nonneg _))

/-- Equation (8.1): `d_i(C) ≤ w(∂C)` for a set `C` inside a block of `𝒫_i`. -/
theorem sum_crossing_le_cut (hH : H.IsValid) {Q : Setoid V} {C : Finset V}
    (hC : ∀ v ∈ C, ∀ v' ∈ C, Q v v') : ∑ v ∈ C, H.crossing Q v ≤ H.cut C := by
  have h := CutGraph.sum_crossing hH Q fun v => if v ∈ C then 1 else 0
  have h2 : ((∑ v ∈ C, H.crossing Q v : ℕ) : ℝ) ≤ (H.cut C : ℝ) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] at h
    push_cast
    rw [h, CutGraph.cut, CutGraph.weightOf_cast]
    refine Finset.sum_le_sum fun e _ => ?_
    have hw : (0 : ℝ) ≤ H.w e := Nat.cast_nonneg _
    by_cases h : H.graph.src e ∈ C ∧ H.graph.tgt e ∈ C
    · rw [ite_eq_right (not_not.2 (hC _ h.1 _ h.2))]
      split_ifs
      · exact le_rfl
      · exact hw
    · by_cases h1 : H.graph.src e ∈ C
      · have h2 : H.graph.tgt e ∉ C := fun h2 => h ⟨h1, h2⟩
        simp only [h1, h2, ite_true, ite_false, iff_false, not_true, not_false_iff, add_zero, mul_one]
        split_ifs
        · exact hw
        · exact le_rfl
      · by_cases h2 : H.graph.tgt e ∈ C
        · simp only [h1, h2, ite_true, ite_false, iff_true, not_false_iff, zero_add, mul_one]
          split_ifs
          · exact hw
          · exact le_rfl
        · simp [h1, h2]
  exact_mod_cast h2

theorem sum_crossing_group_le (hH : H.IsValid) (hj : j ≤ i) (v : V) :
    ∑ x ∈ group P i j v, H.crossing (P i) x ≤ H.cut (group P i j v) :=
  sum_crossing_le_cut hH fun _ hx _ hy =>
    (P i).trans ((P i).symm (mem_group.1 hx i hj le_rfl)) (mem_group.1 hy i hj le_rfl)

end Groups

/-! ## The nodes of the copies -/

namespace SplitData

variable {H : CutGraph V E} {S : SplitData V}

/-- The leaf set of the node at level `j` above `v` in the copy that contains `v`, before
suppression. -/
noncomputable def trace (S : SplitData V) (j : ℕ) (v : V) : Finset V :=
  group S.P S.i j v ∩ block S.cand v

/-- The leaf sets `C ∩ T` of the copies of a group `C`. -/
noncomputable def traces (S : SplitData V) (C : Finset V) : Finset (Finset V) :=
  C.image fun v => C ∩ block S.cand v

theorem mem_block {Q : Setoid V} {v v' : V} : v' ∈ block Q v ↔ Q v v' := by
  simp [block]

theorem self_mem_trace (j : ℕ) (v : V) : v ∈ S.trace j v :=
  Finset.mem_inter.2 ⟨self_mem_group v, mem_block.2 (S.cand.refl v)⟩

theorem trace_eq_of_mem {j : ℕ} {v v' : V} (h : v' ∈ S.trace j v) :
    S.trace j v' = S.trace j v := by
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h
  rw [mem_block] at h2
  unfold trace
  rw [group_eq_of_mem h1]
  congr 1
  ext x
  rw [mem_block, mem_block]
  exact ⟨fun hx => S.cand.trans h2 hx, fun hx => S.cand.trans (S.cand.symm h2) hx⟩

theorem trace_mono {j j' : ℕ} (h : j ≤ j') (v : V) : S.trace j v ⊆ S.trace j' v :=
  Finset.inter_subset_inter_right (group_mono h v)

theorem mem_nodes {C : Finset V} : C ∈ S.nodes ↔ ∃ j v, 1 ≤ j ∧ j ≤ S.i ∧ S.trace j v = C := by
  simp only [nodes, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and,
    trace]
  constructor
  · rintro ⟨j, h, v, h'⟩
    exact ⟨j, v, h.1, h.2, h'⟩
  · rintro ⟨j, v, h1, h2, h'⟩
    exact ⟨j, ⟨h1, h2⟩, v, h'⟩

/-- A node `C` gets the price of the group at the lowest level `a` whose trace is `C`. -/
theorem copyPrice_spec (z : ℕ → Finset V → ℝ) {C : Finset V} (hC : C ∈ S.nodes) {v : V}
    (hv : v ∈ C) : ∃ a, 1 ≤ a ∧ a ≤ S.i ∧ S.trace a v = C ∧
      S.copyPrice z C = z a (group S.P S.i a v) ∧ ∀ b, 1 ≤ b → b < a → S.trace b v ≠ C := by
  have h : ∃ j v, 1 ≤ j ∧ j ≤ S.i ∧ v ∈ C ∧ group S.P S.i j v ∩ block S.cand v = C := by
    obtain ⟨j, x, h1, h2, h3⟩ := mem_nodes.1 hC
    exact ⟨j, x, h1, h2, h3 ▸ self_mem_trace j x, h3⟩
  have hs := Classical.choose_spec (Nat.find_spec h)
  have hmem : v ∈ S.trace (Nat.find h) (Classical.choose (Nat.find_spec h)) := by
    unfold trace; rw [hs.2.2.2]; exact hv
  refine ⟨Nat.find h, hs.1, hs.2.1, (trace_eq_of_mem hmem).trans hs.2.2.2, ?_, ?_⟩
  · rw [copyPrice, dite_eq_left h, group_eq_of_mem (Finset.mem_inter.1 hmem).1]
  · intro b h1 h2 h3
    exact Nat.find_min h h2 ⟨v, h1, h2.le.trans hs.2.1, hv, h3⟩

/-- On single vertices the prices of the copies are the prices `z` on `V`. -/
theorem copyPrice_singleton (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i) (z : ℕ → Finset V → ℝ) (v : V) :
    S.copyPrice z {v} = atVertices S.P S.i z v := by
  obtain ⟨a, ha, _, _, hz, hmin⟩ :=
    copyPrice_spec z (singleton_mem_nodes h1 hi v) (Finset.mem_singleton_self v)
  have ht : S.trace 1 v = {v} := by
    unfold trace
    rw [group_one h1 hi]
    exact Finset.singleton_inter_of_mem (mem_block.2 (S.cand.refl v))
  have : a = 1 := by
    by_contra hne
    exact hmin 1 le_rfl (by omega) ht
  rw [hz, this, atVertices]

/-- "Suppression joins links with the same leaf set": the price difference over the link above a node
`C` is at most the sum of the differences over the links of `ℱ_i` whose trace is `C`. -/
theorem abs_copyPrice_sub_le (z : ℕ → Finset V → ℝ) {C C' : Finset V} (h : S.IsParent C' C) {v : V}
    (hv : v ∈ C) : |S.copyPrice z C - S.copyPrice z C'| ≤
      ∑ j ∈ Finset.Ico 1 S.i, if S.trace j v = C then
        |z j (group S.P S.i j v) - z (j + 1) (group S.P S.i (j + 1) v)| else 0 := by
  obtain ⟨hC, hC', hss, hleast⟩ := h
  obtain ⟨a, ha1, _, haC, hza, _⟩ := copyPrice_spec z hC hv
  obtain ⟨b, _, hbi, hbC, hzb, hmin⟩ := copyPrice_spec z hC' (hss.1 hv)
  have hab : a < b := by
    by_contra hle
    have := trace_mono (S := S) (not_lt.1 hle) v
    rw [haC, hbC] at this
    exact hss.2 this
  have htr : ∀ j ∈ Finset.Ico a b, S.trace j v = C := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    by_contra hne
    have hsub : C ⊂ S.trace j v :=
      Finset.ssubset_iff_subset_ne.2 ⟨haC ▸ trace_mono h1 v, Ne.symm hne⟩
    have h3 := hleast _ (mem_nodes.2 ⟨j, v, ha1.trans h1, h2.le.trans hbi, rfl⟩) hsub
    have h4 := trace_mono (S := S) h2.le v
    rw [hbC] at h4
    exact hmin j (ha1.trans h1) h2 (h4.antisymm h3)
  rw [hza, hzb, ← Real.dist_eq]
  refine (dist_le_Ico_sum_dist (fun j => z j (group S.P S.i j v)) hab.le).trans ?_
  calc ∑ j ∈ Finset.Ico a b, dist (z j (group S.P S.i j v)) (z (j + 1) (group S.P S.i (j + 1) v))
      = ∑ j ∈ Finset.Ico a b, if S.trace j v = C then
          |z j (group S.P S.i j v) - z (j + 1) (group S.P S.i (j + 1) v)| else 0 :=
        Finset.sum_congr rfl fun j hj => by rw [htr j hj, Real.dist_eq]; simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha1 hbi)
        fun j _ _ => by split_ifs <;> positivity

/-- The capacities of the copies of the link above `C`, before the division by `R`, sum to at most
`τ w(∂C) + ν(C)`: an edge of `H[T]` that leaves `C ∩ T` is an edge of `∂C`. -/
theorem sum_L_traces_le (C : Finset V) :
    ∑ D ∈ S.traces C, S.L H D ≤ S.τ * H.cut C + ∑ v ∈ C, S.ν v := by
  have hmem : ∀ D ∈ S.traces C, ∀ x, x ∈ D ↔ x ∈ C ∧ C ∩ block S.cand x = D := by
    intro D hD x
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hD
    simp only [Finset.mem_inter, mem_block]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      ext t
      simp only [Finset.mem_inter, mem_block]
      exact ⟨fun h => ⟨h.1, S.cand.trans h2 h.2⟩, fun h => ⟨h.1, S.cand.trans (S.cand.symm h2) h.2⟩⟩
    · rintro ⟨h1, h2⟩
      have : x ∈ C ∩ block S.cand x := Finset.mem_inter.2 ⟨h1, mem_block.2 (S.cand.refl x)⟩
      rw [h2] at this
      exact ⟨h1, mem_block.1 (Finset.mem_inter.1 this).2⟩
  unfold L
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (Nat.mul_le_mul_left _ ?_) (le_of_eq ?_)
  · unfold CutGraph.cut CutGraph.weightOf
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ => ?_
    calc _ ≤ ∑ D ∈ S.traces C, if D = C ∩ block S.cand (H.graph.src e) then
          (if ¬(H.graph.src e ∈ C ↔ H.graph.tgt e ∈ C) then H.w e else 0) else 0 := by
          refine Finset.sum_le_sum fun D hD => ?_
          by_cases h : S.cand (H.graph.src e) (H.graph.tgt e) ∧ ¬(H.graph.src e ∈ D ↔ H.graph.tgt e ∈ D)
          · obtain ⟨h1, h2⟩ := h
            have hb : C ∩ block S.cand (H.graph.src e) = C ∩ block S.cand (H.graph.tgt e) := by
              ext t
              simp only [Finset.mem_inter, mem_block]
              exact ⟨fun h => ⟨h.1, S.cand.trans (S.cand.symm h1) h.2⟩,
                fun h => ⟨h.1, S.cand.trans h1 h.2⟩⟩
            rw [hmem D hD, hmem D hD, ← hb] at h2
            have h3 : C ∩ block S.cand (H.graph.src e) = D := by
              by_contra h3; exact h2 (by simp [h3])
            have h4 : ¬(H.graph.src e ∈ C ↔ H.graph.tgt e ∈ C) := by simpa [h3] using h2
            rw [ite_eq_left h3.symm, ite_eq_left h4]
            split_ifs <;> simp
          · rw [ite_eq_right h]; exact Nat.zero_le _
      _ ≤ _ := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> simp
  · rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := S.traces C)
      (g := fun v => C ∩ block S.cand v) fun v hv => Finset.mem_image_of_mem _ hv]
    refine Finset.sum_congr rfl fun D hD => Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    rw [hmem D hD, Finset.mem_filter]

/-- The links of the copies. For every group `C` let the capacities of the copies of the link above `C`,
before the division by `R`, sum to at most `c w(∂C)`. -/
theorem sum_links_le [Nonempty V] (z : ℕ → Finset V → ℝ) {c : ℝ}
    (hL : ∀ j, 1 ≤ j → j < S.i → ∀ v, ((∑ D ∈ S.traces (group S.P S.i j v), S.L H D : ℕ) : ℝ) ≤
      c * H.cut (group S.P S.i j v)) :
    ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C,
      S.linkCap H C * |S.copyPrice z C - S.copyPrice z C'| ≤
      c / H.R * forestVariation H S.P S.i z := by
  -- A vertex of each node, and the price difference over the link of `ℱ_i` at level `j` above it.
  have hne : ∀ C ∈ S.nodes, ∃ x, x ∈ C := by
    intro C hC
    obtain ⟨j, v, _, _, rfl⟩ := mem_nodes.1 hC
    exact ⟨v, self_mem_trace j v⟩
  let δ : ℕ → Finset V → ℝ := fun j G => |z j G - z (j + 1)
    (Finset.univ.filter fun v' => ∃ v ∈ G, v' ∈ group S.P S.i (j + 1) v)|
  have hδ : ∀ j G, 0 ≤ δ j G := fun _ _ => abs_nonneg _
  have hR : (0 : ℝ) ≤ H.R := Nat.cast_nonneg _
  choose! rep hrepm using hne
  -- One node.
  have h1 : ∀ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C,
      S.linkCap H C * |S.copyPrice z C - S.copyPrice z C'| ≤
      ∑ j ∈ Finset.Ico 1 S.i, if S.trace j (rep C) = C then
        (S.L H C : ℝ) / H.R * δ j (group S.P S.i j (rep C)) else 0 := by
    intro C hC
    by_cases h : ∃ C', S.IsParent C' C
    · obtain ⟨C', h⟩ := h
      rw [sum_parent h fun C' => S.linkCap H C * |S.copyPrice z C - S.copyPrice z C'|]
      refine (mul_le_mul_of_nonneg_left (abs_copyPrice_sub_le z h (hrepm C hC))
        (linkCap_nonneg C)).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [linkCap, ite_eq_left (show ∃ C', S.IsParent C' C from ⟨C', h⟩), δ, parentGroup,
        mul_ite, mul_zero]
    · have : S.nodes.filter (fun C' => S.IsParent C' C) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun C' _ h' => h ⟨C', h'⟩
      rw [this, Finset.sum_empty]
      exact Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (hδ _ _)
        · exact le_rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm, forestVariation, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
  -- One level: sort the nodes by the group they come from.
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := groupsAt S.P S.i j)
    (g := fun C => group S.P S.i j (rep C)) fun C _ => group_mem_groupsAt _, Finset.mul_sum]
  refine Finset.sum_le_sum fun G hG => ?_
  obtain ⟨v, rfl⟩ := mem_groupsAt.1 hG
  set G := group S.P S.i j v
  calc _ ≤ ∑ C ∈ S.traces G, (S.L H C : ℝ) / H.R * δ j G := by
        refine (Finset.sum_congr rfl fun C hC => ?_).trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg (f := fun C => (S.L H C : ℝ) / H.R * δ j G) ?_
            fun C _ _ => mul_nonneg (by positivity) (hδ _ _))
        · rw [(Finset.mem_filter.1 hC).2]
        · intro C hC
          obtain ⟨hC, hG⟩ := Finset.mem_filter.1 hC
          obtain ⟨_, ht⟩ := Finset.mem_filter.1 hC
          refine Finset.mem_image.2 ⟨rep C, ?_, ?_⟩
          · rw [← hG]; exact self_mem_group _
          · rw [← hG]; exact ht
    _ = ((∑ D ∈ S.traces G, S.L H D : ℕ) : ℝ) / H.R * δ j G := by
        rw [← Finset.sum_mul, ← Finset.sum_div, Nat.cast_sum]
    _ ≤ c * H.cut G / H.R * δ j G := by
        have := hL j hj1 hj2 v
        have := hδ j G
        gcongr
    _ = _ := by simp only [δ]; ring

/-- The common bound of Lemmas 8.12 and 8.18. -/
theorem networkVariation_le [Nonempty V] (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i) (z : ℕ → Finset V → ℝ) {c : ℝ}
    (hL : ∀ j, 1 ≤ j → j < S.i → ∀ v, ((∑ D ∈ S.traces (group S.P S.i j v), S.L H D : ℕ) : ℝ) ≤
      c * H.cut (group S.P S.i j v)) :
    S.networkVariation H (fun _ => True) (S.copyPrice z) ≤
      S.τ * H.variation (atVertices S.P S.i z) + c / H.R * forestVariation H S.P S.i z := by
  unfold networkVariation
  simp only [and_true, Finset.filter_true]
  refine add_le_add ?_ (sum_links_le z hL)
  unfold CutGraph.variation
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [copyPrice_singleton h1 hi, copyPrice_singleton h1 hi, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  unfold edgeCap
  split_ifs
  · exact le_rfl
  · positivity

end SplitData

end MinCostFlowRandomizedNearLinear
