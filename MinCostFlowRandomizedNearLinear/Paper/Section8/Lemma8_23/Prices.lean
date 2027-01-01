module

public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_19_transitions.Parts

/-!
# The prices `f_i` on the forest

The groups of `ℱ_i`, the vectors `f_i` of Definition 8.22, and `𝒞_i` as a sum over levels and groups or
over levels and vertices.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

namespace Lemma8_23

open Lemma8_17 Lemma8_19_transitions

variable {V E : Type*} [Fintype V] [Fintype E]

section Groups

variable (P : ℕ → Setoid V) (i : ℕ)

theorem mem_group {j : ℕ} {v v' : V} : v' ∈ group P i j v ↔ ∀ l, j ≤ l → l ≤ i → P l v v' := by
  simp [group]

theorem self_mem_group (j : ℕ) (v : V) : v ∈ group P i j v :=
  (mem_group P i).mpr fun l _ _ => (P l).refl v

theorem group_eq_of_mem {j : ℕ} {v v' : V} (h : v' ∈ group P i j v) :
    group P i j v' = group P i j v := by
  rw [mem_group] at h
  ext u
  rw [mem_group, mem_group]
  exact ⟨fun h' l h1 h2 => (P l).trans (h l h1 h2) (h' l h1 h2),
    fun h' l h1 h2 => (P l).trans ((P l).symm (h l h1 h2)) (h' l h1 h2)⟩

theorem group_mono {j j' : ℕ} (h : j ≤ j') (v : V) : group P i j v ⊆ group P i j' v := by
  intro u hu
  rw [mem_group] at hu ⊢
  exact fun l h1 h2 => hu l (h.trans h1) h2

/-- The groups at level `1` are the single vertices. -/
theorem group_one (hP : P 1 = ⊥) (hi : 1 ≤ i) (v : V) : group P i 1 v = {v} := by
  ext u
  rw [Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => h ▸ self_mem_group P i 1 v⟩
  have := (mem_group P i).mp h 1 le_rfl hi
  rw [hP] at this
  exact (this : v = u).symm

open scoped Classical in
/-- The group at level `j + 1` that contains a group at level `j`. -/
theorem parent_group (j : ℕ) (v : V) :
    (Finset.univ.filter fun v' => ∃ u ∈ group P i j v, v' ∈ group P i (j + 1) u) =
      group P i (j + 1) v := by
  ext v'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, hv'⟩
    rwa [group_eq_of_mem P i (group_mono P i (Nat.le_succ j) v hu)] at hv'
  · exact fun h => ⟨v, self_mem_group P i j v, h⟩

theorem mem_groupsAt {j : ℕ} {C : Finset V} : C ∈ groupsAt P i j ↔ ∃ v, group P i j v = C := by
  simp [groupsAt]

theorem group_mem_groupsAt (j : ℕ) (v : V) : group P i j v ∈ groupsAt P i j :=
  (mem_groupsAt P i).mpr ⟨v, rfl⟩

/-- The value of a link of the forest. -/
noncomputable def linkTerm (H : CutGraph V E) (z : ℕ → Finset V → ℝ) (j : ℕ) (C : Finset V) : ℝ :=
  open scoped Classical in
  (H.cut C : ℝ) * |z j C - z (j + 1) (Finset.univ.filter fun v' => ∃ v ∈ C, v' ∈ group P i (j + 1) v)|

theorem linkTerm_nonneg (H : CutGraph V E) (z : ℕ → Finset V → ℝ) (j : ℕ) (C : Finset V) :
    0 ≤ linkTerm P i H z j C :=
  mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

theorem forestVariation_eq (H : CutGraph V E) (z : ℕ → Finset V → ℝ) :
    forestVariation H P i z = ∑ j ∈ Finset.Ico 1 i, ∑ C ∈ groupsAt P i j, linkTerm P i H z j C :=
  rfl

theorem forestVariation_nonneg (H : CutGraph V E) (z : ℕ → Finset V → ℝ) :
    0 ≤ forestVariation H P i z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => linkTerm_nonneg P i H z _ _

theorem linkTerm_group (H : CutGraph V E) (z : ℕ → Finset V → ℝ) (j : ℕ) (v : V) :
    linkTerm P i H z j (group P i j v) =
      (H.cut (group P i j v) : ℝ) * |z j (group P i j v) - z (j + 1) (group P i (j + 1) v)| := by
  rw [linkTerm, parent_group]

end Groups

/-! ## The weight of a boundary as a sum over vertices -/

section Boundary

variable (H : CutGraph V E)

/-- `D(v)`: the weight of the edges at `v` that leave `C`. -/
noncomputable def leaving (C : Finset V) (v : V) : ℕ :=
  H.weightOf fun e => H.IsEnd e v ∧ ¬(H.graph.src e ∈ C ↔ H.graph.tgt e ∈ C)

/-- "The weight `w(∂C)` is the sum of `D(v)` over `v ∈ C`." -/
theorem cut_eq_sum (C : Finset V) : H.cut C = ∑ v ∈ C, leaving H C v := by
  classical
  unfold CutGraph.cut leaving
  simp only [weightOf_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : H.graph.src e ∈ C ↔ H.graph.tgt e ∈ C
  · simp [h]
  · simp only [h, not_false_eq_true, and_true, ite_true, CutGraph.IsEnd]
    by_cases hs : H.graph.src e ∈ C
    · have ht : H.graph.tgt e ∉ C := fun ht => h ⟨fun _ => ht, fun _ => hs⟩
      rw [Finset.sum_eq_single_of_mem _ hs fun v hv hne => ?_]
      · simp
      · exact ite_eq_right (by rintro (h | h); exacts [hne h.symm, ht (h ▸ hv)])
    · have ht : H.graph.tgt e ∈ C := by
        by_contra ht
        exact h ⟨fun h => absurd h hs, fun h => absurd h ht⟩
      rw [Finset.sum_eq_single_of_mem _ ht fun v hv hne => ?_]
      · simp
      · exact ite_eq_right (by rintro (h | h); exacts [hs (h ▸ hv), hne h.symm])

/-- A sum over the groups of a level, with the weights of the links, is a sum over the vertices. -/
theorem sum_groups_eq (P : ℕ → Setoid V) (i j : ℕ) (g : Finset V → ℝ) :
    ∑ C ∈ groupsAt P i j, (H.cut C : ℝ) * g C =
      ∑ v, (leaving H (group P i j v) v : ℝ) * g (group P i j v) := by
  classical
  have h : ∀ v ∈ (Finset.univ : Finset V), group P i j v ∈ groupsAt P i j :=
    fun v _ => group_mem_groupsAt P i j v
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨u, rfl⟩ := (mem_groupsAt P i).mp hC
  have hfib : (Finset.univ.filter fun v => group P i j v = group P i j u) = group P i j u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h ▸ self_mem_group P i j v, group_eq_of_mem P i⟩
  rw [hfib, cut_eq_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [group_eq_of_mem P i hv]

end Boundary

/-! ## The vectors `f_i` -/

section Vectors

variable {H : CutGraph V E} {𝓡 : TreeRules H} (o : Outcome H) (z : V → ℝ)

open scoped Classical in
/-- The price of the high vertex `v` in the transition from `𝒫_i`: the average over its candidate. -/
noncomputable def mean (𝓡 : TreeRules H) (o : Outcome H) (z : V → ℝ) (i : ℕ) (v : V) : ℝ :=
  let T := block (𝓡.candidates (𝓡.partsOf o i) i (o.value i)) v
  if ∑ v' ∈ T, 𝓡.degree o i v' = 0 then z (𝓡.first T)
  else (∑ v' ∈ T, 𝓡.degree o i v' * z v') / ∑ v' ∈ T, 𝓡.degree o i v'

theorem f_one : 𝓡.f o z 1 = z := rfl

theorem f_succ_high {i : ℕ} (hi : 1 ≤ i) {v : V} (h : 𝓡.High o i v) :
    𝓡.f o z (i + 1) v = mean 𝓡 o z i v := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [TreeRules.f, h, ite_true]
  rfl

theorem f_succ_low {i : ℕ} (hi : 1 ≤ i) {v : V} (h : ¬𝓡.High o i v) :
    𝓡.f o z (i + 1) v = 𝓡.f o z i v := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [TreeRules.f, h, ite_false]

theorem block_eq {Q : Setoid V} {v v' : V} (h : Q v v') : block Q v = block Q v' := by
  ext u
  simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h' => Q.trans (Q.symm h) h', fun h' => Q.trans h h'⟩

theorem mean_congr {i : ℕ} {v v' : V}
    (h : 𝓡.candidates (𝓡.partsOf o i) i (o.value i) v v') : mean 𝓡 o z i v = mean 𝓡 o z i v' := by
  unfold mean
  rw [block_eq h]

theorem partsOf_succ_self {i : ℕ} (hi : 1 ≤ i) :
    𝓡.partsOf o (i + 1) (i + 1) = 𝓡.next (𝓡.partsOf o i) i (o.value i) :=
  parts_succ_self o.value hi

theorem partsOf_eq {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) : 𝓡.partsOf o i j = 𝓡.partsOf o j j :=
  parts_eq o.value hj hji

/-- A block of `𝒫_{i+1}` consists of high vertices of one candidate or of low vertices of one block of
`𝒫_i`. -/
theorem block_cases {i : ℕ} (hi : 1 ≤ i) {v v' : V} (h : 𝓡.partsOf o (i + 1) (i + 1) v v') :
    (𝓡.High o i v ∧ 𝓡.High o i v' ∧ 𝓡.candidates (𝓡.partsOf o i) i (o.value i) v v') ∨
      (¬𝓡.High o i v ∧ ¬𝓡.High o i v' ∧ 𝓡.partsOf o i i v v') := by
  rw [partsOf_succ_self o hi] at h
  exact h

/-- "`f_i` is constant on every block of `𝒫_i`." -/
theorem f_congr {i : ℕ} (hi : 1 ≤ i) {v v' : V} (h : 𝓡.partsOf o i i v v') :
    𝓡.f o z i v = 𝓡.f o z i v' := by
  induction i, hi using Nat.le_induction generalizing v v' with
  | base => exact congrArg z (h : v = v')
  | succ i hi ih =>
    rcases block_cases o hi h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [f_succ_high o z hi h1, f_succ_high o z hi h2, mean_congr o z h3]
    · rw [f_succ_low o z hi h1, f_succ_low o z hi h2, ih h3]

/-- The node of a group at level `j` gets the price `f_j[C]`. -/
theorem zhat_group (h𝓡 : 𝓡.IsValid) {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) (v : V) :
    𝓡.zhat o z j (group (𝓡.partsOf o i) i j v) = 𝓡.f o z j v := by
  have hmem := h𝓡.first_mem _ ⟨v, self_mem_group (𝓡.partsOf o i) i j v⟩
  have h := (mem_group _ _).mp hmem j le_rfl hji
  rw [partsOf_eq o hj hji] at h
  exact (f_congr o z hj h).symm

/-- On `V` the prices `ẑ_i` are the prices `z`. -/
theorem atVertices_zhat (h𝓡 : 𝓡.IsValid) {i : ℕ} (hi : 1 ≤ i) :
    atVertices (𝓡.partsOf o i) i (𝓡.zhat o z) = z := by
  funext v
  exact zhat_group o z h𝓡 le_rfl hi v

open scoped Classical in
/-- `𝒞_i` as a sum over vertices, where `leaving` is `D_{i,j}(v)`. -/
theorem variationAt_eq (h𝓡 : 𝓡.IsValid) (i : ℕ) :
    𝓡.variationAt o z i = ∑ j ∈ Finset.Ico 1 i, ∑ v,
      (leaving H (group (𝓡.partsOf o i) i j v) v : ℝ) * |𝓡.f o z (j + 1) v - 𝓡.f o z j v| := by
  rw [TreeRules.variationAt, forestVariation]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
  rw [sum_groups_eq H (𝓡.partsOf o i) i j fun C => |𝓡.zhat o z j C - 𝓡.zhat o z (j + 1)
    (Finset.univ.filter fun v' => ∃ v ∈ C, v' ∈ group (𝓡.partsOf o i) i (j + 1) v)|]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [parent_group, zhat_group o z h𝓡 h1 h2.le, zhat_group o z h𝓡 (by omega) h2, abs_sub_comm]

/-- "For fixed partitions the prices are linear in `z`." -/
theorem f_linear (i : ℕ) (a b : ℝ) (x y : V → ℝ) (v : V) :
    𝓡.f o (fun v => a * x v + b * y v) i v = a * 𝓡.f o x i v + b * 𝓡.f o y i v := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  induction i, hi using Nat.le_induction generalizing v with
  | base => rfl
  | succ i hi ih =>
    by_cases h : 𝓡.High o i v
    · rw [f_succ_high o _ hi h, f_succ_high o _ hi h, f_succ_high o _ hi h]
      unfold mean
      simp only
      split_ifs with h0
      · rfl
      · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [f_succ_low o _ hi h, f_succ_low o _ hi h, f_succ_low o _ hi h, ih]

/-! ## Added transitions -/

theorem not_high_of_top {i : ℕ} (h : 𝓡.partsOf o i i = ⊤) (v : V) : ¬𝓡.High o i v :=
  fun h' => h'.1 h

/-- Once the partition has one block, it is repeated. -/
theorem partsOf_top {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (h : 𝓡.partsOf o i i = ⊤) :
    𝓡.partsOf o j j = ⊤ := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j hij ih => rw [partsOf_succ_self o (hi.trans hij), next_of_top ih]

/-- An added transition does not change the groups below the root. -/
theorem group_of_top {i j l : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (h : 𝓡.partsOf o i i = ⊤)
    (hl : 1 ≤ l) (v : V) :
    group (𝓡.partsOf o j) j l v = group (𝓡.partsOf o i) i l v := by
  ext u
  rw [mem_group, mem_group]
  constructor
  · intro h' k h1 h2
    have := h' k h1 (h2.trans hij)
    rwa [partsOf_eq o (hl.trans h1) (h2.trans hij), ← partsOf_eq o (hl.trans h1) h2] at this
  · intro h' k h1 h2
    rw [partsOf_eq o (hl.trans h1) h2]
    rcases Nat.le_total k i with hk | hk
    · rw [← partsOf_eq o (hl.trans h1) hk]
      exact h' k h1 hk
    · rw [partsOf_top o hi hk h]
      trivial

/-- "An added transition changes no price": all vertices are low in it. -/
theorem f_succ_of_top {i : ℕ} (hi : 1 ≤ i) (h : 𝓡.partsOf o i i = ⊤) :
    𝓡.f o z (i + 1) = 𝓡.f o z i :=
  funext fun v => f_succ_low o z hi (not_high_of_top o h v)

/-- "`w(∂V) = 0`." -/
theorem cut_univ (H : CutGraph V E) : H.cut Finset.univ = 0 := by
  classical
  rw [CutGraph.cut, weightOf_eq]
  simp

/-- The groups at the levels `i` and `i + 1` after an added transition have the leaf set `V`. -/
theorem group_added {i l : ℕ} (hi : 1 ≤ i) (h : 𝓡.partsOf o i i = ⊤) (hl : i ≤ l) (v : V) :
    group (𝓡.partsOf o (i + 1)) (i + 1) l v = Finset.univ := by
  refine Finset.eq_univ_iff_forall.2 fun u => (mem_group _ _).mpr fun k h1 h2 => ?_
  rw [partsOf_eq o (hi.trans (hl.trans h1)) h2, partsOf_top o hi (hl.trans h1) h]
  trivial

/-- An added transition "adds a node with the same price and the same leaf set `V` above the root. The
new link has weight `w(∂V) = 0`." So the value of the new link is zero. -/
theorem linkTerm_added (h𝓡 : 𝓡.IsValid) {i : ℕ} (hi : 1 ≤ i) (h : 𝓡.partsOf o i i = ⊤) (v : V) :
    𝓡.zhat o z (i + 1) (group (𝓡.partsOf o (i + 1)) (i + 1) (i + 1) v) =
        𝓡.zhat o z i (group (𝓡.partsOf o (i + 1)) (i + 1) i v) ∧
      linkTerm (𝓡.partsOf o (i + 1)) (i + 1) H (𝓡.zhat o z) i
        (group (𝓡.partsOf o (i + 1)) (i + 1) i v) = 0 := by
  constructor
  · rw [zhat_group o z h𝓡 (by omega) le_rfl, zhat_group o z h𝓡 hi (by omega), f_succ_of_top o z hi h]
  · rw [linkTerm_group, group_added o hi h le_rfl, cut_univ, Nat.cast_zero, zero_mul]

/-- One added transition: `𝒞_{i+1} = 𝒞_i`. The links of `ℱ_i` stay as they are, and the new link counts
nothing. -/
theorem variationAt_succ_of_top (h𝓡 : 𝓡.IsValid) {i : ℕ} (hi : 1 ≤ i) (h : 𝓡.partsOf o i i = ⊤) :
    𝓡.variationAt o z (i + 1) = 𝓡.variationAt o z i := by
  classical
  rw [TreeRules.variationAt, TreeRules.variationAt, forestVariation_eq, forestVariation_eq,
    Finset.sum_Ico_succ_top hi]
  have hnew : ∑ C ∈ groupsAt (𝓡.partsOf o (i + 1)) (i + 1) i,
      linkTerm (𝓡.partsOf o (i + 1)) (i + 1) H (𝓡.zhat o z) i C = 0 :=
    Finset.sum_eq_zero fun C hC => by
      obtain ⟨v, rfl⟩ := (mem_groupsAt _ _).mp hC
      exact (linkTerm_added o z h𝓡 hi h v).2
  rw [hnew, add_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl1 := (Finset.mem_Ico.mp hl).1
  have hgroup : ∀ k, 1 ≤ k → group (𝓡.partsOf o (i + 1)) (i + 1) k = group (𝓡.partsOf o i) i k :=
    fun k hk => funext fun v => group_of_top o hi (Nat.le_succ i) h hk v
  have hat : groupsAt (𝓡.partsOf o (i + 1)) (i + 1) l = groupsAt (𝓡.partsOf o i) i l := by
    unfold groupsAt; rw [hgroup l hl1]
  rw [hat]
  refine Finset.sum_congr rfl fun C _ => ?_
  unfold linkTerm
  rw [hgroup (l + 1) (by omega)]

/-- "So `𝒞_{κ₀} = 𝒞_i`", for all later indices `j`. -/
theorem variationAt_eq_of_top (h𝓡 : 𝓡.IsValid) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (h : 𝓡.partsOf o i i = ⊤) : 𝓡.variationAt o z j = 𝓡.variationAt o z i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [variationAt_succ_of_top o z h𝓡 (hi.trans hij) (partsOf_top o hi hij h), ih]

end Vectors

end Lemma8_23

end MinCostFlowRandomizedNearLinear
