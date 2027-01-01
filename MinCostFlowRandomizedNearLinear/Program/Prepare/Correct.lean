module

public import MinCostFlowRandomizedNearLinear.Program.Prepare.Input

/-!
# The preparation of Algorithm 2: the result is right

The tree of the groups has one entry for each arc of the grouped instance. From this we get the arcs of the
augmented instance, their numbers and the parameter `h`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PrepareProgram

variable {n m : ℕ} (J : FlowInstance (Fin n) (Fin m))

/-- The input as it is read. -/
abbrev rawJ : Raw := rawOf ⟨n, m, J⟩

/-- The key of a group. -/
def groupKey (g : Fin n × Fin n × ℤ) : ℕ := key (Nat.size n) (g.1, g.2.1, 0, g.2.2)

/-- The entry of a group in the tree. -/
def entry (g : J.groups) : ℕ × Arc :=
  (groupKey g.1, (g.1.1 : ℕ), (g.1.2.1 : ℕ), J.grouped.capacity g, g.1.2.2)

theorem groupKey_inj : Function.Injective (groupKey (n := n)) := by
  intro g g' h
  have hs : ∀ v : Fin n, (v : ℕ) < 2 ^ Nat.size n := fun v => v.2.trans (Nat.lt_size_self n)
  obtain ⟨h1, h2, h3⟩ := key_inj (a := (g.1, g.2.1, 0, g.2.2)) (b := (g'.1, g'.2.1, 0, g'.2.2))
    ⟨hs _, hs _⟩ ⟨hs _, hs _⟩ h
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) h3)

theorem entry_inj : Function.Injective (entry J) := fun _ _ h =>
  Subtype.ext (groupKey_inj (congrArg Prod.fst h))

theorem mem_arcsOf {a : Arc} : a ∈ arcsOf J ↔
    ∃ i, ((J.graph.src i : ℕ), (J.graph.tgt i : ℕ), J.capacity i, J.cost i) = a := by
  unfold arcsOf
  rw [List.mem_ofFn]

theorem ends_arcsOf : ∀ a ∈ arcsOf J, a.1 < n ∧ a.2.1 < n := by
  intro a ha
  obtain ⟨i, rfl⟩ := (mem_arcsOf J).1 ha
  exact ⟨(J.graph.src i).2, (J.graph.tgt i).2⟩

theorem valid_arcsOf : Valid (Nat.size n) (arcsOf J) := fun a ha =>
  ⟨(ends_arcsOf J a ha).1.trans (Nat.lt_size_self n), (ends_arcsOf J a ha).2.trans (Nat.lt_size_self n)⟩

theorem capSum_arcsOf (g : J.groups) :
    capSum (Nat.size n) (arcsOf J) (groupKey g.1) = J.grouped.capacity g := by
  unfold capSum arcsOf
  rw [List.map_ofFn, List.sum_ofFn]
  change _ = ∑ i with J.arcKey i = g.1, J.capacity i
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (groupKey (J.arcKey i) = groupKey g.1) ↔ J.arcKey i = g.1 := groupKey_inj.eq_iff
  exact if_congr h rfl rfl

/-- The group of an arc of positive capacity. -/
def groupAt (i : Fin m) (hi : 0 < J.capacity i) : J.groups :=
  ⟨J.arcKey i, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

theorem keyed_groups : IsKeyed (groupsOf (rawJ J)) := (groupTree_spec _ _ (valid_arcsOf J)).1

theorem mem_groups {e : ℕ × Arc} : e ∈ groupsOf (rawJ J) ↔ ∃ g, entry J g = e := by
  obtain ⟨k, v⟩ := e
  refine ((groupTree_spec _ _ (valid_arcsOf J)).2 k v).trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, h1, rfl, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_arcsOf J).1 ha
    refine ⟨groupAt J i h1, ?_⟩
    unfold entry
    rw [← capSum_arcsOf]
    rfl
  · rintro ⟨g, h⟩
    obtain ⟨i, hi, h1⟩ := Finset.mem_image.1 g.2
    have h2 := (Finset.mem_filter.1 hi).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨_, (mem_arcsOf J).2 ⟨i, rfl⟩, h2, ?_, ?_⟩
    · rw [← h1]
      rfl
    · rw [capSum_arcsOf, ← h1]
      rfl

/-- The tree has one entry for each group. -/
theorem groups_perm : (groupsOf (rawJ J)).Perm (Finset.univ.toList.map (entry J)) := by
  refine (List.perm_ext_iff_of_nodup (keyed_nodup (keyed_groups J))
    ((Finset.nodup_toList _).map (entry_inj J))).2 fun e => ?_
  rw [mem_groups, List.mem_map]
  simp

theorem length_groups : (groupsOf (rawJ J)).length = J.groups.card := by
  rw [(groups_perm J).length_eq]
  simp

theorem exists_index (g : J.groups) : ∃ j : ℕ, (groupsOf (rawJ J))[j]? = some (entry J g) :=
  List.mem_iff_getElem?.1 ((mem_groups J).2 ⟨g, rfl⟩)

/-- The number of a group. -/
noncomputable def index (g : J.groups) : ℕ := (exists_index J g).choose

theorem index_spec (g : J.groups) : (groupsOf (rawJ J))[index J g]? = some (entry J g) :=
  (exists_index J g).choose_spec

theorem index_lt (g : J.groups) : index J g < J.groups.card := by
  rw [← length_groups]
  exact (List.getElem?_eq_some_iff.1 (index_spec J g)).1

/-! ## The numbers of Definition 4.4 -/

theorem excess_sum (v : Fin n) : 2 * (List.ofFn J.inflow).getD v 0 +
    ((groupsOf (rawJ J)).map (contrib v)).sum = J.rootExcess v := by
  have h1 : (List.ofFn J.inflow).getD v 0 = J.inflow v := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [h1, ((groups_perm J).map _).sum_eq, List.map_map, Finset.sum_map_toList]
  unfold FlowInstance.rootExcess FlowInstance.capacityInflow
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  have e1 : ((g.1.1 : ℕ) = (v : ℕ)) ↔ J.grouped.graph.src g = v := Fin.ext_iff.symm
  have e2 : ((g.1.2.1 : ℕ) = (v : ℕ)) ↔ J.grouped.graph.tgt g = v := Fin.ext_iff.symm
  change (if (g.1.1 : ℕ) = v then (J.grouped.capacity g : ℤ) else 0) +
    (if (g.1.2.1 : ℕ) = v then -(J.grouped.capacity g : ℤ) else 0) = _
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  split_ifs <;> omega

theorem costMax_eq : costMax (rawJ J) = J.grouped.maxCost := by
  refine eq_of_forall_ge_iff fun a => ?_
  unfold costMax FlowInstance.maxCost
  rw [maxOf_le, Finset.sup_le_iff]
  constructor
  · intro h g _
    exact h _ ((mem_groups J).2 ⟨g, rfl⟩)
  · intro h e he
    obtain ⟨g, rfl⟩ := (mem_groups J).1 he
    exact h g (Finset.mem_univ g)

theorem rootPrice_eq : rootPrice (rawJ J) = J.rootCost := by
  unfold rootPrice FlowInstance.rootCost
  rw [costMax_eq, Fintype.card_fin, Nat.mul_comm]
  rfl

/-! ## The bounds -/

theorem bounds : 2 ^ 128 * (2 + n + J.numArcs + J.augmented.maxCapacity + J.augmented.maxCost +
    J.augmented.maxInflow) ≤ 2 ^ J.logN := by
  unfold FlowInstance.logN
  rw [Fintype.card_fin]
  exact Nat.le_pow_clog Nat.one_lt_two _

theorem numArcs_eq : J.numArcs = J.groups.card + 2 * n := by
  unfold FlowInstance.numArcs
  rw [Fintype.card_fin]

theorem capacity_le (i : Fin m) : J.capacity i ≤ J.augmented.maxCapacity := by
  rcases Nat.eq_zero_or_pos (J.capacity i) with h | h
  · omega
  · have h1 : J.capacity i ≤ J.grouped.capacity (groupAt J i h) := by
      change J.capacity i ≤ ∑ j with J.arcKey j = J.arcKey i, J.capacity j
      exact Finset.single_le_sum (f := J.capacity) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
    exact h1.trans (Finset.le_sup (f := J.augmented.capacity) (b := .inl (groupAt J i h))
      (Finset.mem_univ _))

theorem cost_le (i : Fin m) (h : 0 < J.capacity i) : (J.cost i).natAbs ≤ J.augmented.maxCost :=
  Finset.le_sup (f := fun i => (J.augmented.cost i).natAbs) (b := .inl (groupAt J i h)) (Finset.mem_univ _)

theorem inflow_le (v : Fin n) : (J.inflow v).natAbs ≤ J.augmented.maxInflow :=
  Finset.le_sup (f := fun v => (J.augmented.inflow v).natAbs) (b := some v) (Finset.mem_univ _)

theorem good (hn : 1 ≤ n) : Good (rawJ J, J.logN + Nat.size m, Nat.size J.numArcs) := by
  have h0 := bounds J
  have h1 := numArcs_eq J
  have hle : 2 ^ J.logN ≤ 2 ^ (J.logN + Nat.size m) := two_pow_mono (Nat.le_add_right _ _)
  constructor
  · exact Nat.size_pos.2 (by omega)
  · refine le_trans (Nat.size_le.2 ?_) (Nat.le_add_right J.logN (Nat.size m))
    omega
  · exact Nat.size_le_size (by change n ≤ _; omega)
  · exact ends_arcsOf J
  · intro a ha h
    obtain ⟨i, rfl⟩ := (mem_arcsOf J).1 ha
    have := cost_le J i h
    dsimp only
    omega
  · change ((arcsOf J).map fun a => a.2.2.1).sum ≤ 2 ^ (J.logN + Nat.size m)
    unfold arcsOf
    rw [List.map_ofFn, List.sum_ofFn]
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ J.logN) fun i _ => ?_).trans ?_
    · have := capacity_le J i
      change J.capacity i ≤ _
      omega
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.lt_size_self m).le
  · change Nat.size (groupsOf (rawJ J)).length ≤ _
    rw [length_groups]
    exact Nat.size_le_size (by omega)
  · exact List.length_ofFn
  · intro z hz
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hz
    have := inflow_le J v
    dsimp only
    omega

/-! ## The arcs of the augmented instance -/

theorem roots_getElem? (L : ℤ) (l : List (ℕ × ℤ)) : ∀ (i : ℕ) (e : ℕ × ℤ), l[i]? = some e →
    (l.flatMap (rootArcs n L))[2 * i]? = some (n, e.1, 1 + e.2.toNat, L) ∧
      (l.flatMap (rootArcs n L))[2 * i + 1]? = some (e.1, n, 1 + (-e.2).toNat, L) := by
  induction l with
  | nil => intro i e h; simp at h
  | cons a l ih =>
    intro i e h
    cases i with
    | zero =>
      obtain rfl : a = e := by simpa using h
      exact ⟨rfl, rfl⟩
    | succ i => exact ih i e (by simpa using h)

/-- The number of an arc of the augmented instance. -/
noncomputable def number : J.groups ⊕ Fin n × Bool → ℕ
  | .inl g => index J g
  | .inr (v, b) => J.groups.card + 2 * v + if b then 0 else 1

theorem number_inj : Function.Injective (number J) := by
  rintro (g | ⟨v, b⟩) (g' | ⟨v', b'⟩) h
  · have h : index J g = index J g' := h
    have h1 := index_spec J g
    rw [h, index_spec] at h1
    exact congrArg _ (entry_inj J (Option.some.inj h1)).symm
  · have h : index J g = J.groups.card + 2 * v' + if b' then 0 else 1 := h
    have := index_lt J g
    omega
  · have h : (J.groups.card + 2 * v + if b then 0 else 1) = index J g' := h
    have := index_lt J g'
    omega
  · have h : (J.groups.card + 2 * v + if b then 0 else 1) =
      J.groups.card + 2 * v' + if b' then 0 else 1 := h
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h
    · obtain rfl : v = v' := Fin.ext (by omega)
      rfl
    · omega
    · omega
    · obtain rfl : v = v' := Fin.ext (by omega)
      rfl

/-- An arc of the augmented instance as it is stored. -/
def augArc (i : J.groups ⊕ Fin n × Bool) : Arc := (vertexNumber (J.augmented.graph.src i),
    vertexNumber (J.augmented.graph.tgt i), J.augmented.capacity i, J.augmented.cost i)

theorem allArcs_number (hn : 1 ≤ n) (i : J.groups ⊕ Fin n × Bool) :
    (allArcs (rawJ J))[number J i]? = some (augArc J i) := by
  have hg := good J hn
  unfold allArcs
  rcases i with g | ⟨v, b⟩
  · change (_ ++ _)[index J g]? = _
    rw [List.getElem?_append_left (by rw [List.length_map, length_groups]; exact index_lt J g),
      List.getElem?_map, index_spec]
    rfl
  · have h1 : (excess (rawJ J))[(v : ℕ)]? = some ((v : ℕ), J.rootExcess v) := by
      rw [hg.excess_eq, ← excess_sum]
      change (List.map _ (List.range n))[(v : ℕ)]? = _
      rw [List.getElem?_map, List.getElem?_range v.2]
      rfl
    obtain ⟨h2, h3⟩ := roots_getElem? (n := n) (rootPrice (rawJ J)) _ _ _ h1
    have h4 : ∀ c, ((groupsOf (rawJ J)).map Prod.snd ++ (excess (rawJ J)).flatMap
        (rootArcs n (rootPrice (rawJ J))))[J.groups.card + 2 * v + c]? =
        ((excess (rawJ J)).flatMap (rootArcs n (rootPrice (rawJ J))))[2 * (v : ℕ) + c]? := by
      intro c
      rw [List.getElem?_append_right (by rw [List.length_map, length_groups]; omega), List.length_map,
        length_groups]
      congr 1
      omega
    rw [rootPrice_eq] at h2 h3 h4
    change (_ ++ (excess (rawJ J)).flatMap (rootArcs n (rootPrice (rawJ J))))[_]? = _
    rw [rootPrice_eq]
    cases b
    · exact (h4 1).trans h3
    · exact (h4 0).trans h2

theorem allArcs_length (hn : 1 ≤ n) : (allArcs (rawJ J)).length = J.numArcs := by
  have := (good J hn).length_allArcs
  rw [length_groups] at this
  rw [numArcs_eq]
  exact this

theorem number_lt (hn : 1 ≤ n) (i : J.groups ⊕ Fin n × Bool) :
    number J i < (allArcs (rawJ J)).length :=
  (List.getElem?_eq_some_iff.1 (allArcs_number J hn i)).1

theorem number_bij (hn : 1 ≤ n) : Function.Bijective
    fun i => (⟨number J i, number_lt J hn i⟩ : Fin (allArcs (rawJ J)).length) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => number_inj J (congrArg Fin.val h), ?_⟩
  rw [Fintype.card_fin, allArcs_length J hn, numArcs_eq]
  simp [Nat.mul_comm]

/-- The numbers of the arcs of the augmented instance. -/
noncomputable def numbering (hn : 1 ≤ n) :
    J.groups ⊕ Fin n × Bool ≃ Fin (allArcs (rawJ J)).length :=
  Equiv.ofBijective _ (number_bij J hn)

theorem mem_allArcs (hn : 1 ≤ n) {a : Arc} : a ∈ allArcs (rawJ J) ↔ ∃ i, augArc J i = a := by
  constructor
  · intro ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨i, hi⟩ := (number_bij J hn).2 ⟨j, hj⟩
    have h1 := allArcs_number J hn i
    obtain rfl : number J i = j := congrArg Fin.val hi
    exact ⟨i, ((List.getElem?_eq_some_iff.1 h1).2).symm⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_of_getElem? (allArcs_number J hn i)

/-! ## The parameter `h` -/

theorem maxCap_eq (hn : 1 ≤ n) :
    maxOf (fun a : Arc => a.2.2.1) (allArcs (rawJ J)) = J.augmented.maxCapacity := by
  refine eq_of_forall_ge_iff fun a => ?_
  unfold FlowInstance.maxCapacity
  rw [maxOf_le, Finset.sup_le_iff]
  constructor
  · intro h i _
    exact h _ ((mem_allArcs J hn).2 ⟨i, rfl⟩)
  · intro h e he
    obtain ⟨i, rfl⟩ := (mem_allArcs J hn).1 he
    exact h i (Finset.mem_univ i)

/-- The largest cost of the augmented instance is the cost of the root arcs. -/
theorem maxCost_eq (hn : 1 ≤ n) : rootPrice (rawJ J) = J.augmented.maxCost := by
  rw [rootPrice_eq]
  refine le_antisymm ?_ (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => (J.augmented.cost i).natAbs)
      (b := .inr (⟨0, hn⟩, true)) (Finset.mem_univ _)
  · rcases i with g | a
    · have h1 : (J.grouped.cost g).natAbs ≤ J.grouped.maxCost :=
        Finset.le_sup (f := fun i => (J.grouped.cost i).natAbs) (Finset.mem_univ g)
      have h2 : J.grouped.maxCost ≤ n * J.grouped.maxCost := Nat.le_mul_of_pos_left _ hn
      unfold FlowInstance.rootCost
      rw [Fintype.card_fin]
      exact h1.trans (h2.trans (Nat.le_add_left _ _))
    · exact (Int.natAbs_natCast _).le

theorem maxInflow_eq : maxOf Int.natAbs (List.ofFn J.inflow) = J.augmented.maxInflow := by
  refine eq_of_forall_ge_iff fun a => ?_
  unfold FlowInstance.maxInflow
  rw [maxOf_le, Finset.sup_le_iff]
  constructor
  · rintro h (_ | v) _
    · exact Nat.zero_le a
    · exact h _ (List.mem_ofFn.2 ⟨v, rfl⟩)
  · intro h z hz
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hz
    exact h (some v) (Finset.mem_univ _)

/-- The least power of two that is at least `2^128 a`. -/
theorem clog_eq {a : ℕ} (ha : 1 ≤ a) : Nat.clog 2 (2 ^ 128 * a) = 128 + Nat.size (a - 1) := by
  refine eq_of_forall_ge_iff fun e => ?_
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
  constructor
  · intro h
    have h1 : 128 ≤ e := by
      refine (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 (le_trans ?_ h)
      exact Nat.le_mul_of_pos_right _ ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [pow_add] at h
    have h2 := Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos 128)
    exact Nat.add_le_add_left (Nat.size_le.2 (by omega)) 128
  · intro h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans h)
    have h2 := Nat.size_le.1 (Nat.le_of_add_le_add_left h)
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (by omega)

theorem exponent_eq (hn : 1 ≤ n) : 128 + Nat.size (total (rawJ J) - 1) = J.logN := by
  have h1 : total (rawJ J) = 2 + n + J.numArcs + J.augmented.maxCapacity + J.augmented.maxCost +
      J.augmented.maxInflow := by
    unfold total
    rw [allArcs_length J hn, maxCap_eq J hn, maxCost_eq J hn]
    exact congrArg _ (maxInflow_eq J)
  unfold FlowInstance.logN
  rw [Fintype.card_fin, h1, clog_eq (by omega)]

/-! ## The prepared data -/

theorem groupNumbers_eq (i : Fin m) (hi : 0 < J.capacity i) :
    (groupNumbers (rawJ J)).getD i 0 = index J (groupAt J i hi) := by
  have h1 : (arcsOf J)[(i : ℕ)]? =
      some ((J.graph.src i : ℕ), (J.graph.tgt i : ℕ), J.capacity i, J.cost i) := by
    unfold arcsOf
    simp
  obtain ⟨-, h2, h3⟩ := indexTree_spec _ (keyed_groups J)
  have h4 : keyedFind (indexTree (groupsOf (rawJ J))) (groupKey (J.arcKey i)) =
      some (index J (groupAt J i hi)) :=
    (find_eq_some h2).2 ((h3 _ _).2 ⟨_, index_spec J (groupAt J i hi)⟩)
  rw [List.getD_eq_getElem?_getD]
  change (((arcsOf J).map _)[(i : ℕ)]?).getD 0 = _
  rw [List.getElem?_map, h1]
  change groupOf (Nat.size n) _ _ = _
  unfold groupOf
  rw [ite_eq_left (by simpa using hi)]
  change (keyedFind _ (groupKey (J.arcKey i))).elim 0 id = _
  rw [h4]
  rfl

theorem balanced_iff : (prep (rawJ J)).balanced = true ↔ ∑ v, J.inflow v = 0 := by
  change decide ((List.ofFn J.inflow).sum.natAbs = 0) = true ↔ _
  rw [decide_eq_true_eq, Int.natAbs_eq_zero, List.sum_ofFn]

theorem stores (hn : 1 ≤ n) : (prep (rawJ J)).Stores J (numbering J hn) where
  stored :=
    { n_eq := rfl
      h_eq := exponent_eq J hn
      arc := fun i => (List.getElem?_eq_some_iff.1 (allArcs_number J hn i)).2
      group_lt := index_lt J
      root_num := fun _ _ => rfl
      inflow := rfl }
  arcs := rfl
  group_length := by
    change ((arcsOf J).map _).length = m
    rw [List.length_map]
    exact List.length_ofFn
  group := groupNumbers_eq J

end PrepareProgram

end MinCostFlowRandomizedNearLinear
