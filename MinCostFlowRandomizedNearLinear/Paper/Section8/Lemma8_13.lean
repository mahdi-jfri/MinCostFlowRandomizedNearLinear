module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_9
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_12

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

open scoped Classical

omit [Fintype V] in
/-- The weights of the edges that satisfy `p` are covered by those that satisfy `q` or `r`. -/
theorem CutGraph.weightOf_le_add (H : CutGraph V E) {p q r : E → Prop} (h : ∀ e, p e → q e ∨ r e) :
    H.weightOf p ≤ H.weightOf q + H.weightOf r := by
  unfold CutGraph.weightOf
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hp : p e
  · rcases h e hp with hq | hr
    · simp [hp, hq]
    · simp [hp, hr]
  · simp [hp]

namespace SplitData

variable {H : CutGraph V E} {S : SplitData V}

/-- `𝒢_hi(ζ) + 𝒢_lo(ζ) ≤ 𝒢(ζ)`. -/
theorem networkVariation_add_le (p : Finset V → Prop) (ζ : Finset V → ℝ) :
    S.networkVariation H (fun C => ¬p C) ζ + S.networkVariation H p ζ ≤
      S.networkVariation H (fun _ => True) ζ := by
  have key : ∀ (a b : Prop) {_ : Decidable (¬a ∧ ¬b)} {_ : Decidable (a ∧ b)} (x : ℝ), 0 ≤ x →
      (if ¬a ∧ ¬b then x else 0) + (if a ∧ b then x else 0) ≤ x := by
    intro a b _ _ x hx
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, hx]
  unfold networkVariation
  simp only [and_true, Finset.filter_true]
  have he : ∑ e with ¬p {H.graph.src e} ∧ ¬p {H.graph.tgt e},
        S.edgeCap H e * |ζ {H.graph.src e} - ζ {H.graph.tgt e}| +
      ∑ e with p {H.graph.src e} ∧ p {H.graph.tgt e},
        S.edgeCap H e * |ζ {H.graph.src e} - ζ {H.graph.tgt e}| ≤
      ∑ e, S.edgeCap H e * |ζ {H.graph.src e} - ζ {H.graph.tgt e}| := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ =>
      key _ _ _ (mul_nonneg (edgeCap_nonneg e) (abs_nonneg _))
  have hl : ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C ∧ ¬p C ∧ ¬p C',
        S.linkCap H C * |ζ C - ζ C'| +
      ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C ∧ p C ∧ p C',
        S.linkCap H C * |ζ C - ζ C'| ≤
      ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C, S.linkCap H C * |ζ C - ζ C'| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun C _ => ?_
    have hr : ∀ (r : Finset V → Prop) (g : Finset V → ℝ)
        [DecidablePred fun C' => S.IsParent C' C ∧ r C'],
        ∑ C' ∈ S.nodes with S.IsParent C' C ∧ r C', g C' =
          ∑ C' ∈ S.nodes with S.IsParent C' C, if r C' then g C' else 0 := by
      intro r g _
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C' _ => ?_
      by_cases h1 : S.IsParent C' C <;> by_cases h2 : r C' <;> simp [h1, h2]
    rw [hr (fun C' => ¬p C ∧ ¬p C'), hr (fun C' => p C ∧ p C'), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun C' _ =>
      key _ _ _ (mul_nonneg (linkCap_nonneg C) (abs_nonneg _))
  linarith

theorem networkVariation_nonneg (p : Finset V → Prop) (ζ : Finset V → ℝ) :
    0 ≤ S.networkVariation H p ζ :=
  add_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (edgeCap_nonneg e) (abs_nonneg _))
    (Finset.sum_nonneg fun C _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (linkCap_nonneg C) (abs_nonneg _))

/-- If all prices are one, the variation is zero. -/
theorem networkVariation_const (p : Finset V → Prop) (c : ℝ) :
    S.networkVariation H p (fun _ => c) = 0 := by
  simp [networkVariation]

theorem copyPrice_nonneg {z : ℕ → Finset V → ℝ} (hz : ∀ j C, 0 ≤ z j C) (C : Finset V) :
    0 ≤ S.copyPrice z C := by
  unfold copyPrice
  split_ifs
  · exact hz _ _
  · exact le_rfl

end SplitData

/-- `t'(v)`: the weight of the edges at `v` that one split with the flow `f` separates. -/
noncomputable def splitDegree (H : CutGraph V E) (cand : Setoid V) (f : SplitFlow V E) (v : V) : ℕ :=
  H.weightOf fun e => H.IsEnd e v ∧ cand (H.graph.src e) (H.graph.tgt e) ∧
    ¬(f.low {H.graph.src e} ↔ f.low {H.graph.tgt e})

/-- The sum of the two inequalities of Lemma 8.9 for a round, without the first sums on the left. -/
theorem round_balance {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) {cand : Setoid V} {isLeft : V → Bool} {f : SplitFlow V E}
    (hf : (roundData H P i cand isLeft).IsSplit H f) (ζ : Finset V → ℝ) (hζ : ∀ C, 0 ≤ ζ C) :
    3 / 4 * (H.Λ * ∑ v, (splitDegree H cand f v : ℝ) * ζ {v}) ≤
      5 / 4 * (∑ v, (H.crossing (P i) v : ℝ) * ζ {v} +
        (roundData H P i cand isLeft).networkVariation H (fun _ => True) ζ) := by
  obtain ⟨h1, h2⟩ := lemma_8_9 hH (roundData_isValid hH hP cand isLeft) hf ζ hζ
  have h3 := SplitData.networkVariation_add_le (H := H) (S := roundData H P i cand isLeft) f.low ζ
  set S := roundData H P i cand isLeft with hS
  have ha : 0 ≤ ∑ v with ¬f.low {v}, (S.νL v : ℝ) * ζ {v} :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hζ _)
  have hb : 0 ≤ ∑ v with f.low {v}, (S.νR v : ℝ) * ζ {v} :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hζ _)
  have hc : ∑ v with ¬f.low {v}, (S.νR v : ℝ) * ζ {v} + ∑ v with f.low {v}, (S.νL v : ℝ) * ζ {v} ≤
      ∑ v, (H.crossing (P i) v : ℝ) * ζ {v} := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => f.low {v})
      fun v => (H.crossing (P i) v : ℝ) * ζ {v}, add_comm]
    have hR : ∀ v, S.νR v ≤ H.crossing (P i) v := fun v => by
      simp only [hS, roundData]; split_ifs <;> simp
    have hL : ∀ v, S.νL v ≤ H.crossing (P i) v := fun v => by
      simp only [hS, roundData]; split_ifs <;> simp
    exact add_le_add
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hL v)) (hζ _))
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hR v)) (hζ _))
  have hd : ∑ v with ¬f.low {v}, (H.Λ : ℝ) * (splitDegree H cand f v : ℝ) * ζ {v} +
      ∑ v with f.low {v}, (H.Λ : ℝ) * (splitDegree H cand f v : ℝ) * ζ {v} =
      H.Λ * ∑ v, (splitDegree H cand f v : ℝ) * ζ {v} := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  change 3 / 4 * (_ + ∑ v with ¬f.low {v}, (H.Λ : ℝ) * (splitDegree H cand f v : ℝ) * ζ {v}) ≤ _
    at h1
  change 3 / 4 * (_ + ∑ v with f.low {v}, (H.Λ : ℝ) * (splitDegree H cand f v : ℝ) * ζ {v}) ≤ _
    at h2
  linarith

/-- One round separates edges of total degree at most `(2 / Λ) d(V)`. -/
theorem sum_splitDegree_le {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) {cand : Setoid V} {isLeft : V → Bool} {f : SplitFlow V E}
    (hf : (roundData H P i cand isLeft).IsSplit H f) :
    ∑ v, (splitDegree H cand f v : ℝ) ≤ 2 * (∑ v, (H.crossing (P i) v : ℝ)) / H.Λ := by
  have h := round_balance hH hP hf (fun _ => 1) fun _ => zero_le_one
  have hΛ : (0 : ℝ) < H.Λ := by exact_mod_cast (by have := hH.Λ_ge; omega : 0 < H.Λ)
  have hd : (0 : ℝ) ≤ ∑ v, (H.crossing (P i) v : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  simp only [mul_one, SplitData.networkVariation_const, add_zero] at h
  rw [le_div_iff₀ hΛ]
  linarith

/-- The prices that are one on the subtree of the group `C` of level `j`, and zero elsewhere. -/
noncomputable def subtreePrice (C : Finset V) (j : ℕ) : ℕ → Finset V → ℝ :=
  fun j' D => if j' ≤ j ∧ D ⊆ C then 1 else 0

omit [Fintype E] in
theorem subtreePrice_vertices {H : CutGraph V E} {P : ℕ → Setoid V} {i j : ℕ}
    (hP : IsSequence H P i) (hj : 1 ≤ j) (C : Finset V) (v : V) :
    atVertices P i (subtreePrice C j) v = if v ∈ C then 1 else 0 := by
  have h : group P i 1 v = {v} :=
    SplitData.group_one (S := ⟨P, i, ⊤, 0, 0, 0⟩) hP.bot hP.i_range.1 v
  simp [atVertices, subtreePrice, h, hj]

/-- For these prices only the link above `C` has a price difference. -/
theorem subtreePrice_forest {H : CutGraph V E} {P : ℕ → Setoid V} {i j : ℕ} {v₀ : V} :
    forestVariation H P i (subtreePrice (group P i j v₀) j) ≤ H.cut (group P i j v₀) := by
  set C := group P i j v₀ with hC
  have hsub : ∀ l ≤ j, ∀ v, group P i l v ⊆ C ↔ v ∈ C := fun l hl v =>
    ⟨fun h => h (self_mem_group v), fun h => by
      rw [hC, ← group_eq_of_mem h]; exact group_mono hl v⟩
  have hcut : (0 : ℝ) ≤ H.cut C := Nat.cast_nonneg _
  calc _ ≤ ∑ l ∈ Finset.Ico 1 i, if l = j then (H.cut C : ℝ) else 0 := by
        refine Finset.sum_le_sum fun l _ => ?_
        calc _ ≤ ∑ D ∈ groupsAt P i l, if D = C then (if l = j then (H.cut C : ℝ) else 0) else 0 := by
              refine Finset.sum_le_sum fun D hD => ?_
              obtain ⟨v, rfl⟩ := mem_groupsAt.1 hD
              rw [parentGroup]
              unfold subtreePrice
              rcases lt_trichotomy l j with h | h | h
              · -- Below `C`: both groups of `v` lie in `C`, or none does.
                have h1 : l ≤ j := h.le
                have h2 : l + 1 ≤ j := h
                simp only [h1, h2, true_and, hsub l h1, hsub (l + 1) h2, sub_self, abs_zero,
                  mul_zero]
                split_ifs <;> first | exact hcut | exact le_rfl
              · subst h
                by_cases hv : v ∈ C
                · rw [ite_eq_left (group_eq_of_mem hv)]
                  simp [group_eq_of_mem hv, ← hC]
                · have h1 : ¬group P i l v ⊆ C := fun h => hv ((hsub l le_rfl v).1 h)
                  have h2 : group P i l v ≠ C := fun h => h1 h.subset
                  simp [h1, h2]
              · have h1 : ¬l ≤ j := by omega
                have h2 : ¬l + 1 ≤ j := by omega
                simp only [h1, h2, false_and, ite_false, sub_self, abs_zero, mul_zero]
                split_ifs <;> first | exact hcut | exact le_rfl
          _ ≤ _ := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> first | exact hcut | exact le_rfl
    _ ≤ _ := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> first | exact hcut | exact le_rfl

/-- One round separates at most `5 w(∂C)` of the weight at a group `C`. -/
theorem sum_splitDegree_group_le {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) {cand : Setoid V} {isLeft : V → Bool} {f : SplitFlow V E}
    (hf : (roundData H P i cand isLeft).IsSplit H f) {j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) (v₀ : V) :
    ∑ v ∈ group P i j v₀, splitDegree H cand f v ≤ 5 * H.cut (group P i j v₀) := by
  have hF := subtreePrice_forest (H := H) (P := P) (i := i) (j := j) (v₀ := v₀)
  have hd := sum_crossing_group_le hH hji (P := P) v₀
  set C := group P i j v₀
  set S := roundData H P i cand isLeft with hS
  have hz : ∀ l D, 0 ≤ subtreePrice C j l D := fun l D => by
    unfold subtreePrice; split_ifs <;> norm_num
  have hv : ∀ v, S.copyPrice (subtreePrice C j) {v} = if v ∈ C then 1 else 0 := fun v =>
    (SplitData.copyPrice_singleton (S := S) hP.bot hP.i_range.1 _ v).trans
      (subtreePrice_vertices hP hj C v)
  have h := round_balance hH hP hf _ (SplitData.copyPrice_nonneg (S := S) hz)
  have hG := lemma_8_12 hH hP cand isLeft (subtreePrice C j)
  rw [← hS] at h hG
  simp only [hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] at h
  -- `p(ẑ) ≤ 2 w(∂C)`.
  have hvar : H.variation (atVertices P i (subtreePrice C j)) = H.cut C := by
    rw [CutGraph.cut, CutGraph.weightOf_cast]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [subtreePrice_vertices hP hj, subtreePrice_vertices hP hj]
    by_cases h1 : H.graph.src e ∈ C <;> by_cases h2 : H.graph.tgt e ∈ C <;> simp [h1, h2]
  have hQ : (1 : ℝ) ≤ H.Q₀ := by exact_mod_cast hH.Q₀_ge
  have hp : priceSize H P i (subtreePrice C j) ≤ 2 * H.cut C := by
    unfold priceSize
    have := (div_le_self (forestVariation_nonneg _) hQ).trans hF
    linarith
  have hΛ : (512 : ℝ) ≤ H.Λ := by exact_mod_cast hH.Λ_ge
  have hd' : ∑ v ∈ C, (H.crossing (P i) v : ℝ) ≤ H.cut C := by exact_mod_cast hd
  have hcut : (0 : ℝ) ≤ H.cut C := Nat.cast_nonneg _
  have h1 : (H.Λ : ℝ) * priceSize H P i (subtreePrice C j) ≤ H.Λ * (2 * H.cut C) := by gcongr
  have h2 : (H.cut C : ℝ) ≤ H.Λ * H.cut C := le_mul_of_one_le_left hcut (by linarith)
  have h3 : (H.Λ : ℝ) * ∑ v ∈ C, (splitDegree H cand f v : ℝ) ≤ H.Λ * (5 * H.cut C) := by linarith
  have h4 := le_of_mul_le_mul_left h3 (by linarith)
  exact_mod_cast h4

omit [Fintype V] in
/-- An edge that is separated stays separated, so `t` grows by at most `t'` in a round. -/
theorem crossing_children_le {H : CutGraph V E} {P : ℕ → Setoid V} {i : ℕ} (cand : Setoid V)
    (isLeft : V → Bool) (f : SplitFlow V E) (v : V) :
    H.crossing ((roundData H P i cand isLeft).children f) v ≤
      H.crossing cand v + splitDegree H cand f v := by
  refine H.weightOf_le_add fun e he => ?_
  by_cases h : cand (H.graph.src e) (H.graph.tgt e)
  · exact .inr ⟨he.1, h, fun h' => he.2 ⟨h, h'⟩⟩
  · exact .inl ⟨he.1, h⟩

/-- **Lemma 8.13.** After `m'` rounds from the single candidate `V`, `t(V) ≤ 2 m' d(V) / Λ`, and
`t(C) ≤ 5 m' w(∂C)` for every group `C` of `ℱ_i`. -/
theorem lemma_8_13 {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) {m' : ℕ} {cand : Setoid V} (hc : IsAfterRounds H P i m' cand) :
    (∑ v, (H.crossing cand v : ℝ) ≤ 2 * m' * (∑ v, (H.crossing (P i) v : ℝ)) / H.Λ) ∧
    ∀ j, 1 ≤ j → j ≤ i → ∀ C ∈ groupsAt P i j, ∑ v ∈ C, H.crossing cand v ≤ 5 * m' * H.cut C := by
  induction hc with
  | zero =>
    have h : ∀ v, H.crossing (⊤ : Setoid V) v = 0 := fun v => by
      simp [CutGraph.crossing, CutGraph.weightOf]
    simp [h]
  | @succ r cand cand' _ h' ih =>
    obtain ⟨isLeft, f, hf, rfl⟩ := h'
    constructor
    · have h1 : ∑ v, (H.crossing ((roundData H P i cand isLeft).children f) v : ℝ) ≤
          ∑ v, (H.crossing cand v : ℝ) + ∑ v, (splitDegree H cand f v : ℝ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun v _ => by exact_mod_cast crossing_children_le cand isLeft f v
      have h2 := sum_splitDegree_le hH hP hf
      have h3 := ih.1
      push_cast
      calc _ ≤ _ := h1
        _ ≤ _ := add_le_add h3 h2
        _ = _ := by ring
    · intro j hj hji C hC
      have h3 := ih.2 j hj hji C hC
      obtain ⟨v₀, rfl⟩ := mem_groupsAt.1 hC
      have h2 := sum_splitDegree_group_le hH hP hf hj hji v₀
      have h1 := Finset.sum_le_sum fun v (_ : v ∈ group P i j v₀) =>
        crossing_children_le (H := H) (P := P) (i := i) cand isLeft f v
      rw [Finset.sum_add_distrib] at h1
      linarith

end MinCostFlowRandomizedNearLinear
