module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_21
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_26

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace Lemma8_27

open Lemma8_17 Lemma8_19_transitions Lemma8_23 Lemma8_25 Lemma8_26

variable {H : CutGraph V E} {𝓡 : TreeRules H} (o : Outcome H) (z : V → ℝ) {i : ℕ}

open scoped Classical in
/-- The variation on the forest as a sum over levels and vertices. -/
theorem forestVariation_vertices (P : ℕ → Setoid V) (i : ℕ) (x : ℕ → Finset V → ℝ) :
    forestVariation H P i x = ∑ j ∈ Finset.Ico 1 i, ∑ v, (leaving H (group P i j v) v : ℝ) *
      |x j (group P i j v) - x (j + 1) (group P i (j + 1) v)| := by
  rw [forestVariation]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_groups_eq H P i j fun C => |x j C - x (j + 1)
    (Finset.univ.filter fun v' => ∃ v ∈ C, v' ∈ group P i (j + 1) v)|]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [parent_group]

open scoped Classical in
/-- The value of the extension of `y_j` at the level `l`: `|f_l - f_{j+1}|` below the high vertices of
transition `j`, and zero at the other nodes. -/
noncomputable def ext (𝓡 : TreeRules H) (o : Outcome H) (z : V → ℝ) (j l : ℕ) (v : V) : ℝ :=
  if l ≤ j ∧ 𝓡.High o j v then |𝓡.f o z l v - 𝓡.f o z (j + 1) v| else 0

/-- The sum `Ŷ` of the extensions, as prices on the nodes of `ℱ_i`. -/
noncomputable def Yhat (𝓡 : TreeRules H) (o : Outcome H) (z : V → ℝ) (i l : ℕ) (C : Finset V) : ℝ :=
  ∑ j ∈ Finset.Ico 1 i, ext 𝓡 o z j l (𝓡.first C)

theorem ext_nonneg (j l : ℕ) (v : V) : 0 ≤ ext 𝓡 o z j l v := by
  unfold ext
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem ext_zero {j l : ℕ} (h : ¬l ≤ j) (v : V) : ext 𝓡 o z j l v = 0 := by
  simp only [ext, h, false_and, ite_false]

/-- "This upper group is contained in a block of `𝒫_{j+1}`, so it consists of high vertices or of low
vertices of transition `j`." So the price of a node does not depend on the vertex. -/
theorem ext_congr {j l : ℕ} (hl : 1 ≤ l) {v v' : V}
    (hlv : l ≤ j → 𝓡.partsOf o l l v v') (hjv : l ≤ j → 𝓡.partsOf o (j + 1) (j + 1) v v') :
    ext 𝓡 o z j l v = ext 𝓡 o z j l v' := by
  by_cases h : l ≤ j
  · have hj := hl.trans h
    have hhigh : 𝓡.High o j v ↔ 𝓡.High o j v' := by
      rcases block_cases o hj (hjv h) with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact iff_of_true h1 h2
      · exact iff_of_false h1 h2
    by_cases h' : 𝓡.High o j v'
    · simp only [ext, h, h', hhigh.mpr h', and_self, ite_true, f_congr o z hl (hlv h),
        f_congr o z (Nat.le_add_left 1 j) (hjv h)]
    · simp only [ext, h', mt hhigh.mp h', and_false, ite_false]
  · rw [ext_zero o z h, ext_zero o z h]

theorem Yhat_group (h𝓡 : 𝓡.IsValid) {l : ℕ} (hl : 1 ≤ l) (v : V) :
    Yhat 𝓡 o z i l (group (𝓡.partsOf o i) i l v) = ∑ j ∈ Finset.Ico 1 i, ext 𝓡 o z j l v := by
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
  have hmem := (Lemma8_23.mem_group _ _).mp (h𝓡.first_mem _ ⟨v, Lemma8_23.self_mem_group (𝓡.partsOf o i) i l v⟩)
  refine (ext_congr o z hl (fun h => ?_) (fun h => ?_)).symm
  · have := hmem l le_rfl (h.trans h2.le)
    rwa [partsOf_eq o hl (h.trans h2.le)] at this
  · have := hmem (j + 1) (by omega) h2
    rwa [partsOf_eq o (by omega) h2] at this

/-- "On `V`, at level `1`, this is `y_j`." -/
theorem ext_one {j : ℕ} (hj : 1 ≤ j) (v : V) : ext 𝓡 o z j 1 v = 𝓡.y o z j v := by
  by_cases h : 𝓡.High o j v
  · simp only [ext, TreeRules.y, hj, h, and_self, ite_true, f_one]
  · simp only [ext, TreeRules.y, h, and_false, ite_false]

/-- "On a link between the levels `l` and `l + 1` the price difference is at most `|f_{l+1} - f_l|`." -/
theorem ext_link (j l : ℕ) (v : V) :
    |ext 𝓡 o z j l v - ext 𝓡 o z j (l + 1) v| ≤ |𝓡.f o z (l + 1) v - 𝓡.f o z l v| := by
  by_cases hhigh : 𝓡.High o j v
  · rcases Nat.lt_trichotomy l j with h | rfl | h
    · have h1 : l ≤ j := h.le
      have h2 : l + 1 ≤ j := h
      simp only [ext, h1, h2, hhigh, and_self, ite_true]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
      rw [abs_sub_comm (𝓡.f o z (l + 1) v)]
      congr 1
      ring
    · rw [ext_zero o z (show ¬l + 1 ≤ l by omega), sub_zero, abs_of_nonneg (ext_nonneg o z l l v),
        abs_sub_comm (𝓡.f o z (l + 1) v)]
      simp only [ext, le_refl, hhigh, and_self, ite_true]
    · rw [ext_zero o z (by omega), ext_zero o z (by omega), sub_zero, abs_zero]
      exact abs_nonneg _
  · simp only [ext, hhigh, and_false, ite_false, sub_zero, abs_zero]
    exact abs_nonneg _

/-- "`Ŷ` has variation at most `(i-1) 𝒞_i` on `ℱ_i`." -/
theorem forestVariation_Yhat (h𝓡 : 𝓡.IsValid) (hi : 1 ≤ i) :
    forestVariation H (𝓡.partsOf o i) i (Yhat 𝓡 o z i) ≤ ((i : ℝ) - 1) * 𝓡.variationAt o z i := by
  rw [forestVariation_vertices, variationAt_eq o z h𝓡, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hl
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Yhat_group o z h𝓡 h1, Yhat_group o z h𝓡 (by omega), ← Finset.sum_sub_distrib, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => ext_link o z j l v).trans_eq ?_)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hi, Nat.cast_one]

theorem variation_sum_le (s : Finset ℕ) (x : ℕ → V → ℝ) :
    H.variation (fun v => ∑ j ∈ s, x j v) ≤ ∑ j ∈ s, H.variation (x j) := by
  unfold CutGraph.variation
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem atVertices_Yhat (h𝓡 : 𝓡.IsValid) :
    atVertices (𝓡.partsOf o i) i (Yhat 𝓡 o z i) = 𝓡.Y o z i := by
  funext v
  refine (Yhat_group o z h𝓡 le_rfl v).trans (Finset.sum_congr rfl fun j hj => ?_)
  exact ext_one o z (Finset.mem_Ico.mp hj).1 v

theorem priceSizeΛ_Yhat (h𝓡 : 𝓡.IsValid) (hi : 1 ≤ i) :
    priceSizeΛ H (𝓡.partsOf o i) i (Yhat 𝓡 o z i) ≤
      ∑ j ∈ Finset.Ico 1 i, H.variation (𝓡.y o z j) +
        H.Λ * ((i : ℝ) - 1) / H.Q₀ * 𝓡.variationAt o z i := by
  rw [priceSizeΛ, atVertices_Yhat o z h𝓡]
  refine add_le_add (variation_sum_le _ _) ?_
  calc (H.Λ : ℝ) * forestVariation H (𝓡.partsOf o i) i (Yhat 𝓡 o z i) / H.Q₀
      ≤ H.Λ * (((i : ℝ) - 1) * 𝓡.variationAt o z i) / H.Q₀ := by
        gcongr
        exact forestVariation_Yhat o z h𝓡 hi
    _ = _ := by ring

/-- "It suffices to bound `(d^new_i + d_{i+1} - d_i)ᵀ Y_i`." -/
theorem growth_le (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hi : 1 ≤ i) (hi' : i < H.κ₀) :
    ∑ v, (new 𝓡 o i v + 𝓡.degree o (i + 1) v - 𝓡.degree o i v) * 𝓡.Y o z i v ≤
      14 * (∑ j ∈ Finset.Ico 1 i, H.variation (𝓡.y o z j) +
        H.Λ * ((i : ℝ) - 1) / H.Q₀ * 𝓡.variationAt o z i) := by
  have hnonneg : 0 ≤ 14 * priceSizeΛ H (𝓡.partsOf o i) i (Yhat 𝓡 o z i) := by
    have h1 := variation_nonneg (H := H) (atVertices (𝓡.partsOf o i) i (Yhat 𝓡 o z i))
    have h2 := Lemma8_23.forestVariation_nonneg (𝓡.partsOf o i) i H (Yhat 𝓡 o z i)
    unfold priceSizeΛ
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (priceSizeΛ_Yhat o z h𝓡 hi) (by norm_num))
  by_cases htop : 𝓡.partsOf o i i = ⊤
  · -- "In an added transition all degrees are zero."
    have htop' := partsOf_top o hi (Nat.le_succ i) htop
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun v _ => ?_)) hnonneg
    have h1 : 𝓡.degree o i v = 0 := by rw [TreeRules.degree, htop, crossing_top, Nat.cast_zero]
    have h2 : 𝓡.degree o (i + 1) v = 0 := by
      rw [TreeRules.degree, htop', crossing_top, Nat.cast_zero]
    have h3 : new 𝓡 o i v = 0 := by
      have := newDegree_le (H := H) (𝓡.partsOf o i i) (𝓡.partsOf o (i + 1) (i + 1)) v
      rw [htop', crossing_top] at this
      rw [new, htop', Nat.le_zero.mp this, Nat.cast_zero]
    rw [h1, h2, h3]
    ring
  · have hP : IsSequence H (𝓡.partsOf o i) i := parts_isSequence o.value hi (hi'.le.trans hH.κ₀_le)
    have h := lemma_8_21 hH hP (candidates_isAfterRounds hH h𝓡 hP (o.value i))
      (lastFlow_isSplit hH h𝓡 hP (o.value i)) (next_isNextPartition htop (o.value i))
      (Yhat 𝓡 o z i) fun l C => Finset.sum_nonneg fun j _ => ext_nonneg o z j l _
    rw [atVertices_Yhat o z h𝓡, ← partsOf_succ_self o hi] at h
    exact h

end Lemma8_27

section Results

variable {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H)

include hH h𝓡

variable (z : V → ℝ) {i : ℕ} (hi : 1 ≤ i)

include hi

/-- **Lemma 8.27.** `Φ_{i+1} - Φ_i ≤ 28 (∑_{j<i} |y_j|_H + Λ (i-1) 𝒞_i / Q₀) + 2 (d_i + 2 d_{i+1})ᵀ y_i`. -/
theorem lemma_8_27 (hi' : i < H.κ₀) :
    𝓡.Φ o z (i + 1) - 𝓡.Φ o z i ≤
      28 * (∑ j ∈ Finset.Ico 1 i, H.variation (𝓡.y o z j) +
        H.Λ * ((i : ℝ) - 1) / H.Q₀ * 𝓡.variationAt o z i) +
      2 * ∑ v, (𝓡.degree o i v + 2 * 𝓡.degree o (i + 1) v) * 𝓡.y o z i v := by
  have h1 := (lemma_8_26 hH h𝓡 o z hi hi').2
  have h2 := Lemma8_27.growth_le o z hH h𝓡 hi hi'
  unfold Lemma8_26.new at h2
  linarith

end Results

end MinCostFlowRandomizedNearLinear
