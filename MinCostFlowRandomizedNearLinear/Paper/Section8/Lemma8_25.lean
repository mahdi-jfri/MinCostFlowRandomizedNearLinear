module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_18
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_19
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_23.Prices

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace Lemma8_25

open Lemma8_17 Lemma8_19_transitions Lemma8_23

/-- A sum over the vertices with the degrees of a partition is a sum over the edges that cross it. -/
theorem sum_crossing_mul (H : CutGraph V E) (Q : Setoid V) (g : V → ℝ) :
    ∑ v, (H.crossing Q v : ℝ) * g v = ∑ e, open scoped Classical in
      if Q (H.graph.src e) (H.graph.tgt e) then 0
      else (H.w e : ℝ) * (g (H.graph.src e) + g (H.graph.tgt e)) := by
  classical
  simp only [CutGraph.crossing, weightOf_eq, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hQ : Q (H.graph.src e) (H.graph.tgt e)
  · simp [hQ]
  · have hne : H.graph.src e ≠ H.graph.tgt e := fun h => hQ (h ▸ Q.refl _)
    have hand : ∀ v, (H.IsEnd e v ∧ ¬Q (H.graph.src e) (H.graph.tgt e)) ↔ H.IsEnd e v :=
      fun v => and_iff_left hQ
    have h : ∀ v, (((if H.IsEnd e v then H.w e else 0 : ℕ) : ℝ) *
        g v) = (if H.graph.src e = v then (H.w e : ℝ) * g v else 0) +
          if H.graph.tgt e = v then (H.w e : ℝ) * g v else 0 := by
      intro v
      by_cases h1 : H.graph.src e = v
      · have h2 : H.graph.tgt e ≠ v := fun h2 => hne (h1.trans h2.symm)
        simp [CutGraph.IsEnd, h1, h2]
      · by_cases h2 : H.graph.tgt e = v <;> simp [CutGraph.IsEnd, h1, h2]
    simp only [hand, h]
    rw [ite_eq_right hQ, Finset.sum_add_distrib]
    simp [mul_add]

section Pieces

variable {H : CutGraph V E} {𝓡 : TreeRules H} (o : Outcome H) (z : V → ℝ) {i : ℕ}

theorem degree_nonneg (i : ℕ) (v : V) : 0 ≤ 𝓡.degree o i v := Nat.cast_nonneg _

theorem y_nonneg (i : ℕ) (v : V) : 0 ≤ 𝓡.y o z i v := by
  unfold TreeRules.y
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem y_high (hi : 1 ≤ i) {v : V} (h : 𝓡.High o i v) :
    𝓡.y o z i v = |z v - mean 𝓡 o z i v| := by
  simp only [TreeRules.y, h, ite_true, f_succ_high o z hi h]

theorem y_low {v : V} (h : ¬𝓡.High o i v) : 𝓡.y o z i v = 0 := by
  simp only [TreeRules.y, h, ite_false]

theorem y_of_top (h : 𝓡.partsOf o i i = ⊤) (v : V) : 𝓡.y o z i v = 0 :=
  y_low o z (not_high_of_top o h v)

/-- "For every number `c` we have `d_i(T) |c_T - c| ≤ ∑_{v ∈ T} d_i(v) |z_v - c|`, so
`∑_{v ∈ T} d_i(v) |z_v - c_T| ≤ 2 ∑_{v ∈ T} d_i(v) |z_v - c|`." -/
theorem sum_abs_sub_average_le (T : Finset V) (d x : V → ℝ) (hd : ∀ v, 0 ≤ d v)
    (h0 : ∑ v ∈ T, d v ≠ 0) (c : ℝ) :
    ∑ v ∈ T, d v * |x v - (∑ v ∈ T, d v * x v) / ∑ v ∈ T, d v| ≤ 2 * ∑ v ∈ T, d v * |x v - c| := by
  set D := ∑ v ∈ T, d v with hD
  set m := (∑ v ∈ T, d v * x v) / D with hm
  have hDpos : 0 < D := lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hd v) (Ne.symm h0)
  have h1 : D * |m - c| ≤ ∑ v ∈ T, d v * |x v - c| := by
    have : D * (m - c) = ∑ v ∈ T, d v * (x v - c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hD]
      rw [hm, mul_div_cancel₀ _ h0]
    have h2 : D * |m - c| = |D * (m - c)| := by rw [abs_mul, abs_of_pos hDpos]
    rw [h2, this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_of_nonneg (hd v)]
  calc ∑ v ∈ T, d v * |x v - m| ≤ ∑ v ∈ T, (d v * |x v - c| + d v * |m - c|) :=
        Finset.sum_le_sum fun v _ => by
          rw [← mul_add, abs_sub_comm m c]
          exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hd v)
    _ = ∑ v ∈ T, d v * |x v - c| + D * |m - c| := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ _ := by linarith

/-- Part (a). -/
theorem part_a (hi : 1 ≤ i) : ∑ v, 𝓡.degree o i v * 𝓡.y o z i v ≤ 2 * 𝓡.μ o z i := by
  classical
  by_cases htop : 𝓡.partsOf o i i = ⊤
  · simp [TreeRules.μ, htop, y_of_top o z htop]
  · simp only [TreeRules.μ, htop, ite_false]
    set C := 𝓡.candidates (𝓡.partsOf o i) i (o.value i) with hC
    rw [← div_le_iff₀' two_pos, distToConst]
    have : Nonempty { c : V → ℝ // ∀ v v', C v v' → c v = c v' } := ⟨⟨fun _ => 0, fun _ _ _ => rfl⟩⟩
    refine le_ciInf fun ⟨c, hc⟩ => ?_
    rw [div_le_iff₀' two_pos]
    -- Sum over the candidates.
    have hmaps : ∀ v ∈ (Finset.univ : Finset V), block C v ∈ Finset.univ.image (block C) :=
      fun v _ => Finset.mem_image_of_mem _ (Finset.mem_univ v)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hT
    have hfib : (Finset.univ.filter fun v => block C v = block C u) = block C u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h ▸ ?_, fun h => ?_⟩
      · simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
        exact C.refl v
      · simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact (block_eq h).symm
    rw [hfib]
    have hmem : ∀ v ∈ block C u, C u v := fun v hv => by simpa [block] using hv
    by_cases h0 : ∑ v ∈ block C u, 𝓡.degree o i v = 0
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => degree_nonneg o i v).mp h0
      rw [Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_mul]]
      exact mul_nonneg two_pos.le (Finset.sum_nonneg fun v _ => by positivity)
    · refine le_trans ?_ ((sum_abs_sub_average_le (block C u) (𝓡.degree o i) z (degree_nonneg o i) h0
        (c u)).trans_eq ?_)
      · refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (degree_nonneg o i v)
        by_cases hv' : 𝓡.High o i v
        · rw [y_high o z hi hv', ← mean_congr o z (hmem v hv), mean]
          simp only [← hC, h0, ite_false]
          exact le_rfl
        · rw [y_low o z hv']
          exact abs_nonneg _
      · congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hc u v (hmem v hv)]
        rfl

/-- Part (c). -/
theorem part_c (hi : 1 ≤ i) :
    H.variation (𝓡.y o z i) ≤ H.variation z + ∑ v, 𝓡.degree o (i + 1) v * 𝓡.y o z i v := by
  classical
  have h := sum_crossing_mul H (𝓡.partsOf o (i + 1) (i + 1)) (𝓡.y o z i)
  unfold TreeRules.degree
  rw [h, CutGraph.variation, CutGraph.variation, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hw : (0 : ℝ) ≤ H.w e := Nat.cast_nonneg _
  split_ifs with hQ
  · rw [add_zero]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rcases block_cases o hi hQ with ⟨h1, h2, h3⟩ | ⟨h1, h2, _⟩
    · rw [y_high o z hi h1, y_high o z hi h2, mean_congr o z h3]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
      congr 1
      ring
    · rw [y_low o z h1, y_low o z h2, sub_zero, abs_zero]
      exact abs_nonneg _
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hw
    have h1 := y_nonneg (𝓡 := 𝓡) o z i (H.graph.src e)
    have h2 := y_nonneg (𝓡 := 𝓡) o z i (H.graph.tgt e)
    have h3 := abs_nonneg (z (H.graph.src e) - z (H.graph.tgt e))
    rw [abs_le]
    constructor <;> linarith

end Pieces

section Network

variable (S : SplitData V) {H : CutGraph V E}

theorem edgeCap_nonneg (e : E) : 0 ≤ S.edgeCap H e := by
  unfold SplitData.edgeCap
  split_ifs <;> positivity

theorem linkCap_nonneg (C : Finset V) : 0 ≤ S.linkCap H C := by
  unfold SplitData.linkCap
  split_ifs <;> positivity

/-- A node of the network is not empty and lies in one candidate. -/
theorem node_spec {C : Finset V} (hC : C ∈ S.nodes) : C.Nonempty ∧ ∃ v, ∀ u ∈ C, S.cand v u := by
  classical
  simp only [SplitData.nodes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hC
  obtain ⟨j, _, v, rfl⟩ := hC
  refine ⟨⟨v, Finset.mem_inter.mpr ⟨Lemma8_23.self_mem_group S.P S.i j v, ?_⟩⟩, v, fun u hu => ?_⟩
  · simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
    exact S.cand.refl v
  · simpa [block] using (Finset.mem_inter.mp hu).2

/-- The price of a vertex in its copy is its price at level `1`. -/
theorem copyPrice_vertex (hbot : S.P 1 = ⊥) (hi : 1 ≤ S.i) (z : ℕ → Finset V → ℝ) (v : V) :
    S.copyPrice z {v} = z 1 {v} := by
  classical
  have hv : v ∈ block S.cand v := by
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
    exact S.cand.refl v
  have h1 : ∃ v', 1 ≤ 1 ∧ 1 ≤ S.i ∧ v' ∈ ({v} : Finset V) ∧
      group S.P S.i 1 v' ∩ block S.cand v' = {v} := by
    refine ⟨v, le_rfl, hi, Finset.mem_singleton_self v, ?_⟩
    rw [group_one _ _ hbot hi]
    exact Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv)
  have h : ∃ j v', 1 ≤ j ∧ j ≤ S.i ∧ v' ∈ ({v} : Finset V) ∧
      group S.P S.i j v' ∩ block S.cand v' = {v} := ⟨1, h1⟩
  have hfind : Nat.find h = 1 := by
    refine le_antisymm (Nat.find_min' h h1) ?_
    obtain ⟨_, h2, _⟩ := Nat.find_spec h
    exact h2
  have hch : Classical.choose (Nat.find_spec h) = v :=
    Finset.mem_singleton.mp (Classical.choose_spec (Nat.find_spec h)).2.2.1
  rw [SplitData.copyPrice, dite_eq_left h, hch, hfind, group_one _ _ hbot hi]

/-- "Taking absolute differences from a constant does not increase price differences inside a copy." The
constant `m` may depend on the candidate. -/
theorem networkVariation_abs_le {first : Finset V → V} (hfirst : ∀ C : Finset V, C.Nonempty → first C ∈ C)
    (ζ : Finset V → ℝ) (m : V → ℝ) (hm : ∀ v v', S.cand v v' → m v = m v') :
    S.networkVariation H (fun _ => True) (fun C => |ζ C - m (first C)|) ≤
      S.networkVariation H (fun _ => True) ζ := by
  classical
  have key : ∀ C C', m (first C) = m (first C') →
      |(|ζ C - m (first C)| - |ζ C' - m (first C')|)| ≤ |ζ C - ζ C'| := by
    intro C C' h
    rw [h]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    congr 1
    ring
  have hsingle : ∀ v, first {v} = v := fun v =>
    Finset.mem_singleton.mp (hfirst {v} (Finset.singleton_nonempty v))
  unfold SplitData.networkVariation
  refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun C hC =>
    Finset.sum_le_sum fun C' hC' => ?_)
  · by_cases he : S.cand (H.graph.src e) (H.graph.tgt e)
    · refine mul_le_mul_of_nonneg_left (key _ _ ?_) (edgeCap_nonneg S e)
      rw [hsingle, hsingle, hm _ _ he]
    · simp [SplitData.edgeCap, he]
  · simp only [Finset.mem_filter] at hC'
    obtain ⟨hC', hpar, _⟩ := hC'
    refine mul_le_mul_of_nonneg_left (key _ _ ?_) (linkCap_nonneg S C)
    obtain ⟨hne', v, hv⟩ := node_spec S hC'
    have h1 := hv _ (hpar.2.2.1.1 (hfirst C (node_spec S hC).1))
    have h2 := hv _ (hfirst C' hne')
    exact hm _ _ (S.cand.trans (S.cand.symm h1) h2)

end Network

/-- Part (b). -/
theorem part_b {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H)
    (z : V → ℝ) {i : ℕ} (hi : 1 ≤ i) (hi' : i < H.κ₀) :
    ∑ v, 𝓡.degree o (i + 1) v * 𝓡.y o z i v ≤ 1 / 8 * ∑ v, 𝓡.degree o i v * 𝓡.y o z i v +
      3 * priceSizeΛ H (𝓡.partsOf o i) i (𝓡.zhat o z) := by
  classical
  by_cases htop : 𝓡.partsOf o i i = ⊤
  · simp only [y_of_top o z htop, mul_zero, Finset.sum_const_zero, zero_add]
    have h1 := variation_nonneg (H := H) (atVertices (𝓡.partsOf o i) i (𝓡.zhat o z))
    have h2 := Lemma8_23.forestVariation_nonneg (𝓡.partsOf o i) i H (𝓡.zhat o z)
    unfold priceSizeΛ
    positivity
  have hP : IsSequence H (𝓡.partsOf o i) i := parts_isSequence o.value hi (hi'.le.trans hH.κ₀_le)
  have hc := candidates_isAfterRounds hH h𝓡 hP (o.value i)
  have hf := lastFlow_isSplit hH h𝓡 hP (o.value i)
  set S := lastData H (𝓡.partsOf o i) i (𝓡.candidates (𝓡.partsOf o i) i (o.value i)) with hS
  -- The prices `|ẑ - f_{i+1}[T ∩ V_hi]|`.
  let ζ : Finset V → ℝ := fun C => |S.copyPrice (𝓡.zhat o z) C - mean 𝓡 o z i (𝓡.first C)|
  have hζ : ∀ v, 𝓡.High o i v → ζ {v} = 𝓡.y o z i v := by
    intro v hv
    have h1 : 𝓡.first {v} = v :=
      Finset.mem_singleton.mp (h𝓡.first_mem {v} (Finset.singleton_nonempty v))
    simp only [ζ]
    rw [copyPrice_vertex S hP.bot hi, y_high o z hi hv, TreeRules.zhat, h1]
    rfl
  have h19 := (lemma_8_19 hH hP hc hf (next_isNextPartition htop (o.value i))).1 ζ
    fun C => abs_nonneg _
  have h18 := lemma_8_18 hH hP hc (𝓡.zhat o z)
  have hG := networkVariation_abs_le (H := H) S h𝓡.first_mem (S.copyPrice (𝓡.zhat o z))
    (mean 𝓡 o z i) fun v v' h => mean_congr o z h
  have hsum : ∀ Q : Setoid V, ∑ v with ¬(𝓡.lastFlow (𝓡.partsOf o i) i (o.value i)).low {v},
      (H.crossing Q v : ℝ) * ζ {v} = ∑ v, (H.crossing Q v : ℝ) * 𝓡.y o z i v := by
    intro Q
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hiff := isHigh_iff (𝓡 := 𝓡) htop (o.value i) v
    split_ifs with h
    · rw [y_low o z fun h' => hiff.mp h' h, mul_zero]
    · rw [hζ v (hiff.mpr h)]
  rw [hsum, hsum, ← partsOf_succ_self o hi] at h19
  change ∑ v, 𝓡.degree o (i + 1) v * 𝓡.y o z i v ≤ 1 / 8 * ∑ v, 𝓡.degree o i v * 𝓡.y o z i v + _ at h19
  have h18' : S.networkVariation H (fun _ => True) (S.copyPrice (𝓡.zhat o z)) ≤
    16 * priceSizeΛ H (𝓡.partsOf o i) i (𝓡.zhat o z) := h18
  linarith

end Lemma8_25

section Results

variable {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H)

include hH h𝓡

variable (z : V → ℝ) {i : ℕ} (hi : 1 ≤ i)

include hi

/-- **Lemma 8.25.** (a) `d_iᵀ y_i ≤ 2 μ_i`, (b) `d_{i+1}ᵀ y_i ≤ (1/8) d_iᵀ y_i + 3 p_Λ(ẑ_i)`, and (c)
`|y_i|_H ≤ |z|_H + d_{i+1}ᵀ y_i`. -/
theorem lemma_8_25 (hi' : i < H.κ₀) :
    ∑ v, 𝓡.degree o i v * 𝓡.y o z i v ≤ 2 * 𝓡.μ o z i ∧
    ∑ v, 𝓡.degree o (i + 1) v * 𝓡.y o z i v ≤ 1 / 8 * ∑ v, 𝓡.degree o i v * 𝓡.y o z i v +
      3 * priceSizeΛ H (𝓡.partsOf o i) i (𝓡.zhat o z) ∧
    H.variation (𝓡.y o z i) ≤ H.variation z + ∑ v, 𝓡.degree o (i + 1) v * 𝓡.y o z i v :=
  ⟨Lemma8_25.part_a o z hi, Lemma8_25.part_b hH h𝓡 o z hi hi', Lemma8_25.part_c o z hi⟩

end Results

end MinCostFlowRandomizedNearLinear
