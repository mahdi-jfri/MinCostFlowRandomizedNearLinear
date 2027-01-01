module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_12
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_13

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

section LastSplit

variable {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ} (hP : IsSequence H P i)
  {cand : Setoid V} (hc : IsAfterRounds H P i H.m cand)

include hH hP hc

/-- **Lemma 8.18.** In the last split of a transition, `𝒢(ẑ) ≤ 16 p_Λ(ẑ)`. -/
theorem lemma_8_18 (z : ℕ → Finset V → ℝ) :
    let S := lastData H P i cand
    S.networkVariation H (fun _ => True) (S.copyPrice z) ≤ 16 * priceSizeΛ H P i z := by
  intro S
  have hm := hH.m_pos
  have hQ : (0 : ℝ) < H.Q₀ := by exact_mod_cast hH.Q₀_ge
  have : Nonempty V := hH.nonempty
  refine (SplitData.networkVariation_le (H := H) (S := S) hP.bot hP.i_range.1 z
    (c := 2 * H.Λ) ?_).trans ?_
  · -- The copies of the link above `C` have total capacity at most `2 Λ w(∂C) / R`.
    intro j hj1 hj v
    have h1 := SplitData.sum_L_traces_le (H := H) (S := S) (group S.P S.i j v)
    have h2 : ∑ x ∈ group S.P S.i j v, H.crossing (P i) x ≤ H.cut (group S.P S.i j v) :=
      sum_crossing_group_le hH hj.le v
    have h3 : ∑ x ∈ group S.P S.i j v, H.crossing cand x ≤ 5 * H.m * H.cut (group S.P S.i j v) :=
      (lemma_8_13 hH hP hc).2 j hj1 hj.le _ (group_mem_groupsAt v)
    have h4 : ∑ x ∈ group S.P S.i j v, S.ν x =
        16 * ∑ x ∈ group S.P S.i j v, H.crossing cand x +
          ∑ x ∈ group S.P S.i j v, H.crossing (P i) x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
    have h5 : H.cut (group S.P S.i j v) ≤ H.m * H.cut (group S.P S.i j v) :=
      Nat.le_mul_of_pos_left _ hm
    have h6 : ∑ D ∈ S.traces (group S.P S.i j v), S.L H D ≤
        2 * H.Λ * H.cut (group S.P S.i j v) := by
      rw [h4] at h1
      refine h1.trans ?_
      change 16 * _ + _ ≤ _
      unfold CutGraph.Λ
      linarith
    exact_mod_cast h6
  · -- The links contribute at most `Λ |ẑ| / Q₀`.
    have h1 : 2 * (H.Λ : ℝ) / H.R * forestVariation H P i z =
        H.Λ * forestVariation H P i z / H.Q₀ := by
      unfold CutGraph.R
      push_cast
      field_simp
    have h2 : 0 ≤ (H.Λ : ℝ) * forestVariation H P i z / H.Q₀ :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (forestVariation_nonneg z)) hQ.le
    change ((16 : ℕ) : ℝ) * H.variation (atVertices P i z) +
      2 * (H.Λ : ℝ) / H.R * forestVariation H P i z ≤ _
    rw [h1]
    unfold priceSizeΛ
    push_cast
    linarith

end LastSplit

end MinCostFlowRandomizedNearLinear
