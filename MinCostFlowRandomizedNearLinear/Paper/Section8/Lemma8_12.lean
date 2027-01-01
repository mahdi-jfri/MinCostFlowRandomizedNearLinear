module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_12.Links

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

/-- **Lemma 8.12.** In a round, `𝒢(ẑ) ≤ Λ p(ẑ)` for all prices `ẑ` on the nodes of `ℱ_i`. -/
theorem lemma_8_12 {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) (cand : Setoid V) (isLeft : V → Bool) (z : ℕ → Finset V → ℝ) :
    let S := roundData H P i cand isLeft
    S.networkVariation H (fun _ => True) (S.copyPrice z) ≤ H.Λ * priceSize H P i z := by
  intro S
  have hν : ∀ v, S.ν v = H.crossing (P i) v := by
    intro v
    simp only [S, SplitData.ν, roundData]
    split_ifs <;> simp
  have hΛ := hH.Λ_ge
  have : Nonempty V := hH.nonempty
  have hQ : (0 : ℝ) < H.Q₀ := by exact_mod_cast hH.Q₀_ge
  refine (SplitData.networkVariation_le (H := H) (S := S) hP.bot hP.i_range.1 z
    (c := 2 * H.Λ) ?_).trans (le_of_eq ?_)
  · -- The copies of the link above `C` have total capacity at most `2 Λ w(∂C) / R`.
    intro j _ hj v
    have h1 := SplitData.sum_L_traces_le (H := H) (S := S) (group S.P S.i j v)
    simp_rw [hν] at h1
    have h2 : ∑ x ∈ group S.P S.i j v, H.crossing (P i) x ≤ H.cut (group S.P S.i j v) :=
      sum_crossing_group_le hH hj.le v
    have h3 : H.cut (group S.P S.i j v) ≤ H.Λ * H.cut (group S.P S.i j v) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h4 : ∑ D ∈ S.traces (group S.P S.i j v), S.L H D ≤
        2 * H.Λ * H.cut (group S.P S.i j v) := by
      refine h1.trans ?_
      change H.Λ * _ + _ ≤ _
      linarith
    exact_mod_cast h4
  · unfold priceSize CutGraph.R
    push_cast
    change (H.Λ : ℝ) * H.variation (atVertices P i z) + _ * forestVariation H P i z = _
    field_simp

end MinCostFlowRandomizedNearLinear
