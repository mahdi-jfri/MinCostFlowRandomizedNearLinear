module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_19
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_19_transitions.Parts

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace Lemma8_19_transitions

open Lemma8_17

/-- "We have `d_1(V) = 2 W`", and every actual transition halves `d_i(V)`. So `d_i(V) ≤ 2 W / 2^(i-1)`. -/
theorem pow_mul_degree_le {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid)
    (ω : ℕ → ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ H.κ) :
    2 ^ (i - 1) * ∑ v, H.crossing (𝓡.parts ω i i) v ≤ 2 * H.W := by
  induction i, hi using Nat.le_induction with
  | base => simpa using sum_crossing_le (H := H) (𝓡.parts ω 1 1)
  | succ i hi ih =>
    rw [parts_succ_self ω hi]
    by_cases htop : 𝓡.parts ω i i = ⊤
    · rw [next_of_top htop]
      simp [crossing_top]
    · have hP := parts_isSequence (𝓡 := 𝓡) ω hi (by omega)
      have h := (lemma_8_19 hH hP (candidates_isAfterRounds hH h𝓡 hP (ω i))
        (lastFlow_isSplit hH h𝓡 hP (ω i)) (next_isNextPartition htop (ω i))).2
      have h2 : 2 ^ (i + 1 - 1) = 2 ^ (i - 1) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      rw [h2, mul_assoc]
      exact (Nat.mul_le_mul_left _ h).trans (ih (by omega))

end Lemma8_19_transitions

section Results

variable {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H)

include hH h𝓡

/-- **Lemma 8.19(b)**, second sentence: Algorithm 6 makes fewer than `κ₀` transitions. So the partition
`𝒫_{κ₀}` has one block. -/
theorem lemma_8_19_transitions : 𝓡.partsOf o H.κ₀ H.κ₀ = ⊤ := by
  -- Otherwise `1 ≤ d_{κ₀}(V) ≤ 2 W / 2^(κ₀ - 1)`, but `2^κ₀ > 4 W`.
  have hκ : 2 ^ 16 * (H.size + H.W) ≤ 2 ^ H.κ₀ := Nat.le_pow_clog (by norm_num) _
  have hsize : 2 ≤ H.size := hH.two_le.trans (Nat.le_add_right _ _)
  have h1 : 1 ≤ H.κ₀ := by
    by_contra h
    rw [show H.κ₀ = 0 by omega, pow_zero] at hκ
    omega
  refine Lemma8_17.eq_top_of_sum_crossing hH ?_
  by_contra hne
  have h2 := Lemma8_19_transitions.pow_mul_degree_le hH h𝓡 o.value h1 hH.κ₀_le
  have h3 := (Nat.le_mul_of_pos_right (2 ^ (H.κ₀ - 1)) (Nat.pos_of_ne_zero hne)).trans h2
  have h4 : 2 ^ H.κ₀ = 2 ^ (H.κ₀ - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  omega

end Results

end MinCostFlowRandomizedNearLinear
