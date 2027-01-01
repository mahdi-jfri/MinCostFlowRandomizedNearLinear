module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_17.Graph

/-!
# The partitions of Algorithm 6

Facts that the later proofs use about `𝒫_1, …, 𝒫_i`: they do not change when `i` grows, they fulfil the
conditions of the split networks, and `𝒫_{i+1}` arises from the last split as in `IsNextPartition`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

namespace Lemma8_19_transitions

open Lemma8_17

variable {V E : Type*} [Fintype V] [Fintype E] {H : CutGraph V E}

section Parts

variable {𝓡 : TreeRules H}

theorem parts_succ (ω : ℕ → ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    𝓡.parts ω (i + 1) =
      Function.update (𝓡.parts ω i) (i + 1) (𝓡.next (𝓡.parts ω i) i (ω i)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

/-- The partition `𝒫_{i+1}`. -/
theorem parts_succ_self (ω : ℕ → ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    𝓡.parts ω (i + 1) (i + 1) = 𝓡.next (𝓡.parts ω i) i (ω i) := by
  rw [parts_succ ω hi, Function.update_self]

theorem parts_succ_of_le (ω : ℕ → ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hj : j ≤ i) :
    𝓡.parts ω (i + 1) j = 𝓡.parts ω i j := by
  rw [parts_succ ω hi, Function.update_of_ne (by omega)]

/-- The partition `𝒫_j` stays the same in later transitions. -/
theorem parts_eq (ω : ℕ → ℕ → ℝ) {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
    𝓡.parts ω i j = 𝓡.parts ω j j := by
  induction i, hji using Nat.le_induction with
  | base => rfl
  | succ i hji ih => rw [parts_succ_of_le ω (hj.trans hji) hji, ih]

theorem parts_one (ω : ℕ → ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) : 𝓡.parts ω i 1 = ⊥ :=
  parts_eq ω le_rfl hi

/-- The first `i` partitions depend only on the random numbers of the first `i - 1` transitions. -/
theorem parts_congr {ω ω' : ℕ → ℕ → ℝ} {i : ℕ} (h : ∀ k < i, ω k = ω' k) :
    𝓡.parts ω i = 𝓡.parts ω' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rfl
    · rw [parts_succ ω hi, parts_succ ω' hi, ih fun k hk => h k (by omega), h i (by omega)]

theorem parts_isSequence (ω : ℕ → ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ H.κ) :
    IsSequence H (𝓡.parts ω i) i :=
  ⟨parts_one ω hi, hi, hi'⟩

end Parts

section Rounds

variable (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) {P : ℕ → Setoid V} {i : ℕ}
  (hP : IsSequence H P i)

include hH h𝓡 hP

theorem stageState_isAfterRounds {r : ℕ} {cand : Setoid V} (hc : IsAfterRounds H P i r cand)
    (ω : ℕ → ℝ) (j : ℕ) : IsAfterRounds H P i (r + j) (𝓡.stageState P i cand ω j).cand := by
  induction j with
  | zero => exact hc
  | succ j ih => exact .succ ih ⟨_, _, h𝓡.split _ (roundData_isValid hP _ _), rfl⟩

theorem stages_isAfterRounds (ω : ℕ → ℝ) (s : ℕ) :
    IsAfterRounds H P i (s * H.K) (𝓡.stages P i ω s) := by
  induction s with
  | zero => rw [Nat.zero_mul]; exact .zero
  | succ s ih => rw [Nat.succ_mul]; exact stageState_isAfterRounds hH h𝓡 hP ih _ _

/-- The candidates before the last split arise by `m` rounds from the single candidate `V`. -/
theorem candidates_isAfterRounds (ω : ℕ → ℝ) :
    IsAfterRounds H P i H.m (𝓡.candidates P i ω) := by
  have h : H.m / H.K * H.K = H.m := by
    refine Nat.div_mul_cancel ?_
    rcases hH.m_eq with h | h <;> rw [h]
    exact Dvd.intro_left (H.K ^ 1) rfl
  have := stages_isAfterRounds hH h𝓡 hP ω (H.m / H.K)
  rwa [h] at this

omit h𝓡 in
/-- "The hypotheses of Definition 8.6 hold because `t(V) ≤ 2 W` and `d(V) ≤ 2 W`." -/
theorem lastData_isValid (cand : Setoid V) : (lastData H P i cand).IsValid H := by
  refine ⟨hP.bot, hP.i_range, .inl rfl, fun v => Nat.le_add_left _ _, ?_⟩
  have h1 := sum_crossing_le (H := H) cand
  have h2 := sum_crossing_le (H := H) (P i)
  simp only [SplitData.ν, lastData, Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

theorem lastFlow_isSplit (ω : ℕ → ℝ) :
    (lastData H P i (𝓡.candidates P i ω)).IsSplit H (𝓡.lastFlow P i ω) :=
  h𝓡.split _ (lastData_isValid hH hP _)

end Rounds

section Next

variable {𝓡 : TreeRules H} {P : ℕ → Setoid V} {i : ℕ}

theorem isHigh_iff (h : P i ≠ ⊤) (ω : ℕ → ℝ) (v : V) :
    𝓡.IsHigh P i ω v ↔ ¬(𝓡.lastFlow P i ω).low {v} :=
  and_iff_right h

/-- In an actual transition, `𝒫_{i+1}` is the partition of Algorithm 6. -/
theorem next_isNextPartition (h : P i ≠ ⊤) (ω : ℕ → ℝ) :
    IsNextPartition P i (𝓡.candidates P i ω) (𝓡.lastFlow P i ω) (𝓡.next P i ω) := by
  intro v v'
  change ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)) ↔ _
  rw [isHigh_iff h, isHigh_iff h, not_not, not_not]

/-- An added transition repeats the partition with one block. -/
theorem next_of_top (h : P i = ⊤) (ω : ℕ → ℝ) : 𝓡.next P i ω = ⊤ := by
  refine Setoid.eq_top_iff.mpr fun v v' => .inr ⟨fun h' => h'.1 h, fun h' => h'.1 h, ?_⟩
  rw [h]
  trivial

end Next

theorem crossing_top (v : V) : H.crossing (⊤ : Setoid V) v = 0 := by
  classical
  rw [CutGraph.crossing, weightOf_eq]
  exact Finset.sum_eq_zero fun e _ => ite_eq_right fun h => h.2 trivial

end Lemma8_19_transitions

end MinCostFlowRandomizedNearLinear
