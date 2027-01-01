module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_17.Stage

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace Lemma8_17

section Outcomes

variable {H : CutGraph V E} {n : ℕ}

/-- The random numbers of `n` rounds as a sequence of numbers `ω`, as in `lemma_8_17`. -/
noncomputable def value (n N : ℕ) (o : Fin n → Fin N) : ℕ → ℝ :=
  fun r => if h : r < n then ((o ⟨r, h⟩ : ℕ) : ℝ) / N else 0

theorem value_mem {N : ℕ} (o : Fin n → Fin N) (k : ℕ) :
    0 ≤ value n N o k ∧ value n N o k < 1 := by
  unfold value
  split_ifs with h
  · have := (o ⟨k, h⟩).2
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt this
    exact ⟨by positivity, (div_lt_one hN).mpr (by exact_mod_cast this)⟩
  · exact ⟨le_rfl, one_pos⟩

theorem value_update_self {N : ℕ} (o : Fin n → Fin N) {j : ℕ} (hj : j < n) (a : Fin N) :
    value n N (Function.update o ⟨j, hj⟩ a) j = ((a : ℕ) : ℝ) / N := by
  simp [value, hj]

theorem value_update_lt {N : ℕ} (o : Fin n → Fin N) {j : ℕ} (hj : j < n) (a : Fin N) {k : ℕ}
    (hk : k < j) : value n N (Function.update o ⟨j, hj⟩ a) k = value n N o k := by
  unfold value
  split_ifs with h
  · rw [Function.update_of_ne]
    intro h'
    exact hk.ne (Fin.mk.inj_iff.mp h')
  · rfl

/-- "So `E Δ_K ≤ 2 K Λ p(ẑ)`", after `j` rounds. -/
theorem average_Δ_le (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) (cand : Setoid V) (z : ℕ → Finset V → ℝ) {j : ℕ} (hj : j ≤ n) :
    average (fun o : Fin n → Fin (2 ^ (128 * H.κ)) =>
      Δ 𝓡 P i cand (atVertices P i z) (value n _ o) j) ≤ j * (2 * H.Λ * priceSize H P i z) := by
  induction j with
  | zero => simp [Δ, phi, average]
  | succ j ih =>
    have hlt : j < n := hj
    rw [average_update ⟨j, hlt⟩]
    calc _ ≤ average (fun o : Fin n → Fin (2 ^ (128 * H.κ)) => 2 * H.Λ * priceSize H P i z +
            Δ 𝓡 P i cand (atVertices P i z) (value n _ o) j) := by
          refine average_mono fun o => ?_
          refine le_trans (le_of_eq ?_) (average_Δ_step hH h𝓡 hP
            (𝓡.stageState P i cand (value n _ o) j) (phi 𝓡 P i cand (value n _ o) j) z)
          congr 1
          funext a
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [phi]
          rw [phi_congr fun k hk => value_update_lt o hlt a hk,
            stageState_congr fun k hk => value_update_lt o hlt a hk, value_update_self o hlt a]
      _ = 2 * H.Λ * priceSize H P i z + average (fun o : Fin n → Fin (2 ^ (128 * H.κ)) =>
            Δ 𝓡 P i cand (atVertices P i z) (value n _ o) j) := by
          rw [average_add, average_const]
      _ ≤ _ := by
          have := ih (by omega)
          push_cast
          linarith

/-- "The events `ω < 1/8` are independent with probability exactly `1/8`." So
`E 2^(-Ω) = (15/16)^j` after `j` rounds. -/
theorem average_successes {N M : ℕ} (hM : 0 < M) (hNM : N = 8 * M) {j : ℕ} (hj : j ≤ n) :
    average (fun o : Fin n → Fin N => ((1 : ℝ) / 2) ^ successes (value n N o) j) = (15 / 16) ^ j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (N : ℝ) = 8 * M := by exact_mod_cast hNM
  have hN : (0 : ℝ) < N := by rw [hN']; positivity
  have : NeZero N := ⟨by omega⟩
  -- One number gives the factor `1/2` with probability `1/8`, and otherwise the factor `1`.
  have hone : average (fun a : Fin N =>
      ((1 : ℝ) / 2) ^ (if ((a : ℕ) : ℝ) / N < 1 / 8 then 1 else 0)) = 15 / 16 := by
    have h1 : ∀ a : Fin N, ((1 : ℝ) / 2) ^ (if ((a : ℕ) : ℝ) / N < 1 / 8 then 1 else 0) =
        1 + if 0 ≤ (a : ℕ) ∧ (a : ℕ) < 0 + M then (-(1 / 2) : ℝ) else 0 := by
      intro a
      have : ((a : ℕ) : ℝ) / N < 1 / 8 ↔ 0 ≤ (a : ℕ) ∧ (a : ℕ) < 0 + M := by
        rw [div_lt_iff₀ hN, show (1 / 8 : ℝ) * N = M by rw [hN']; ring, Nat.cast_lt]
        omega
      simp only [this]
      split_ifs <;> norm_num
    simp only [h1]
    rw [average_add, average_const, average, sum_interval (by omega), Fintype.card_fin, hN']
    field_simp
    norm_num
  induction j with
  | zero => simp only [successes, pow_zero]; exact average_const 1
  | succ j ih =>
    have hlt : j < n := hj
    rw [average_update ⟨j, hlt⟩]
    have hstep : ∀ o : Fin n → Fin N, average (fun a : Fin N =>
        ((1 : ℝ) / 2) ^ successes (value n N (Function.update o ⟨j, hlt⟩ a)) (j + 1)) =
        15 / 16 * (1 / 2) ^ successes (value n N o) j := by
      intro o
      rw [mul_comm, ← hone, ← average_const_mul]
      congr 1
      funext a
      simp only [successes]
      rw [successes_congr fun k hk => value_update_lt o hlt a hk, value_update_self o hlt a, pow_add]
    simp only [hstep]
    rw [average_const_mul, ih (by omega), pow_succ, mul_comm]

/-- "Since `2 W · 2^(-4κ) ≤ 1`": the failure costs at most `|z|_H`. -/
theorem failure_le (hH : H.IsValid) :
    2 * (H.W : ℝ) * (2 ^ H.κ * (15 / 16) ^ H.K) ≤ 1 := by
  have h1 : 2 * (H.W : ℝ) ≤ 2 ^ H.κ := by exact_mod_cast two_mul_W_le hH
  have h2 : ((15 : ℝ) / 16) ^ H.K ≤ (1 / 4) ^ H.κ := by
    rw [CutGraph.K, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc 2 * (H.W : ℝ) * (2 ^ H.κ * (15 / 16) ^ H.K) ≤ 2 ^ H.κ * (2 ^ H.κ * (1 / 4) ^ H.κ) := by
        gcongr
    _ = 1 := by
        rw [← mul_pow, ← mul_pow]
        norm_num

end Outcomes

end Lemma8_17

open Lemma8_17 in
/-- **Lemma 8.17** (One stage). For prices `ẑ` on the nodes of `ℱ_i` that are fixed before the random
numbers of the stage are drawn, `E μ(z) ≤ 2 Γ p(ẑ) + |z|_H` after the stage. -/
theorem lemma_8_17 {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid)
    {P : ℕ → Setoid V} {i : ℕ} (hP : IsSequence H P i) (cand : Setoid V) (z : ℕ → Finset V → ℝ) :
    average (fun o : Fin H.K → Fin (2 ^ (128 * H.κ)) =>
        distToConst H (P i) (𝓡.stage P i cand fun r =>
          if h : r < H.K then ((o ⟨r, h⟩ : ℕ) : ℝ) / 2 ^ (128 * H.κ) else 0) (atVertices P i z)) ≤
      2 * H.Γ * priceSize H P i z + H.variation (atVertices P i z) := by
  set x := atVertices P i z with hx
  have hval : ∀ o : Fin H.K → Fin (2 ^ (128 * H.κ)), (fun r => if h : r < H.K then
      ((o ⟨r, h⟩ : ℕ) : ℝ) / 2 ^ (128 * H.κ) else 0) = value H.K _ o := by
    intro o
    funext r
    simp only [value, Nat.cast_pow, Nat.cast_ofNat]
  simp only [hval]
  -- Add the two cases, where the failure costs at most `2 W |z|_H 2^κ 2^(-Ω)`.
  have hpoint : ∀ o : Fin H.K → Fin (2 ^ (128 * H.κ)),
      distToConst H (P i) (𝓡.stage P i cand (value H.K _ o)) x ≤
        Δ 𝓡 P i cand x (value H.K _ o) H.K + 2 * H.W * H.variation x * 2 ^ H.κ *
          (1 / 2) ^ successes (value H.K _ o) H.K := by
    intro o
    have hv := variation_nonneg (H := H) x
    by_cases hs : H.κ ≤ successes (value H.K _ o) H.K
    · have := dist_le_of_agree (cand := cand) hH h𝓡 hP (value_mem o) hs x
      refine this.trans (le_add_of_nonneg_right (by positivity))
    · have h1 := dist_le_always hH (P i) (𝓡.stage P i cand (value H.K _ o)) x
      have h2 : (1 : ℝ) ≤ 2 ^ H.κ * (1 / 2) ^ successes (value H.K _ o) H.K := by
        calc (1 : ℝ) = 2 ^ H.κ * (1 / 2) ^ H.κ := by rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
      have h3 : 0 ≤ Δ 𝓡 P i cand x (value H.K _ o) H.K :=
        Finset.sum_nonneg fun v _ => mul_nonneg (roundedDegree_nonneg _ _) (abs_nonneg _)
      have h4 : 0 ≤ 2 * H.W * H.variation x := by positivity
      have h5 := mul_le_mul_of_nonneg_left h2 h4
      rw [mul_one, ← mul_assoc] at h5
      linarith
  refine (average_mono hpoint).trans ?_
  rw [average_add, average_const_mul, average_successes (M := 2 ^ (128 * H.κ - 3)) (by positivity) ?_ le_rfl]
  swap
  · have := hH.κ_ge
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    congr 1
    omega
  have h1 := average_Δ_le (n := H.K) hH h𝓡 hP cand z le_rfl
  have h2 : 2 * H.W * H.variation x * 2 ^ H.κ * (15 / 16) ^ H.K ≤ H.variation x := by
    have := mul_le_mul_of_nonneg_right (failure_le hH) (variation_nonneg (H := H) x)
    linarith
  have h3 : (H.Γ : ℝ) = H.K * H.Λ := by
    rw [CutGraph.Γ, Nat.cast_mul]
  rw [h3]
  linarith

end MinCostFlowRandomizedNearLinear
