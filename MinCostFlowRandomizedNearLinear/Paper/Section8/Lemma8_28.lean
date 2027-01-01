module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_17
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_27

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace Lemma8_28

open Lemma8_17 Lemma8_19_transitions Lemma8_23 Lemma8_25 Lemma8_26

variable {H : CutGraph V E} {𝓡 : TreeRules H} (z : V → ℝ) {i : ℕ}

section Conditioning

variable (o : Outcome H) (j : Fin H.κ₀) (x : Fin H.m → Fin (2 ^ (128 * H.κ)))

theorem value_update_ne {k : ℕ} (hk : k ≠ j) :
    Outcome.value (H := H) (Function.update o j x) k = Outcome.value o k := by
  funext r
  unfold Outcome.value
  split_ifs with h
  · rw [Function.update_of_ne]
    exact fun h' => hk (congrArg Fin.val h')
  · rfl

theorem value_update_eq (r : ℕ) : Outcome.value (H := H) (Function.update o j x) j r =
    if h : r < H.m then ((x ⟨r, h⟩ : ℕ) : ℝ) / 2 ^ (128 * H.κ) else 0 := by
  unfold Outcome.value
  by_cases h : r < H.m
  · simp [h]
  · simp [h]

/-- "The prices `ẑ_j` are determined before the random numbers of transition `j` are drawn." -/
theorem partsOf_update : 𝓡.partsOf (Function.update o j x) j = 𝓡.partsOf o j :=
  parts_congr fun _ hk => value_update_ne o j x hk.ne

end Conditioning

/-- For `m = K` "there is only one stage". The lemma is Lemma 8.17 for this stage. -/
theorem average_stage_le (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) {P : ℕ → Setoid V} (hP : IsSequence H P i)
    (x : ℕ → Finset V → ℝ) {n : ℕ} (hn : n = H.K) :
    average (fun a : Fin n → Fin (2 ^ (128 * H.κ)) =>
        distToConst H (P i) (𝓡.stage P i ⊤ fun r =>
          if h : r < n then ((a ⟨r, h⟩ : ℕ) : ℝ) / 2 ^ (128 * H.κ) else 0) (atVertices P i x)) ≤
      2 * H.Γ * priceSize H P i x + H.variation (atVertices P i x) := by
  subst hn
  exact lemma_8_17 hH h𝓡 hP ⊤ x

theorem candidates_eq (hH : H.IsValid) (hm : H.m = H.K) (P : ℕ → Setoid V) (ω : ℕ → ℝ) :
    𝓡.candidates P i ω = 𝓡.stage P i ⊤ ω := by
  have h1 : H.m / H.K = 1 := by rw [hm, Nat.div_self (K_pos hH)]
  rw [TreeRules.candidates, h1]
  simp only [TreeRules.stages, Nat.zero_mul, Nat.zero_add]

/-- "So Lemma 8.17, conditioned on the past, gives `E μ_j ≤ 2 Γ E p(ẑ_j) + |z|_H`." -/
theorem average_μ_le (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hm : H.m = H.K) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j < H.κ₀) :
    average (fun o : Outcome H => 𝓡.μ o z j) ≤
      2 * H.Γ * average (fun o : Outcome H => priceSize H (𝓡.partsOf o j) j (𝓡.zhat o z)) +
        H.variation z := by
  rw [average_update (⟨j, hj'⟩ : Fin H.κ₀), ← average_const_mul,
    ← average_const (Ω := Outcome H) (H.variation z), ← average_add]
  refine average_mono fun (o : Outcome H) => ?_
  have hP : IsSequence H (𝓡.partsOf o j) j := parts_isSequence o.value hj (hj'.le.trans hH.κ₀_le)
  have hparts := fun x => partsOf_update (𝓡 := 𝓡) o ⟨j, hj'⟩ x
  simp only at hparts
  have hz := atVertices_zhat (𝓡 := 𝓡) o z h𝓡 hj
  by_cases htop : 𝓡.partsOf o j j = ⊤
  · simp only [TreeRules.μ, hparts, htop, ite_true]
    rw [average_const]
    have h1 := variation_nonneg (H := H) (atVertices (𝓡.partsOf o j) j (𝓡.zhat o z))
    have h2 := Lemma8_23.forestVariation_nonneg (𝓡.partsOf o j) j H (𝓡.zhat o z)
    have h3 := variation_nonneg (H := H) z
    unfold priceSize
    positivity
  · simp only [TreeRules.μ, hparts, htop, ite_false, candidates_eq hH hm]
    have h := average_stage_le hH h𝓡 hP (𝓡.zhat o z) hm
    rw [hz] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    funext x
    congr 2
    funext r
    exact value_update_eq o ⟨j, hj'⟩ x r

theorem Λ_pos (hH : H.IsValid) : (1 : ℝ) ≤ H.Λ := by
  have := m_pos hH
  have : 1 ≤ H.Λ := by unfold CutGraph.Λ; omega
  exact_mod_cast this

theorem Λ_le_Γ (hH : H.IsValid) : (H.Λ : ℝ) ≤ H.Γ := by
  have : H.Λ ≤ H.Γ := Nat.le_mul_of_pos_left _ (K_pos hH)
  exact_mod_cast this

theorem A_eq : (H.A : ℝ) = 128 * H.Γ := by
  unfold CutGraph.A
  push_cast
  ring

/-- The bounds for one transition, for `j` with `E 𝒞_j ≤ Q₀ |z|_H`. -/
theorem transition_bounds (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hm : H.m = H.K) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j < H.κ₀)
    (hC : average (fun o : Outcome H => 𝓡.variationAt o z j) ≤ H.Q₀ * H.variation z) :
    average (fun o : Outcome H => ∑ v, 𝓡.degree o j v * 𝓡.y o z j v) ≤ H.A * H.variation z ∧
    average (fun o : Outcome H => ∑ v, 𝓡.degree o (j + 1) v * 𝓡.y o z j v) ≤
      1 / 4 * H.A * H.variation z ∧
    average (fun o : Outcome H => H.variation (𝓡.y o z j)) ≤ H.A * H.variation z := by
  have hZ := variation_nonneg (H := H) z
  have hQ : (0 : ℝ) < H.Q₀ := by exact_mod_cast Q₀_pos hH
  have hΛ := Λ_pos hH
  have hΛΓ := Λ_le_Γ hH
  set Z := H.variation z
  set C := average fun o : Outcome H => 𝓡.variationAt o z j with hCdef
  have hCQ : C / H.Q₀ ≤ Z := by
    rw [div_le_iff₀ hQ, mul_comm]
    exact hC
  -- `E p(ẑ_j) ≤ 2 |z|_H` and `E p_Λ(ẑ_j) ≤ (1 + Λ) |z|_H`.
  have hp : average (fun o : Outcome H => priceSize H (𝓡.partsOf o j) j (𝓡.zhat o z)) ≤ 2 * Z := by
    have h : ∀ o : Outcome H, priceSize H (𝓡.partsOf o j) j (𝓡.zhat o z) =
        Z + (H.Q₀ : ℝ)⁻¹ * 𝓡.variationAt o z j := fun o => by
      rw [priceSize, atVertices_zhat o z h𝓡 hj, div_eq_inv_mul]
      rfl
    simp only [h]
    rw [average_add, average_const, average_const_mul, ← hCdef, ← div_eq_inv_mul]
    linarith
  have hpΛ : average (fun o : Outcome H => priceSizeΛ H (𝓡.partsOf o j) j (𝓡.zhat o z)) ≤
      (1 + H.Λ) * Z := by
    have h : ∀ o : Outcome H, priceSizeΛ H (𝓡.partsOf o j) j (𝓡.zhat o z) =
        Z + H.Λ * (H.Q₀ : ℝ)⁻¹ * 𝓡.variationAt o z j := fun o => by
      rw [priceSizeΛ, atVertices_zhat o z h𝓡 hj, div_eq_mul_inv, mul_right_comm]
      rfl
    simp only [h]
    rw [average_add, average_const, average_const_mul, ← hCdef, mul_assoc, ← div_eq_inv_mul]
    have := mul_le_mul_of_nonneg_left hCQ (zero_le_one.trans hΛ)
    linarith
  have hμ := average_μ_le z hH h𝓡 hm hj hj'
  have h1 : average (fun o : Outcome H => ∑ v, 𝓡.degree o j v * 𝓡.y o z j v) ≤
      2 * average (fun o : Outcome H => 𝓡.μ o z j) := by
    rw [← average_const_mul]
    exact average_mono fun o => (lemma_8_25 hH h𝓡 o z hj hj').1
  have h2 : average (fun o : Outcome H => ∑ v, 𝓡.degree o (j + 1) v * 𝓡.y o z j v) ≤
      1 / 8 * average (fun o : Outcome H => ∑ v, 𝓡.degree o j v * 𝓡.y o z j v) +
        3 * average (fun o : Outcome H => priceSizeΛ H (𝓡.partsOf o j) j (𝓡.zhat o z)) := by
    rw [← average_const_mul, ← average_const_mul, ← average_add]
    exact average_mono fun o => (lemma_8_25 hH h𝓡 o z hj hj').2.1
  have h3 : average (fun o : Outcome H => H.variation (𝓡.y o z j)) ≤
      Z + average (fun o : Outcome H => ∑ v, 𝓡.degree o (j + 1) v * 𝓡.y o z j v) := by
    rw [← average_const (Ω := Outcome H) Z, ← average_add]
    exact average_mono fun o => (lemma_8_25 hH h𝓡 o z hj hj').2.2
  have hΓZ : 0 ≤ (H.Γ : ℝ) * Z := by positivity
  have hZΓ : Z ≤ H.Γ * Z := le_mul_of_one_le_left hZ (hΛ.trans hΛΓ)
  have hΛZ : (H.Λ : ℝ) * Z ≤ H.Γ * Z := mul_le_mul_of_nonneg_right hΛΓ hZ
  have hpΓ : 2 * (H.Γ : ℝ) * average (fun o : Outcome H =>
      priceSize H (𝓡.partsOf o j) j (𝓡.zhat o z)) ≤ 2 * H.Γ * (2 * Z) :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  rw [A_eq]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- "`E (Φ_{j+1} - Φ_j) ≤ 56 j A |z|_H`." -/
theorem average_Φ_step (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hm : H.m = H.K) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j < H.κ₀)
    (hC : ∀ k, 1 ≤ k → k ≤ j →
      average (fun o : Outcome H => 𝓡.variationAt o z k) ≤ H.Q₀ * H.variation z) :
    average (fun o : Outcome H => 𝓡.Φ o z (j + 1)) ≤
      average (fun o : Outcome H => 𝓡.Φ o z j) + 56 * j * H.A * H.variation z := by
  have hZ := variation_nonneg (H := H) z
  have hQ : (0 : ℝ) < H.Q₀ := by exact_mod_cast Q₀_pos hH
  have hΛ := Λ_pos hH
  have hΛA : (H.Λ : ℝ) ≤ H.A := by
    rw [A_eq]
    linarith [Λ_le_Γ hH]
  have hj1 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  obtain ⟨b1, b2, _⟩ := transition_bounds z hH h𝓡 hm hj hj' (hC j hj le_rfl)
  have hpoint : ∀ o : Outcome H, 𝓡.Φ o z (j + 1) ≤ 𝓡.Φ o z j +
      (28 * (∑ k ∈ Finset.Ico 1 j, H.variation (𝓡.y o z k) +
        H.Λ * ((j : ℝ) - 1) / H.Q₀ * 𝓡.variationAt o z j) +
      (2 * ∑ v, 𝓡.degree o j v * 𝓡.y o z j v +
        4 * ∑ v, 𝓡.degree o (j + 1) v * 𝓡.y o z j v)) := by
    intro o
    have h := lemma_8_27 hH h𝓡 o z hj hj'
    have hsum : ∑ v, (𝓡.degree o j v + 2 * 𝓡.degree o (j + 1) v) * 𝓡.y o z j v =
        ∑ v, 𝓡.degree o j v * 𝓡.y o z j v + 2 * ∑ v, 𝓡.degree o (j + 1) v * 𝓡.y o z j v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hsum] at h
    linarith
  refine (average_mono hpoint).trans ?_
  rw [average_add, average_add, average_const_mul, average_add, average_sum, average_const_mul,
    average_add, average_const_mul, average_const_mul]
  have hys : ∑ k ∈ Finset.Ico 1 j, average (fun o : Outcome H => H.variation (𝓡.y o z k)) ≤
      ((j : ℝ) - 1) * (H.A * H.variation z) := by
    calc _ ≤ ∑ _k ∈ Finset.Ico 1 j, (H.A : ℝ) * H.variation z := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
          exact (transition_bounds z hH h𝓡 hm h1 (h2.trans hj') (hC k h1 h2.le)).2.2
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hj, Nat.cast_one]
  have hCj : H.Λ * ((j : ℝ) - 1) / H.Q₀ * average (fun o : Outcome H => 𝓡.variationAt o z j) ≤
      ((j : ℝ) - 1) * (H.A * H.variation z) := by
    calc _ ≤ H.Λ * ((j : ℝ) - 1) / H.Q₀ * (H.Q₀ * H.variation z) :=
          mul_le_mul_of_nonneg_left (hC j hj le_rfl) (by positivity)
      _ = ((j : ℝ) - 1) * (H.Λ * H.variation z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛA hZ) hj1
  have hAZ : 0 ≤ (H.A : ℝ) * H.variation z := by positivity
  linarith

theorem Φ_one (o : Outcome H) : 𝓡.Φ o z 1 = 0 := by
  simp [TreeRules.Φ, TreeRules.variationAt, forestVariation, ρ_one, Y_one]

theorem variationAt_le_Φ (o : Outcome H) (i : ℕ) : 𝓡.variationAt o z i ≤ 𝓡.Φ o z i := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => ?_)
  have h1 : 0 ≤ 𝓡.ρ o z i v := abs_nonneg _
  have h2 : 0 ≤ 𝓡.Y o z i v := Finset.sum_nonneg fun j _ => y_nonneg o z j v
  exact mul_nonneg (degree_nonneg o i v) (by positivity)

/-- "Hence `E 𝒞_i ≤ E Φ_i ≤ 56 κ² A |z|_H ≤ Q₀ |z|_H`." We bound every `j` in the sum by `κ`. -/
theorem average_variationAt_le (hH : H.IsValid) (h𝓡 : 𝓡.IsValid) (hm : H.m = H.K) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ H.κ₀) :
    average (fun o : Outcome H => 𝓡.variationAt o z i) ≤ H.Q₀ * H.variation z := by
  have hZ := variation_nonneg (H := H) z
  have hAZ : 0 ≤ (H.A : ℝ) * H.variation z := by positivity
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hΦ : ∀ k, 1 ≤ k → k ≤ i → average (fun o : Outcome H => 𝓡.Φ o z k) ≤
        56 * k * (H.κ * (H.A * H.variation z)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro _
        simp only [Φ_one]
        rw [average_const]
        positivity
      | succ k hk ihk =>
        intro hki
        have h1 := average_Φ_step z hH h𝓡 hm hk (by omega) fun l h2 h3 =>
          ih l (by omega) h2 (by omega)
        have h4 := ihk (by omega)
        have h5 : (k : ℝ) ≤ H.κ := by
          have := hH.κ₀_le
          exact_mod_cast (show k ≤ H.κ by omega)
        have h6 := mul_le_mul_of_nonneg_right h5 hAZ
        push_cast
        linarith
    have h1 := (average_mono fun o : Outcome H => variationAt_le_Φ (𝓡 := 𝓡) z o i).trans
      (hΦ i hi le_rfl)
    have h2 : (i : ℝ) ≤ H.κ := by exact_mod_cast hi'.trans hH.κ₀_le
    have h3 : 0 ≤ (H.κ : ℝ) * (H.A * H.variation z) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have h5 : (H.Q₀ : ℝ) * H.variation z = 1024 * (H.κ * (H.κ * (H.A * H.variation z))) := by
      unfold CutGraph.Q₀
      push_cast
      ring
    have h6 : 0 ≤ (H.κ : ℝ) * (H.κ * (H.A * H.variation z)) := by positivity
    linarith

end Lemma8_28

section Results

variable {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H)

include hH h𝓡

variable (z : V → ℝ) {i : ℕ} (hi : 1 ≤ i)

include hi

omit o in
/-- **Lemma 8.28.** For `m = K` and every `i ≤ κ₀`, `E 𝒞_i ≤ Q₀ |z|_H`. -/
theorem lemma_8_28 (hm : H.m = H.K) (hi' : i ≤ H.κ₀) :
    average (fun o : Outcome H => 𝓡.variationAt o z i) ≤ H.Q₀ * H.variation z :=
  Lemma8_28.average_variationAt_le z hH h𝓡 hm i hi hi'

end Results

end MinCostFlowRandomizedNearLinear
