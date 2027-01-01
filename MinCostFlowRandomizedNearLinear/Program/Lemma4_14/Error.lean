module

public import Mathlib.Data.List.GetD
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_11
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_12
public import MinCostFlowRandomizedNearLinear.Program.Section4Data

/-!
# Lemma 4.14: the error in the doubling loop

Zero prices have small error at the first scale. The step to the next scale multiplies the error by at
most four. Prices with small error pass the test in the loop.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma4_14

open Matrix

/-! ## Sizes -/

section Sizes

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k}

/-- The stored list has `k` arcs. -/
theorem k_eq (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k) : A.k = J.numArcs := by
  have h := Fintype.card_congr num
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at h
  rw [FlowInstance.numArcs, Fintype.card_fin]
  omega

/-- The bounds on the stored data that the loop needs. -/
structure Sizes (A : StoredInstance) : Prop where
  h_pos : 1 ≤ A.h
  k_pos : 1 ≤ A.k
  n_le : A.n ≤ A.k
  lt_pow : A.n + 1 + A.k ≤ 2 ^ A.h

theorem sizes {A : StoredInstance} (h : A.IsStored) : Sizes A := by
  obtain ⟨n, m, J, num, hn, -, hS⟩ := h
  have h1 := k_eq num
  have h2 : J.numArcs = J.groups.card + 2 * n := by rw [FlowInstance.numArcs, Fintype.card_fin]
  have h3 := Lemma4_9.le_bigN J
  rw [Fintype.card_fin, FlowInstance.bigN, ← hS.h_eq, ← h1] at h3
  have h4 := hS.n_eq
  have h5 : A.n + 1 + A.k ≤ 2 ^ A.h := by omega
  refine ⟨?_, by omega, by omega, h5⟩
  by_contra h6
  obtain h6 : A.h = 0 := by omega
  rw [h6, pow_zero] at h5
  omega

end Sizes

/-! ## The error -/

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}

theorem scaleAt_succ (j : ℕ) : scaleAt J (j + 1) = 2 * scaleAt J j := by
  unfold scaleAt
  ring

theorem bigN_pos : (0 : ℝ) < J.bigN := lt_of_lt_of_le (by positivity) (Lemma4_9.two_pow_le_bigN J)

theorem scaleAt_pos (j : ℕ) : 0 < scaleAt J j :=
  div_pos (by positivity) (pow_pos bigN_pos _)

/-- The last scale is `N^8`. -/
theorem scaleAt_last : scaleAt J (18 * J.logN) = (J.bigN : ℝ) ^ 8 := by
  have h : (2 : ℝ) ^ (18 * J.logN) = (J.bigN : ℝ) ^ 18 := by
    rw [FlowInstance.bigN, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm]
  have h0 := (bigN_pos (J := J)).ne'
  rw [scaleAt, h]
  field_simp

theorem inv_le_scaleAt (j : ℕ) : ((J.bigN : ℝ) ^ 10)⁻¹ ≤ scaleAt J j := by
  rw [scaleAt, div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_nonneg.2 (pow_pos bigN_pos _).le) (one_le_pow₀ (by norm_num))

theorem scaleAt_le {j : ℕ} (hj : j ≤ 18 * J.logN) : scaleAt J j ≤ (J.bigN : ℝ) ^ 8 := by
  rw [← scaleAt_last, scaleAt, scaleAt]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (pow_pos bigN_pos _).le

/-- The same prices at the next scale: the error is at most four times as large (Lemma 4.11(c)). -/
theorem priceError_succ (hy : J.IsOptimalPair y Pstar) (j : ℕ) (p : List ℤ) :
    priceError num y Pstar (scaleAt J (j + 1)) p ≤ 4 * priceError num y Pstar (scaleAt J j) p := by
  unfold priceError FlowInstance.error
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 : J.scaledCost (scaleAt J (j + 1)) (priceVector num p) e =
      2 * J.scaledCost (scaleAt J j) (priceVector num p) e := by
    rw [Lemma4_12.scaledCost_apply, Lemma4_12.scaledCost_apply, scaleAt_succ, mul_assoc]
  rw [h1, scaleAt_succ]
  exact (lemma_4_11 J hy e (scaleAt_pos j)).2.2 _

/-- One edge has error at most one if all its numbers are small. -/
theorem edgeError_le_one {Y Z s : ℝ} (hY : 0 ≤ Y) (hY' : Y ≤ 1 / 8) (hZ' : Z ≤ 1 / 8)
    (hs : |s| ≤ 1 / 8) : edgeError Y Z s ≤ 1 := by
  have h1 := negPart_nonneg s
  have h2 := posPart_nonneg s
  have h3 : s⁻ + s⁺ = |s| := by rw [add_comm]; exact posPart_add_negPart s
  have h4 : (s⁻ - Y) ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h5 : 2 * Y * s⁺ ≤ 2 * (1 / 8) * (1 / 8) :=
    mul_le_mul (by linarith) (by linarith) h2 (by norm_num)
  have h6 : errorF s ≤ 2 := by
    have : 1 / (1 + s⁺) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    unfold errorF
    linarith
  have h7 : Z * errorF s ≤ 1 / 8 * 2 := mul_le_mul hZ' h6 (Lemma4_11.errorF_pos s).le (by norm_num)
  unfold edgeError
  linarith

/-- The zero prices. -/
def zeros (A : StoredInstance) : List ℤ := List.replicate (A.n + 1 + A.k) 0

theorem getD_zeros (i : ℕ) : (zeros A).getD i 0 = 0 := by
  simp [zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem isPrices_zeros : A.IsPrices (zeros A) where
  length_eq := List.length_replicate
  le a ha := by
    rw [List.eq_of_mem_replicate ha, abs_zero]
    positivity
  root := getD_zeros _

/-- At the scale `N^-10` the zero prices have error at most `2 k ≤ D / 8`. -/
theorem priceError_zeros (hn : 1 ≤ n) (hJ : ∑ v, J.inflow v = 0) (hy : J.IsOptimalPair y Pstar) :
    priceError num y Pstar (scaleAt J 0) (zeros A) ≤ J.bigD / 8 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hN := Lemma4_9.two_pow_le_bigN J
  have hN8 : (8 : ℝ) ≤ J.bigN := le_trans (by norm_num) hN
  have hN1 : (1 : ℝ) ≤ J.bigN := by linarith
  have hN0 := bigN_pos (J := J)
  -- a number that is at most `N^9` is at most `1/8` after the scaling
  have hsmall : ∀ a : ℝ, a ≤ (J.bigN : ℝ) ^ 9 → scaleAt J 0 * a ≤ 1 / 8 := fun a ha => by
    have h1 : scaleAt J 0 * a = a / (J.bigN : ℝ) ^ 10 := by rw [scaleAt]; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : (J.bigN : ℝ) ^ 10 = (J.bigN : ℝ) ^ 9 * J.bigN := by ring
    have h3 := mul_le_mul_of_nonneg_left hN8 (pow_nonneg hN0.le 9)
    linarith
  have hp : priceVector num (zeros A) = 0 := by
    funext x
    simp only [priceVector, dyadic, getD_zeros, Int.cast_zero, zero_div, Pi.zero_apply]
  have hedge : ∀ e, edgeError (scaleAt J 0 * y e) (scaleAt J 0 * J.slack y Pstar e)
      (J.scaledCost (scaleAt J 0) (priceVector num (zeros A)) e) ≤ 1 := fun e => by
    obtain ⟨⟨h1, h2⟩, -, h4⟩ := (lemma_4_9 J hJ).2.2 y Pstar hy e
    have hγ := scaleAt_pos (J := J) 0
    refine edgeError_le_one (mul_nonneg hγ.le h1)
      (hsmall _ (h2.trans (le_self_pow₀ hN1 (by norm_num)))) (hsmall _ h4) ?_
    rw [hp, Lemma4_12.scaledCost_apply, mulVec_zero, Pi.zero_apply, sub_zero, abs_mul, abs_of_pos hγ]
    exact hsmall _ ((Lemma4_9.abs_offset_le J e).trans (pow_le_pow_right₀ hN1 (by norm_num)))
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hedge e
  have hcard := Lemma4_9.card_splitEdge J
  have hk : (0 : ℝ) ≤ J.numArcs := Nat.cast_nonneg _
  have hD : (J.bigD : ℝ) = 2 ^ 18 * J.numArcs := by rw [FlowInstance.bigD]; push_cast; ring
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, hcard] at hsum
  refine hsum.trans ?_
  rw [hD]
  linarith

/-- Every number below `n + 1 + k` is the number of a vertex of the split graph. -/
theorem exists_splitNumber (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k) {i : ℕ} (hi : i < n + 1 + A.k) :
    ∃ x, splitNumber num x = i := by
  rcases lt_trichotomy i n with h | h | h
  · exact ⟨.inl (some ⟨i, h⟩), rfl⟩
  · exact ⟨.inl none, h.symm⟩
  · refine ⟨.inr (num.symm ⟨i - (n + 1), by omega⟩), ?_⟩
    simp only [splitNumber, Sum.elim_inr, Equiv.apply_symm_apply]
    omega

/-- Prices with error at most `D / 32` are at most `N^31` in magnitude (Lemma 4.12). So they pass the
test in the loop. -/
theorem isPrices_of_error (hn : 1 ≤ n) (hJ : ∑ v, J.inflow v = 0) (hS : A.Stores J num)
    (hy : J.IsOptimalPair y Pstar) {j : ℕ} (hj : j ≤ 18 * A.h) {p : List ℤ}
    (hlen : p.length = A.n + 1 + A.k) (hroot : p.getD A.n 0 = 0)
    (hE : priceError num y Pstar (scaleAt J j) p ≤ J.bigD / 32) : A.IsPrices p := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hD : (0 : ℝ) ≤ J.bigD := Nat.cast_nonneg _
  have hP : J.IsGrounded (priceVector num p) := by
    change dyadic _ p n = 0
    have h : p.getD n 0 = 0 := by rw [← hS.n_eq]; exact hroot
    rw [dyadic, h, Int.cast_zero, zero_div]
  have hle := (lemma_4_12 J hy hJ (inv_le_scaleAt j) (scaleAt_le (hS.h_eq ▸ hj)) hP
    (hE.trans (by linarith))).2
  refine ⟨⟨hlen, fun a ha => ?_⟩, hroot⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨x, hx⟩ := exists_splitNumber num (i := i) (by have := hS.n_eq; omega)
  have h1 := hle x
  have h2 : (0 : ℝ) < 2 ^ (12 * J.logN) := by positivity
  rw [priceVector, hx, dyadic, List.getD_eq_getElem _ _ hi, abs_div, abs_of_pos h2,
    div_le_iff₀ h2, FlowInstance.bigN, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add] at h1
  have h3 : J.logN * 31 + 12 * J.logN = 43 * A.h := by rw [hS.h_eq]; ring
  rw [h3] at h1
  exact_mod_cast h1

end Lemma4_14

end MinCostFlowRandomizedNearLinear
