module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_14.Code

/-!
# Lemma 4.14: the doubling loop

Algorithm 1.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma4_14

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}

/-- What holds before the pass for the scale `j` if all earlier calls succeeded: the prices satisfy the
hypothesis of Lemma 4.13 at the scale `j`, and after the first pass their error at the scale before is at
most `D / 32`. -/
def Inv (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k) (y : SplitEdge J → ℝ) (Pstar : SplitVertex J → ℝ)
    (j : ℕ) (o : Option (List ℤ)) : Prop :=
  ∃ p, o = some p ∧ A.IsPrices p ∧ priceError num y Pstar (scaleAt J j) p ≤ J.bigD / 8 ∧
    ∀ i, j = i + 1 → priceError num y Pstar (scaleAt J i) p ≤ J.bigD / 32

/-- A call that succeeds keeps the invariant: the prices pass the test, and at the next scale their error
is at most `4 D / 32 = D / 8`. -/
theorem inv_pass {F : Call → Option (List ℤ)} (hF : Returns F) (hn : 1 ≤ n)
    (hJ : ∑ v, J.inflow v = 0) (hS : A.Stores J num) (hy : J.IsOptimalPair y Pstar) {j : ℕ}
    (hj : j ≤ 18 * A.h) {p : List ℤ} (hp : A.IsPrices p) {β : List Bool} (hβ : β.length = testBits A.h)
    (h : ∃ p', F ((A, j, p), β) = some p' ∧
      priceError num y Pstar (scaleAt J j) p' ≤ J.bigD / 32) :
    Inv num y Pstar (j + 1) (pass F A j (some p) β) := by
  obtain ⟨p', hp', hE⟩ := h
  obtain ⟨h1, h2, -⟩ := hF A j p β ⟨n, m, J, num, hn, hJ, hS⟩ hj hp hβ p' hp'
  have h3 := isPrices_of_error hn hJ hS hy hj h1 h2 hE
  refine ⟨p', ?_, h3, ?_, fun i hi => ?_⟩
  · simp [pass, hp', test, (small_iff A.h p').2 h3.le]
  · have := priceError_succ (num := num) hy j p'
    linarith
  · obtain rfl : j = i := by omega
    exact hE

/-- The probability that some call fails is at most `(18 h + 1) / (1024 h) < 1/4`. -/
theorem lt_bitProb_loop {F : Call → Option (List ℤ)} (hF : Returns F) (hn : 1 ≤ n)
    (hJ : ∑ v, J.inflow v = 0) (hS : A.Stores J num) (hy : J.IsOptimalPair y Pstar)
    (hprob : ∀ j ≤ 18 * A.h, ∀ p, A.IsPrices p →
      priceError num y Pstar (scaleAt J j) p ≤ J.bigD / 8 →
      1 - 1 / (1024 * A.h) ≤ bitProb (testBits A.h) fun β => ∃ p', F ((A, j, p), β) = some p' ∧
        priceError num y Pstar (scaleAt J j) p' ≤ J.bigD / 32) :
    3 / 4 < bitProb (loopBits A.h) fun β => ∃ p, loop F (A, β) = some p ∧
      priceError num y Pstar ((J.bigN : ℝ) ^ 8) p ≤ J.bigD / 32 := by
  have hh : (1 : ℝ) ≤ A.h := by exact_mod_cast (sizes ⟨n, m, J, num, hn, hJ, hS⟩).h_pos
  have hstep : ∀ j < 18 * A.h + 1, ∀ o, Inv num y Pstar j o →
      1 - 1 / (1024 * (A.h : ℝ)) ≤
        bitProb (testBits A.h) fun b => Inv num y Pstar (j + 1) (pass F A j o b) := by
    rintro j hj _ ⟨p, rfl, hp, hE, -⟩
    have hj' : j ≤ 18 * A.h := by omega
    exact (hprob j hj' p hp hE).trans (bitProb_mono fun β hβ h => inv_pass hF hn hJ hS hy hj' hp hβ h)
  have hstart : Inv num y Pstar 0 (some (zeros A)) :=
    ⟨zeros A, rfl, isPrices_zeros, priceError_zeros hn hJ hy, fun i hi => by omega⟩
  have hall := le_bitProb_rounds (by positivity) hstep (18 * A.h + 1) 0 _ (by omega) hstart
  have hlt : (3 / 4 : ℝ) < 1 - ((18 * A.h + 1 : ℕ) : ℝ) * (1 / (1024 * (A.h : ℝ))) := by
    have h1 : ((18 * A.h + 1 : ℕ) : ℝ) * (1 / (1024 * (A.h : ℝ))) ≤ 19 / 1024 := by
      push_cast
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  refine hlt.trans_le (hall.trans (bitProb_mono fun β _ h => ?_))
  obtain ⟨p, hp, -, -, hE⟩ := h
  refine ⟨p, ?_, ?_⟩
  · rw [loop, List.range_eq_range']
    exact hp
  · rw [← scaleAt_last, ← hS.h_eq]
    exact hE _ rfl

end Lemma4_14

/-- **Lemma 4.14.** One program runs Algorithm 1 on a split instance with `N = 2^h` and `D = 2^18 k`, in
`O(k h^10)` word operations on words of `Ω(h)` bits, with `O(h⁴)` random bits. With probability greater
than `3/4` it returns prices with error at most `D/32` at the scale `γ = N^8`. All prices that it returns are
grounded, are multiples of `N^-12`, and are at most `N^31` in magnitude. -/
theorem lemma_4_14 : ∃ F : StoredInstance × List Bool → Option (List ℤ),
    (∀ A β, A.IsStored → β.length = loopBits A.h → ∀ p, F (A, β) = some p → A.IsPrices p) ∧
    (∀ (n m : ℕ) (J : FlowInstance (Fin n) (Fin m)) (A : StoredInstance)
      (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k), 1 ≤ n → ∑ v, J.inflow v = 0 → A.Stores J num →
      ∀ y Pstar, J.IsOptimalPair y Pstar →
        3 / 4 < bitProb (loopBits A.h) fun β => ∃ p, F (A, β) = some p ∧
          priceError num y Pstar ((J.bigN : ℝ) ^ 8) p ≤ J.bigD / 32) ∧
    Computes (StoredInstance.layout.prod .bits) Layout.int.list.option F
      (fun x => x.1.IsStored ∧ x.2.length = loopBits x.1.h) (fun x => x.1.h)
      (fun x => x.1.k * x.1.h ^ 10) := by
  obtain ⟨F, hF, hprob, hprog⟩ := lemma_4_13
  exact ⟨Lemma4_14.loop F, fun A β hA hβ => Lemma4_14.loop_isPrices hF hA hβ,
    fun n m J A num hn hJ hS y Pstar hy => Lemma4_14.lt_bitProb_loop hF hn hJ hS hy
      fun j hj p hp => hprob n m J A num hn hJ hS j hj p hp y Pstar hy,
    Lemma4_14.prog_loop hF hprog⟩

end MinCostFlowRandomizedNearLinear
