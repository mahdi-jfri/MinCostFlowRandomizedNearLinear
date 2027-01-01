module

public import MinCostFlowRandomizedNearLinear.Program.EdgeRule
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Assemble
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Correct
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3
public import MinCostFlowRandomizedNearLinear.Program.Section4Data

/-!
# Lemma 4.13: one price change

Algorithm 3. The proof is in Section 5.5 of the paper. It uses Lemma 5.3 (`lemma_5_3`), Lemma 5.6
(`lemma_5_6`) with `256 h` in place of `h`, and the edge rule (`edgeRule_program`).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma4_13

variable {F₁ : TestInput × List Bool → TestOutput} {F₂ : CalcInput ℕ ℤ → Option (List ℤ)}

theorem priceChange_eq {A : StoredInstance} {j : ℕ} {p : List ℤ} {β : List Bool}
    (hc : ∀ e < 2 * A.k, expOf A (costOf A j p e) ≤ 20 * A.h) {T : TestOutput}
    (hT : F₁ (testInput A (edgeList A j p), β) = T) :
    priceChange F₁ F₂ ((A, j, p), β) = (F₂ (calcOf A j p T)).map (finalPrices A j p T
      (scaleExps A (edgeList A j p) (signRows A (edgeList A j p) T) T.tests.length)) := by
  subst hT
  simp only [priceChange, failed_eq_false.2 hc, Bool.false_eq_true, ite_false]

/-- What Algorithm 3 returns, if it does not report failure. -/
theorem output (hF : Calls F₁ F₂) {A : StoredInstance} {j : ℕ} {p : List ℤ} {β : List Bool}
    (hG : Good A j p) (hβ : β.length = testBits A.h) {p' : List ℤ}
    (h : priceChange F₁ F₂ ((A, j, p), β) = some p') : p'.length = A.n + 1 + A.k ∧
      p'.getD A.n 0 = 0 ∧ ∀ a ∈ p', |a| ≤ 2 ^ (100000 * A.h) := by
  by_cases hc : failed A (edgeList A j p) = false
  · have hc' := failed_eq_false.1 hc
    have hT := hF.tests _ (isValid_testInput hG.bounds hc') β hβ
    rw [priceChange_eq hc' rfl] at h
    obtain ⟨out, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨length_finalPrices _ _, root_finalPrices _ _, abs_finalPrices_le hG.bounds hG.prices hT
      (hF.calc_le _ (isValid_calcOf hG.bounds hT hc' hG.j_le hG.prices) _ h1).2⟩
  · rw [Bool.not_eq_false] at hc
    simp [priceChange, hc] at h

end Lemma4_13

open Lemma4_13

/-- **Lemma 4.13** (One price change). One program gets a split instance, a scale `γ = 2^j N^-10` with
`N^-10 ≤ γ ≤ N^8`, grounded prices `P` that are multiples of `N^-12` and at most `N^31` in magnitude, and
`O(h³)` random bits. It reports failure or returns grounded prices `P'` that are multiples of `N^-12`. If
the error of `P` is at most `D/8`, then with probability at least `1 - 1/(1024 h)` it returns prices with
error at most `D/32`. It stops within `O(D h^9)` word operations on words of `Ω(h)` bits, where
`D = 2^18 k`. -/
theorem lemma_4_13 : ∃ F : (StoredInstance × ℕ × List ℤ) × List Bool → Option (List ℤ),
    (∀ A j p β, A.IsStored → j ≤ 18 * A.h → A.IsPrices p → β.length = testBits A.h →
      ∀ p', F ((A, j, p), β) = some p' → p'.length = A.n + 1 + A.k ∧ p'.getD A.n 0 = 0 ∧
        ∀ a ∈ p', |a| ≤ 2 ^ (100000 * A.h)) ∧
    (∀ (n m : ℕ) (J : FlowInstance (Fin n) (Fin m)) (A : StoredInstance)
      (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k), 1 ≤ n → ∑ v, J.inflow v = 0 → A.Stores J num →
      ∀ j ≤ 18 * A.h, ∀ p, A.IsPrices p → ∀ y Pstar, J.IsOptimalPair y Pstar →
        priceError num y Pstar (scaleAt J j) p ≤ J.bigD / 8 →
        1 - 1 / (1024 * A.h) ≤ bitProb (testBits A.h) fun β => ∃ p', F ((A, j, p), β) = some p' ∧
          priceError num y Pstar (scaleAt J j) p' ≤ J.bigD / 32) ∧
    Computes ((StoredInstance.layout.prod (Layout.nat.prod Layout.int.list)).prod .bits)
      Layout.int.list.option F
      (fun x => x.1.1.IsStored ∧ x.1.2.1 ≤ 18 * x.1.1.h ∧ x.1.1.IsPrices x.1.2.2 ∧
        x.2.length = testBits x.1.1.h)
      (fun x => x.1.1.h) (fun x => x.1.1.k * x.1.1.h ^ 9) := by
  obtain ⟨F₁, h₁, h₂, h₃⟩ := lemma_5_3
  obtain ⟨approx, happrox, hrule⟩ := edgeRule_program
  obtain ⟨F₂, h₄, h₅, h₆⟩ := lemma_5_6 (A := .nat) (B := .int) (good := EdgeRuleGood)
    (τ := fun h => 256 * h) hrule
  have hF : Calls F₁ F₂ := ⟨h₁, h₃, h₅, h₆⟩
  refine ⟨priceChange F₁ F₂, fun A j p β hA hj hp hβ p' h => output hF ⟨bounds hA, hj, hp⟩ hβ h,
    ?_, ?_⟩
  · intro n m J A num hn hbal hA j hj p hp y Pstar hy hE
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hB : Bounds A := bounds ⟨n, m, J, num, hn, hbal, hA⟩
    have hs := isPriceState hA hbal hj hp hy
    have hc := expOf_le_of_error hA hB hs hE
    have hv := isValid_testInput hB hc
    obtain ⟨Φ, hΦ, hprob⟩ := h₂ _ hv
    -- Lemma 5.3 for the fixed vector `γ (P_* - P)`
    refine le_trans ?_ ((hprob ((scaleAt J j • (Pstar - priceVector num p)) ∘
      (vertexEquiv hA).symm)).trans (bitProb_mono fun β hβ hsum => ?_))
    · have h1 : (A.h : ℝ) ≤ kappa A.h := by
        rw [kappa_eq]
        exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans (le_kappa A.h)
      have h2 : (0 : ℝ) < A.h := by exact_mod_cast (by have := hB.h_ge; omega : 0 < A.h)
      change _ ≤ 1 - 1 / (1024 * (kappa A.h : ℝ))
      gcongr
    · have hT := h₁ _ hv β hβ
      obtain ⟨out, h7, h8⟩ := priceError_finalPrices_le hA hB hj hs hE hT (hΦ β hβ _) hsum
        (h₄ _ (isValid_calcOf hB hT hc hj hp) _ _ (describes_calcOf hB hT hj hp happrox))
      exact ⟨_, by rw [priceChange_eq hc rfl, h7]; rfl, h8⟩
  · exact priceChange_program (Γ := (StoredInstance × ℕ × List ℤ) × List Bool)
      (A := fun x => x.1.1) (j := fun x => x.1.2.1) (p := fun x => x.1.2.2)
      (β := fun x => x.2) hF held_self.fst.fst held_self.fst.snd.fst held_self.fst.snd.snd
      held_self.snd fun x hx => ⟨⟨bounds hx.1, hx.2.1, hx.2.2.1⟩, hx.2.2.2⟩

end MinCostFlowRandomizedNearLinear
