module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_20
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_21
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_3
public import MinCostFlowRandomizedNearLinear.Program.Check
public import MinCostFlowRandomizedNearLinear.Program.Finish
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_14
public import MinCostFlowRandomizedNearLinear.Program.Prop4_19
public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Tools

/-!
# One attempt of Algorithm 2

The function that one attempt computes and the paragraph "Correctness" in the proof of Theorem 1.1. All
random bits of the attempt are a part of its input.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Theorem1_1

open Cslib.WordRAM

/-- Algorithm 1. -/
noncomputable def loopF : StoredInstance × List Bool → Option (List ℤ) := lemma_4_14.choose

/-- The algorithm of Proposition 4.19. -/
noncomputable def roundF : StoredInstance × List ℤ → Option (List ℕ × List ℤ) := prop_4_19.choose

/-- The check of the certificate. -/
noncomputable def checkF : StoredInstance × List ℕ × List ℤ → Bool := check_program.choose

/-- Undoing the grouping (Lemma 4.21(a)). -/
noncomputable def expandF : Prepared × List ℕ → List ℕ := lemma_4_21_program.choose

/-- The set `A` of Lemma 4.20(b). -/
noncomputable def reachedF : StoredInstance × List ℕ → List Bool := reachedSet_program.choose

/-- Whether the flow `x.2` is zero on all root arcs. They are the last `2 n` arcs. -/
def rootFree (x : StoredInstance × List ℕ) : Bool :=
  (x.2.drop (x.1.k - (x.1.n + x.1.n))).all fun y => decide (y = 0)

/-- The answer for a flow and prices that passed the check. -/
noncomputable def answer (x : Prepared × List ℕ × List ℤ) : List ℕ :=
  if rootFree (x.1.A, x.2.1) then
    [1] ++ (expandF (x.1, x.2.1) ++ (x.2.2.take x.1.A.n).map Signed.encode)
  else [2] ++ (reachedF (x.1.A, x.2.1)).map Bool.toNat

/-- The check, and the answer if the check succeeds. -/
noncomputable def finish (x : Prepared × List ℕ × List ℤ) : Option (List ℕ) :=
  if checkF (x.1.A, x.2) then some (answer x) else none

/-- The number of random bits of an attempt. If the net inflows do not sum to zero, none are needed. -/
def attemptBits (P : Prepared) : ℕ :=
  if P.balanced then loopBits P.A.h else 0

/-- One attempt of Algorithm 2 with the random bits `x.2`. -/
noncomputable def attempt (x : Prepared × List Bool) : Option (List ℕ) :=
  if x.1.balanced then
    (loopF (x.1.A, x.2)).bind fun p => (roundF (x.1.A, p)).bind fun y => finish (x.1, y)
  else some [0]

/-! ## Stored instances -/

section Stored

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)}

theorem k_eq {k : ℕ} (num : J.groups ⊕ Fin n × Bool ≃ Fin k) : k = J.groups.card + 2 * n := by
  have h := Fintype.card_congr num
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at h
  omega

theorem isStored_A {P : Prepared} (h : P.IsStored) : P.A.IsStored := by
  obtain ⟨n, m, J, num, hn, hJ, hP⟩ := h
  exact ⟨n, m, J, num, hn, hJ, hP.stored⟩

/-- The numbers `n` and `k` have `O(h)` bits. -/
theorem stored_bounds {A : StoredInstance} (h : A.IsStored) :
    A.n + A.n ≤ A.k ∧ Nat.size A.k ≤ A.h + 1 := by
  obtain ⟨n, m, J, num, hn, hJ, hA⟩ := h
  have hk := k_eq num
  refine ⟨by rw [hA.n_eq]; omega, ?_⟩
  have h1 : 2 ^ 128 * (2 + Fintype.card (Fin n) + J.numArcs + J.augmented.maxCapacity +
      J.augmented.maxCost + J.augmented.maxInflow) ≤ 2 ^ J.logN :=
    Nat.le_pow_clog (by norm_num) _
  have h2 : J.numArcs = J.groups.card + 2 * n := by simp [FlowInstance.numArcs]
  rw [Nat.size_le, hA.h_eq, pow_succ]
  omega

variable {A : StoredInstance} {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k}

theorem getD_eq {X : Type*} {l : List X} {i : ℕ} (d : X) (h : i < l.length) : l.getD i d = l[i] := by
  simp [h]

/-- The test for the root arcs is correct. -/
theorem rootFree_iff (hA : A.Stores J num) {f : List ℕ} (hf : f.length = A.k) :
    rootFree (A, f) = true ↔ ∀ a, flowVector num f (.inr a) = 0 := by
  have hk := k_eq num
  have hs : A.k - (A.n + A.n) = J.groups.card := by rw [hA.n_eq]; omega
  have hlt : ∀ i, (num i : ℕ) < f.length := fun i => by rw [hf]; exact (num i).isLt
  have hv : ∀ i, flowVector num f i = 0 ↔ f[(num i : ℕ)]'(hlt i) = 0 := fun i => by
    rw [flowVector, getD_eq _ (hlt i), Nat.cast_eq_zero]
  unfold rootFree
  dsimp only
  rw [hs, List.all_eq_true]
  constructor
  · rintro h ⟨v, b⟩
    rw [hv]
    have h1 := hA.root_num v b
    have h2 : J.groups.card ≤ (num (.inr (v, b)) : ℕ) := by rw [h1]; omega
    refine of_decide_eq_true (h _ (List.mem_iff_getElem.mpr
      ⟨(num (.inr (v, b)) : ℕ) - J.groups.card, ?_, ?_⟩))
    · rw [List.length_drop, hf]
      have := (num (.inr (v, b))).isLt
      omega
    · rw [List.getElem_drop]
      congr 1
      omega
  · intro h y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_drop, hf] at hj
    rw [List.getElem_drop, decide_eq_true_iff]
    let i : Fin A.k := ⟨J.groups.card + j, by omega⟩
    rcases hi : num.symm i with g | a
    · have h1 := hA.group_lt g
      rw [← hi, Equiv.apply_symm_apply] at h1
      have h1 : J.groups.card + j < J.groups.card := h1
      omega
    · have h1 := (hv _).mp (h a)
      simp only [← hi, Equiv.apply_symm_apply] at h1
      exact h1

end Stored

/-! ## Correctness -/

section Correct

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {P : Prepared}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin P.A.k} {f : List ℕ} {q : List ℤ}

theorem arcs_length (hP : P.Stores J num) : P.arcs.length = m := by
  rw [hP.arcs, List.length_ofFn]

/-- What the check says. -/
theorem check_spec (hn : 1 ≤ n) (hJ : ∑ v, J.inflow v = 0) (hP : P.Stores J num)
    (hfq : P.A.IsPair f q) : checkF (P.A, f, q) = true ↔
      J.augmented.IsFeasible (flowVector num f) ∧
        J.augmented.IsCertifying (flowVector num f) (integralPrices n q) :=
  check_program.choose_spec.1 n m J P.A num hn hJ hP.stored f q hfq

/-- The flow of the given instance, when no root arc carries flow (Lemmas 4.20(a) and 4.21(a)). -/
theorem expand_spec (hn : 1 ≤ n) (hJ : ∑ v, J.inflow v = 0) (hP : P.Stores J num)
    (hfq : P.A.IsPair f q) (hc : checkF (P.A, f, q) = true) (hr : rootFree (P.A, f) = true) :
    (expandF (P, f)).length = m ∧ J.IsFeasible (fun i => ((expandF (P, f)).getD i 0 : ℝ)) ∧
      J.IsCertifying (fun i => ((expandF (P, f)).getD i 0 : ℝ)) (fun v => (q.getD v 0 : ℝ)) := by
  obtain ⟨h1, h2⟩ := (check_spec hn hJ hP hfq).mp hc
  obtain ⟨h3, h4⟩ := (lemma_4_20 J hJ _ _ h1 h2).1 ((rootFree_iff hP.stored hfq.f_length).mp hr)
  obtain ⟨h5, h6, h7⟩ := lemma_4_21_program.choose_spec.1 n m J P num hn hJ hP f hfq.f_length h3
  exact ⟨h5, h6, h7 _ h4⟩

theorem reached_spec (hn : 1 ≤ n) (hJ : ∑ v, J.inflow v = 0) (hP : P.Stores J num)
    (hf : f.length = P.A.k) : (reachedF (P.A, f)).length = n ∧
      ∀ v : Fin n, (reachedF (P.A, f)).getD v false = true ↔ v ∈ J.reachedSet (flowVector num f) :=
  reachedSet_program.choose_spec.1 n m J P.A num hn hJ hP.stored f hf

/-- "The algorithm leaves its loop only when `f` is an integral feasible flow of the augmented instance with
integral certifying prices `q`. Then Lemmas 4.20 and 4.21 show that the answer is an integral feasible flow
with certifying prices or an infeasibility certificate, and Lemma 4.3 shows that it is correct." -/
theorem answer_correct (hn : 1 ≤ n) (hJ : ∑ v, J.inflow v = 0) (hP : P.Stores J num)
    (hfq : P.A.IsPair f q) (hc : checkF (P.A, f, q) = true) :
    ∃ a : Answer (Fin n) (Fin m), a.IsCorrect J ∧ answer (P, f, q) = a.encode := by
  unfold answer
  by_cases hr : rootFree (P.A, f) = true
  · obtain ⟨h1, h2, h3⟩ := expand_spec hn hJ hP hfq hc hr
    refine ⟨.flow (fun i => (expandF (P, f)).getD i 0) (fun v => q.getD v 0),
      ⟨(lemma_4_3 J).1 _ _ h2 h3, h3⟩, ?_⟩
    have hq : n < q.length := by rw [hfq.q_length, hP.stored.n_eq]; omega
    rw [ite_eq_left hr]
    unfold Answer.encode
    dsimp only
    rw [List.singleton_append, List.cons_append]
    refine congrArg (List.cons 1) (congrArg₂ _ ?_ ?_)
    · refine List.ext_getElem (by simp [h1]) fun i hi hi' => ?_
      simp [List.getElem?_eq_getElem hi]
    · rw [hP.stored.n_eq]
      refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
      have hi2 : i < n := by simpa using hi'
      simp [List.getElem?_eq_getElem (hi2.trans hq)]
  · obtain ⟨h1, h2⟩ := (check_spec hn hJ hP hfq).mp hc
    obtain ⟨h3, h4⟩ := reached_spec hn hJ hP hfq.f_length
    have h5 : ∃ a, flowVector num f (.inr a) ≠ 0 := by
      by_contra h
      push Not at h
      exact hr ((rootFree_iff hP.stored hfq.f_length).mpr h)
    refine ⟨.blocked (J.reachedSet (flowVector num f)),
      (lemma_4_21 J hJ).2 _ ((lemma_4_20 J hJ _ _ h1 h2).2 h5), ?_⟩
    rw [ite_eq_right hr]
    unfold Answer.encode
    rw [List.singleton_append]
    refine congrArg (List.cons 2) (List.ext_getElem (by simp [h3]) fun i hi hi' => ?_)
    have hi2 : i < n := by simpa using hi'
    have h6 := h4 ⟨i, hi2⟩
    rw [getD_eq _ (by omega)] at h6
    simp only [List.getElem_map, List.getElem_finRange]
    change _ = if (⟨i, hi2⟩ : Fin n) ∈ J.reachedSet (flowVector num f) then 1 else 0
    by_cases h7 : (⟨i, hi2⟩ : Fin n) ∈ J.reachedSet (flowVector num f)
    · rw [ite_eq_left h7, h6.mpr h7]
      rfl
    · rw [ite_eq_right h7, Bool.eq_false_iff.mpr (h6.not.mpr h7)]
      rfl

/-- The prices that Algorithm 1 returns satisfy the assumptions of Proposition 4.19, and the numbers that
its algorithm returns can be tested. -/
theorem round_spec (hn : 1 ≤ n) (hJ : ∑ v, J.inflow v = 0) (hP : P.Stores J num) {p : List ℤ}
    (hp : P.A.IsPrices p) :
    (∀ f q, roundF (P.A, p) = some (f, q) → P.A.IsPair f q ∧ J.augmented.IsFeasible (flowVector num f)) ∧
      ∀ y Pstar, J.IsOptimalPair y Pstar →
        priceError num y Pstar ((J.bigN : ℝ) ^ 8) p ≤ J.bigD / 32 →
        ∃ f q, roundF (P.A, p) = some (f, q) ∧
          J.augmented.IsCertifying (flowVector num f) (integralPrices n q) :=
  prop_4_19.choose_spec.1 n m J P.A num hn hJ hP.stored p hp.toIsPriceList

/-- Every answer of an attempt is correct. -/
theorem attempt_correct (hn : 1 ≤ n) (hb : P.balanced = true ↔ ∑ v, J.inflow v = 0)
    (hP : ∑ v, J.inflow v = 0 → ∃ num, P.Stores J num) {β : List Bool}
    (hβ : β.length = attemptBits P) {l : List ℕ} (h : attempt (P, β) = some l) :
    ∃ a : Answer (Fin n) (Fin m), a.IsCorrect J ∧ l = a.encode := by
  unfold attempt at h
  by_cases hbal : P.balanced = true
  · have hJ := hb.mp hbal
    obtain ⟨num, hP⟩ := hP hJ
    rw [ite_eq_left hbal] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨f, q⟩, hfq, h⟩ := Option.bind_eq_some_iff.mp h
    have hp' := lemma_4_14.choose_spec.1 P.A β ⟨n, m, J, num, hn, hJ, hP.stored⟩
      (hβ.trans (ite_eq_left hbal)) p hp
    have hpair := ((round_spec hn hJ hP hp').1 f q hfq).1
    unfold finish at h
    by_cases hc : checkF (P.A, f, q) = true
    · rw [ite_eq_left hc] at h
      obtain ⟨a, ha, he⟩ := answer_correct hn hJ hP hpair hc
      exact ⟨a, ha, (Option.some.inj h).symm.trans he⟩
    · rw [ite_eq_right hc] at h
      cases h
  · rw [ite_eq_right hbal] at h
    exact ⟨.unbalanced, fun hJ => hbal (hb.mpr hJ), (Option.some.inj h).symm⟩

/-- If Algorithm 1 returns prices with error at most `D/32`, then the attempt gives an answer. -/
theorem attempt_isSome (hn : 1 ≤ n) (hJ : ∑ v, J.inflow v = 0) (hP : P.Stores J num)
    (hbal : P.balanced = true) {β : List Bool} (hβ : β.length = loopBits P.A.h)
    {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ} (hy : J.IsOptimalPair y Pstar) {p : List ℤ}
    (hp : loopF (P.A, β) = some p)
    (he : priceError num y Pstar ((J.bigN : ℝ) ^ 8) p ≤ J.bigD / 32) :
    (attempt (P, β)).isSome = true := by
  have hp' := lemma_4_14.choose_spec.1 P.A β ⟨n, m, J, num, hn, hJ, hP.stored⟩ hβ p hp
  obtain ⟨h1, h2⟩ := round_spec hn hJ hP hp'
  obtain ⟨f, q, hfq, hq⟩ := h2 y Pstar hy he
  obtain ⟨hpair, hf⟩ := h1 f q hfq
  have hc := (check_spec hn hJ hP hpair).mpr ⟨hf, hq⟩
  unfold attempt
  dsimp only
  rw [ite_eq_left hbal, hp, Option.bind_some, hfq, Option.bind_some, finish, ite_eq_left hc]
  rfl

end Correct

end Theorem1_1

end MinCostFlowRandomizedNearLinear
