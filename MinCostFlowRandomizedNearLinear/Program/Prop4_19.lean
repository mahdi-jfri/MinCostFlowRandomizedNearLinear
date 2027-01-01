module

public import MinCostFlowRandomizedNearLinear.Program.Section4Data
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15
public import MinCostFlowRandomizedNearLinear.Program.Check
public import MinCostFlowRandomizedNearLinear.Program.Prop4_19.Euler
public import MinCostFlowRandomizedNearLinear.Program.Prop4_19.Programs

/-!
# Proposition 4.19: from prices to an integral flow and integral prices

The program computes the amounts of Lemma 4.16, rounds them by Lemma 4.15, and rounds the prices with the
common shift of Lemma 4.18.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace RoundProgram

open Matrix BoxProgram CheckProgram

/-! ### The common shift -/

/-- The number `j` that the program finds is good in the sense of Lemma 4.18: `j ≤ n + 1`, and no
fractional part lies in its interval. -/
theorem freeOf_good (A : StoredInstance) (p : List ℤ) :
    freeOf A (marks A p) ≤ A.n + 1 ∧ ∀ v < A.n + 1, bucket A p v ≠ freeOf A (marks A p) := by
  -- an interval has the mark zero exactly when it contains no fractional part
  have hmark : ∀ j < A.n + 2, (marks A p).getD j 0 = 0 ↔ ∀ v < A.n + 1, bucket A p v ≠ j := by
    intro j hj
    have h1 : (marks A p).getD j 0 =
        ∑ v ∈ Finset.range (A.n + 1), if (bucket A p v).natAbs = j then 1 else 0 := by
      rw [marks, getD_scat hj, psum_map_range _ _ _ (fun v => (bucket A p v).natAbs) fun _ => 0]
      simp
    rw [h1, Finset.sum_eq_zero_iff_of_nonneg fun v _ => by split_ifs <;> simp]
    simp only [Finset.mem_range, ite_eq_right_iff, one_ne_zero, imp_false]
    refine forall₂_congr fun v _ => ?_
    have := bucket_nonneg A p v
    omega
  have hfold := foldl_last (fun i => decide ((marks A p).getD i 0 = 0)) (List.range (A.n + 2)) 0
  rcases hfold with ⟨h1, h2⟩ | ⟨-, h⟩
  · have h1 : freeOf A (marks A p) < A.n + 2 := List.mem_range.1 h1
    exact ⟨by omega, (hmark _ h1).1 (of_decide_eq_true h2)⟩
  · -- by Lemma 4.18 some interval is not marked
    exfalso
    obtain ⟨j, hj, hgood⟩ := (lemma_4_18 (W := Fin (A.n + 1)) A.n (Fintype.card_fin _)
      fun v => realPrice A p v).1
    have h1 := of_decide_eq_false (h j (List.mem_range.2 (by omega)))
    refine h1 ((hmark j (by omega)).2 fun v hv hb => hgood ⟨v, hv⟩ ⟨?_, ?_⟩)
    · exact (le_bucket_iff A p v j).1 hb.ge
    · have h2 := (le_bucket_iff A p v (j + 1)).not.1 (by push_cast; omega)
      push_cast at h2
      rw [← add_div]
      exact not_le.1 h2

/-! ### Correctness -/

section Correct

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} (hS : A.Stores J num) {p : List ℤ}

include hS

/-- The rounded prices on the vertices of the augmented instance. -/
theorem integralPrices_newPrices (v : Option (Fin n)) :
    integralPrices n (newPrices A p) v =
      (⌊realPrice A p (vertexNumber v) - (freeOf A (marks A p) / ((n : ℝ) + 2) : ℝ)⌋ : ℝ) := by
  have h1 := floor_shift A p (vertexNumber v) _ (freeOf_good A p).1
  rw [hS.n_eq] at h1
  rw [h1, integralPrices, newPrices, getD_map_range _ _ (by
    rw [hS.n_eq]; exact Nat.lt_succ_of_le (vertexNumber_le v))]

/-- The prices `q = P / N^5` of Lemma 4.17. -/
theorem realPrice_eq (v : Option (Fin n)) :
    priceVector num p (.inl v) / (J.bigN : ℝ) ^ 5 = realPrice A p (vertexNumber v) := by
  rw [priceVector_eq hS, bigN_eq hS, div_div, ← pow_mul, ← pow_add, realPrice,
    show 12 * A.h + A.h * 5 = 17 * A.h by ring]
  rfl

/-- The entries of the output have `O(h)` bits. -/
theorem isPair (hA : Good A) (hp : A.IsPriceList p) {f : List ℕ} (hlen : f.length = A.k)
    (hf : J.augmented.IsFeasible (flowVector num f)) : A.IsPair f (newPrices A p) := by
  have hh := hA.h_pos
  refine ⟨hlen, fun a ha => ?_, by simp [newPrices], fun a ha => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj⟩ := exists_num num (hlen ▸ hi)
    have h1 := hf.le_capacity j
    rw [flowVector, hj, List.getD_eq_getElem _ _ hi, Nat.cast_le] at h1
    exact (h1.trans (capacity_le hS j)).trans (Nat.pow_le_pow_right two_pos (by omega))
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    have h1 : |p.getD v 0| ≤ 2 ^ (43 * A.h) := by
      rcases lt_or_ge v p.length with hv | hv
      · rw [List.getD_eq_getElem _ _ hv]
        exact hp.le _ (List.getElem_mem hv)
      · rw [List.getD_eq_default _ _ hv]
        simp
    -- `|⌊q_v⌋| ≤ N^26`
    have h2 : |floorAt A p v| ≤ 2 ^ (26 * A.h) := by
      have e : (2 : ℤ) ^ (43 * A.h) = 2 ^ (26 * A.h) * 2 ^ (17 * A.h) := by
        rw [← pow_add]; congr 1; ring
      rw [e, abs_le] at h1
      rw [abs_le]
      have h3 : (0 : ℤ) < 2 ^ (17 * A.h) := by positivity
      refine ⟨(Int.le_ediv_iff_mul_le h3).2 (by rw [neg_mul]; exact h1.1), ?_⟩
      exact Int.ediv_le_of_le_mul h3 h1.2
    have h3 : (2 : ℤ) ^ (26 * A.h) + 1 ≤ 2 ^ (32 * A.h) := by
      have h4 : (2 : ℤ) ^ (26 * A.h + 1) ≤ 2 ^ (32 * A.h) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h5 : (1 : ℤ) ≤ 2 ^ (26 * A.h) := one_le_pow₀ (by norm_num)
      rw [pow_succ] at h4
      omega
    rw [abs_le] at h2
    rw [abs_le]
    unfold shifted
    split_ifs <;> constructor <;> omega

variable {Φ : EulerInput → List ℕ}
  (hΦ : ∀ X, X.IsValid → (Φ X).length = X.G.m ∧
    X.toInstance.IsFeasible (fun e => ((Φ X).getD e 0 : ℝ)) ∧
    ∀ e : Fin X.G.m, X.amount e = 0 ∨ X.amount e = X.toInstance.capacity e →
      ((Φ X).getD e 0 : ℝ) = X.amount e)

include hΦ

/-- An answer is an integral feasible flow with integral prices. -/
theorem round_feasible (hn : 1 ≤ n) (hb : ∑ v, J.inflow v = 0) (hp : A.IsPriceList p) {f : List ℕ}
    {q : List ℤ} (h : round Φ (A, p) = some (f, q)) :
    A.IsPair f q ∧ J.augmented.IsFeasible (flowVector num f) := by
  have hA := good hS hn
  unfold round at h
  split_ifs at h with hnear
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := hΦ _ (eulerIn_valid hS hA.h_pos hb hnear)
  have h3 := isFeasible_of_eulerIn hS h2
  exact ⟨isPair hS hA hp (h1.trans (graphOf_m A)) h3, h3⟩

/-- If the error is at most `D / 32`, then the program does not report failure, and its prices are
certifying. -/
theorem round_certifying (hn : 1 ≤ n) (hb : ∑ v, J.inflow v = 0) {y : SplitEdge J → ℝ}
    {Pstar : SplitVertex J → ℝ} (hy : J.IsOptimalPair y Pstar)
    (hE : priceError num y Pstar ((J.bigN : ℝ) ^ 8) p ≤ J.bigD / 32) :
    ∃ f q, round Φ (A, p) = some (f, q) ∧
      J.augmented.IsCertifying (flowVector num f) (integralPrices n q) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hA := good hS hn
  have htr := isTrialAmount hS hA.h_pos p
  -- by Lemma 4.16(a) there is no failure
  have hnear : near A p = true := (near_iff hS p).2 (lemma_4_16 J hb hy hE htr).2.1
  obtain ⟨-, h2, h3⟩ := hΦ _ (eulerIn_valid hS hA.h_pos hb hnear)
  have hfeas := isFeasible_of_eulerIn hS h2
  -- empty and full arcs keep their amounts
  have hkeep : ∀ i, (trial A p (num i) : ℝ) / 2 ^ (3 * A.h) = 0 ∨
      (trial A p (num i) : ℝ) / 2 ^ (3 * A.h) = J.augmented.capacity i →
      flowVector num (Φ (eulerIn A p)) i = (trial A p (num i) : ℝ) / 2 ^ (3 * A.h) := fun i hi => by
    have h4 := h3 (arcE num p i)
    rw [amount_arcE, capacity_arcE hS] at h4
    exact h4 hi
  have hbounds := (lemma_4_16 J hb hy hE htr).1
  -- the common shift
  have hj := freeOf_good A p
  have hshift := (lemma_4_18 (W := Option (Fin n)) n (by simp)
    fun v => realPrice A p (vertexNumber v)).2 (freeOf A (marks A p))
    ⟨hS.n_eq ▸ hj.1, fun v => by
      have := fract_notMem A p (vertexNumber v) _
        (hj.2 _ (by rw [hS.n_eq]; exact Nat.lt_succ_of_le (vertexNumber_le v)))
      rwa [hS.n_eq] at this⟩
  refine ⟨_, _, by rw [round]; exact ite_eq_left hnear, ?_⟩
  rw [isCertifying_iff hS]
  intro i
  have h17 := lemma_4_17 J hb hy hE htr i
  simp only [realPrice_eq hS, Fintype.card_fin] at h17
  have hsh := hshift (J.augmented.cost i) (J.augmented.graph.src i) (J.augmented.graph.tgt i)
  have hred := redCost_num hS (newPrices A p) i
  rw [integralPrices_newPrices hS, integralPrices_newPrices hS] at hred
  constructor
  · intro hi
    have h5 : (trial A p (num i) : ℝ) / 2 ^ (3 * A.h) < J.augmented.capacity i := by
      refine lt_of_le_of_ne (hbounds i).2 fun h => ?_
      rw [hkeep i (.inr h), h] at hi
      exact lt_irrefl _ hi
    have h6 := hsh.1 (h17.1 h5)
    have h7 : (0 : ℝ) ≤ redCost A (newPrices A p) (num i) := by
      rw [hred]; exact_mod_cast h6
    exact_mod_cast h7
  · intro hi
    have h5 : 0 < (trial A p (num i) : ℝ) / 2 ^ (3 * A.h) := by
      refine lt_of_le_of_ne (hbounds i).1 fun h => ?_
      rw [hkeep i (.inl h.symm), ← h] at hi
      exact lt_irrefl _ hi
    have h6 := hsh.2 (h17.2 h5)
    have h7 : (redCost A (newPrices A p) (num i) : ℝ) ≤ 0 := by
      rw [hred]; exact_mod_cast h6
    exact_mod_cast h7

end Correct

/-! ### The running time -/

theorem computes_round {Φ : EulerInput → List ℕ}
    (hΦ : Computes EulerInput.layout Layout.nat.list Φ EulerInput.IsValid EulerInput.size
      fun X => (X.G.n + X.G.m) * (X.l + 1)) :
    Computes inL (Layout.nat.list.prod Layout.int.list).option (round Φ)
      (fun x => x.1.IsStored ∧ x.1.IsPriceList x.2) (fun x => x.1.h) time := by
  have hin : ∀ x : In, x.1.IsStored ∧ x.1.IsPriceList x.2 → InDom x := fun x hx =>
    ⟨good_of_isStored hx.1, hx.2⟩
  let D : In → Prop := fun x => (x.1.IsStored ∧ x.1.IsPriceList x.2) ∧ near x.1 x.2 = true
  have hE : Computes inL EulerInput.layout (fun x => eulerIn x.1 x.2) D (fun x => x.1.h) time :=
    BoxProgram.mono computes_eulerIn (fun x hx => hin x hx.1) 1 fun _ _ => by omega
  have h1 : Computes inL Layout.nat.list (fun x => Φ (eulerIn x.1 x.2)) D (fun x => x.1.h) time := by
    refine comp hΦ hE 12 (fun x hx => ?_) (fun x hx => size_eulerIn (hin x hx.1).1 x.2) fun x hx => ?_
    · obtain ⟨⟨⟨n, m, J, num, hn, hb, hS⟩, -⟩, hnear⟩ := hx
      exact eulerIn_valid hS (good hS hn).h_pos hb hnear
    · have hA := (hin x hx.1).1
      have h2 := hA.n_le_k
      have h3 := hA.k_pos
      have h4 := hA.h_pos
      have h5 : (eulerIn x.1 x.2).G.m = x.1.k := graphOf_m x.1
      have h6 : (eulerIn x.1 x.2).G.n = x.1.n + 1 := rfl
      have h7 : (eulerIn x.1 x.2).l = 3 * x.1.h := rfl
      rw [h5, h6, h7]
      have h8 : (x.1.n + 1 + x.1.k) * (3 * x.1.h + 1) ≤ 3 * x.1.k * (4 * x.1.h) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h9 : 3 * x.1.k * (4 * x.1.h) = 12 * time x := by unfold time; ring
      omega
  have h2 : Computes inL Layout.int.list (fun x => newPrices x.1 x.2) D (fun x => x.1.h) time :=
    BoxProgram.mono computes_newPrices (fun x hx => hin x hx.1) 1 fun _ _ => by omega
  have h3 : Computes inL (Layout.nat.list.prod Layout.int.list).option
      (fun x => some (Φ (eulerIn x.1 x.2), newPrices x.1 x.2)) D (fun x => x.1.h) time :=
    comp (G := Option.some) (TreeFast.some (size := fun _ => 0) (TreeFast.id _ (fun _ => True) _))
      (pair h1 h2) 0 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  have hc : Computes inL .bool (fun x => near x.1 x.2) (fun x => x.1.IsStored ∧ x.1.IsPriceList x.2)
      (fun x => x.1.h) time := BoxProgram.mono computes_near hin 1 fun _ _ => by omega
  exact BoxProgram.mono (hc.ite h3
    (BoxProgram.mono TreeFast.none (fun _ h => h) 0 fun _ _ => by omega)) (fun _ h => h) 2
    fun _ _ => by omega

end RoundProgram

/-- **Proposition 4.19.** Let `γ = N^8`. One program gets prices `P` in a split instance that are multiples of
`N^-12` and at most `N^31` in magnitude. In `O(k h)` word operations on words of `Ω(h)` bits, it reports
failure or returns an integral feasible flow `f` of the augmented instance and integral prices `q`. If
`E_γ(γ (η - B_sᵀ P)) ≤ D/32`, then it does not report failure, and `q` are certifying prices for `f`. -/
theorem prop_4_19 : ∃ F : StoredInstance × List ℤ → Option (List ℕ × List ℤ),
    (∀ (n m : ℕ) (J : FlowInstance (Fin n) (Fin m)) (A : StoredInstance)
      (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k), 1 ≤ n → ∑ v, J.inflow v = 0 → A.Stores J num →
      ∀ p, A.IsPriceList p →
        (∀ f q, F (A, p) = some (f, q) → A.IsPair f q ∧ J.augmented.IsFeasible (flowVector num f)) ∧
        ∀ y Pstar, J.IsOptimalPair y Pstar →
          priceError num y Pstar ((J.bigN : ℝ) ^ 8) p ≤ J.bigD / 32 →
          ∃ f q, F (A, p) = some (f, q) ∧
            J.augmented.IsCertifying (flowVector num f) (integralPrices n q)) ∧
    Computes (StoredInstance.layout.prod Layout.int.list) (Layout.nat.list.prod Layout.int.list).option F
      (fun x => x.1.IsStored ∧ x.1.IsPriceList x.2) (fun x => x.1.h) (fun x => x.1.k * x.1.h) := by
  obtain ⟨Φ, hΦ, hrun⟩ := lemma_4_15_program
  refine ⟨RoundProgram.round Φ, fun n m J A num hn hb hS p hp => ⟨fun f q h => ?_, ?_⟩,
    RoundProgram.computes_round hrun⟩
  · exact RoundProgram.round_feasible hS hΦ hn hb hp h
  · exact fun y Pstar hy hE => RoundProgram.round_certifying hS hΦ hn hb hy hE

end MinCostFlowRandomizedNearLinear
