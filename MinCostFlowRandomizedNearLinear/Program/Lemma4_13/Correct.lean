module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Final

/-!
# Lemma 4.13: Algorithm 3 is correct

The function `priceChange` with the programs of Lemmas 5.3 and 5.6 has the properties of Lemma 4.13.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

open Matrix

/-! ## The sizes of the results -/

section Sizes

variable {A : StoredInstance} {j : ℕ} {p : List ℤ} {T : TestOutput}

theorem abs_priceStep_le (hB : Bounds A) {b : List ℕ} {out : List ℤ}
    (ho : ∀ a ∈ out, |a| ≤ 2 ^ (300 * (256 * A.h))) (i : ℕ) :
    |out.getD i 0 * 2 ^ (42 * A.h - (68 + (kappaExp A.h + 2) / 2 * 2 + j + b.getD i 0))| ≤
      2 ^ (76842 * A.h) ∧ |priceStep A j b out i| ≤ 2 ^ (77000 * A.h) := by
  have h0 := hB.h_ge
  have h1 : |out.getD i 0 * 2 ^ (42 * A.h - (68 + (kappaExp A.h + 2) / 2 * 2 + j + b.getD i 0))| ≤
      2 ^ (76842 * A.h) := by
    rw [abs_mul, abs_of_nonneg (a := (2 : ℤ) ^ _) (by positivity)]
    calc _ ≤ (2 : ℤ) ^ (300 * (256 * A.h)) * 2 ^ (42 * A.h) :=
          mul_le_mul (abs_getD_le (by positivity) ho i)
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity) (by positivity)
      _ = 2 ^ (76842 * A.h) := by rw [← pow_add]; congr 1; ring
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℤ) ^ (76842 * A.h) * 2 ^ 17 ≤ 2 ^ (77000 * A.h) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [priceStep]
  set z := out.getD i 0 * 2 ^ (42 * A.h - (68 + (kappaExp A.h + 2) / 2 * 2 + j + b.getD i 0))
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- The new price of `v` before it is grounded, with room for all partial sums. -/
theorem abs_sum_steps_le (hB : Bounds A) (hp : A.IsPrices p)
    (hT : T.IsTestList (testInput A (edgeList A j p))) {W : List ℤ}
    (hW : ∀ a ∈ W, |a| ≤ 2 ^ (77000 * A.h)) (v : ℕ) :
    |p.getD v 0| + ((T.member.getD v []).map fun i => |W.getD i 0|).sum ≤ 2 ^ (78000 * A.h) := by
  have h0 := hB.h_ge
  have h1 := abs_getD_le (by positivity) hp.le v
  have hlen : (T.member.getD v []).length ≤ 2 ^ A.h := by
    rw [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge v T.member.length with hv | hv
    · rw [List.getElem?_eq_getElem hv]
      refine (hT.member _ (List.getElem_mem hv)).2.1.trans ?_
      change kappa A.h ≤ _
      rw [kappa_eq]
      exact Nat.pow_le_pow_right (by norm_num) (by have := (kappaExp_le h0).1; omega)
    · rw [List.getElem?_eq_none hv]
      exact Nat.zero_le _
  have h2 : ((T.member.getD v []).map fun i => |W.getD i 0|).sum ≤
      ((T.member.getD v []).length : ℤ) * 2 ^ (77000 * A.h) := by
    have := List.sum_le_length_nsmul ((T.member.getD v []).map fun i => |W.getD i 0|)
      (2 ^ (77000 * A.h)) fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact abs_getD_le (by positivity) hW i
    simpa using this
  have h3 : ((T.member.getD v []).length : ℤ) * 2 ^ (77000 * A.h) ≤ 2 ^ (77001 * A.h) := by
    calc _ ≤ (2 : ℤ) ^ A.h * 2 ^ (77000 * A.h) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; ring
  have h4 : (2 : ℤ) ^ (43 * A.h) ≤ 2 ^ (77001 * A.h) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h5 : (2 : ℤ) ^ (77001 * A.h) * 2 ≤ 2 ^ (78000 * A.h) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem abs_rawPrices_le (hB : Bounds A) (hp : A.IsPrices p)
    (hT : T.IsTestList (testInput A (edgeList A j p))) {W : List ℤ}
    (hW : ∀ a ∈ W, |a| ≤ 2 ^ (77000 * A.h)) : ∀ a ∈ rawPrices A p T W, |a| ≤ 2 ^ (78000 * A.h) := by
  intro a ha
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  refine le_trans ?_ (abs_sum_steps_le hB hp hT hW v)
  rw [foldl_add]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  generalize T.member.getD v [] = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem abs_steps_le (hB : Bounds A) {b : List ℕ} {out : List ℤ} {N : ℕ}
    (ho : ∀ a ∈ out, |a| ≤ 2 ^ (300 * (256 * A.h))) :
    ∀ a ∈ (List.range N).map (priceStep A j b out), |a| ≤ 2 ^ (77000 * A.h) := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact (abs_priceStep_le hB ho i).2

theorem abs_finalPrices_le (hB : Bounds A) (hp : A.IsPrices p)
    (hT : T.IsTestList (testInput A (edgeList A j p))) {b : List ℕ} {out : List ℤ}
    (ho : ∀ a ∈ out, |a| ≤ 2 ^ (300 * (256 * A.h))) :
    ∀ a ∈ finalPrices A j p T b out, |a| ≤ 2 ^ (100000 * A.h) := by
  intro a ha
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  have h0 := hB.h_ge
  have h1 := abs_getD_le (by positivity) (abs_rawPrices_le hB hp hT (abs_steps_le (j := j) (b := b)
    (N := T.tests.length) hB ho)) v
  have h2 := abs_getD_le (by positivity) (abs_rawPrices_le hB hp hT (abs_steps_le (j := j) (b := b)
    (N := T.tests.length) hB ho)) A.n
  have h3 : (2 : ℤ) ^ (78000 * A.h) * 2 ≤ 2 ^ (100000 * A.h) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (abs_sub _ _).trans ?_
  linarith

/-- The input of Lemma 5.3 satisfies its assumptions if the second line of Algorithm 3 reports no
failure. -/
theorem isValid_testInput (hB : Bounds A)
    (hc : ∀ e < 2 * A.k, expOf A (costOf A j p e) ≤ 20 * A.h) :
    (testInput A (edgeList A j p)).IsValid := by
  have h0 := hB.h_ge
  have h1 := hB.n_lt
  have h2 := hB.k_le
  refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · change 64 ≤ A.h
    omega
  · change 1 ≤ A.n + 1 + A.k
    omega
  · rw [m_testInput hB]
    change A.n + 1 + A.k + 2 * A.k ≤ 2 ^ A.h
    omega
  · rw [m_testInput hB]
    simp [testInput, edgeList]
  · simp only [testInput, edgeList, List.map_map, List.mem_map, List.mem_range] at hx
    obtain ⟨e, he, rfl⟩ := hx
    change |(-(expOf A (costOf A j p e) : ℤ))| ≤ 20 * (A.h : ℕ)
    rw [abs_neg, Nat.abs_cast]
    exact_mod_cast hc e he

end Sizes

/-! ## The error -/

theorem bitProb_mono {R : ℕ} {P P' : List Bool → Prop} (h : ∀ β, β.length = R → P β → P' β) :
    bitProb R P ≤ bitProb R P' := by
  classical
  rw [bitProb, bitProb]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.2 (Finset.card_le_card fun β hβ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
  exact h _ (List.length_ofFn) hβ

theorem mulVec_congr {B B' I : Type*} [Fintype I] {M : Matrix B I ℝ} {M' : Matrix B' I ℝ} {e : B}
    {e' : B'} (h : ∀ i, M e i = M' e' i) (π : I → ℝ) : (M *ᵥ π) e = (M' *ᵥ π) e' := by
  simp only [mulVec, dotProduct, h]

section Error

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} {j : ℕ} {p : List ℤ}

theorem isPriceState (hA : A.Stores J num) (hbal : ∑ v, J.inflow v = 0) (hj : j ≤ 18 * A.h)
    (hp : A.IsPrices p) {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}
    (hy : J.IsOptimalPair y Pstar) :
    IsPriceState J y Pstar (scaleAt J j) (priceVector num p) := by
  have hN : (J.bigN : ℝ) = 2 ^ A.h := by rw [FlowInstance.bigN, hA.h_eq]; push_cast; rfl
  refine ⟨hbal, hy, ⟨(j : ℤ) - (10 * A.h : ℕ), ?_⟩, ?_, ?_, ?_⟩
  · rw [scaleAt_eq hA, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  · rw [scaleAt, div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · rw [scaleAt_eq hA, hN, ← pow_mul, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have h1 : splitNumber num (.inl none : SplitVertex J) = A.n := hA.n_eq.symm
    rw [FlowInstance.IsGrounded, priceVector_eq hA, h1, hp.root]
    simp

/-- The second line of Algorithm 3 reports no failure if the error is at most `D/8`: then `a_e ≥ N^-19`. -/
theorem expOf_le_of_error [Nonempty (Fin n)] (hA : A.Stores J num) (hB : Bounds A)
    {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}
    (h : IsPriceState J y Pstar (scaleAt J j) (priceVector num p))
    (hE : priceError num y Pstar (scaleAt J j) p ≤ J.bigD / 8) :
    ∀ e < 2 * A.k, expOf A (costOf A j p e) ≤ 20 * A.h := by
  intro e he
  obtain ⟨e', he'⟩ := (edgeEquiv hA hB j p).surjective (edgeFin hB j p he)
  obtain rfl : edgeNo num e' = e := congrArg Fin.val he'
  have h1 := ((lemma_5_8 h hE).1 e').1
  have hN : (J.bigN : ℝ) = 2 ^ A.h := by rw [FlowInstance.bigN, hA.h_eq]; push_cast; rfl
  rw [edgeScales_eq hA, hN, ← pow_mul, inv_le_inv₀ (by positivity) (by positivity),
    pow_le_pow_iff_right₀ (by norm_num)] at h1
  omega

/-- If the tests are good for the ideal change of prices, then the price calculation returns a vector, and
the new prices have error at most `D/32`. -/
theorem priceError_finalPrices_le [Nonempty (Fin n)] (hA : A.Stores J num) (hB : Bounds A)
    (hj : j ≤ 18 * A.h) {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}
    (h : IsPriceState J y Pstar (scaleAt J j) (priceVector num p))
    (hE : priceError num y Pstar (scaleAt J j) p ≤ J.bigD / 8) {T : TestOutput}
    (hT : T.IsTestList (testInput A (edgeList A j p))) {π : Fin T.tests.length → ℝ}
    (hπ : testMatrix (testInput A (edgeList A j p)).G.graph (testInput A (edgeList A j p)).scale
      (T.test _) *ᵥ π = fun e => (testInput A (edgeList A j p)).scale e *
        ((incidence (testInput A (edgeList A j p)).G.graph)ᵀ *ᵥ
          ((scaleAt J j • (Pstar - priceVector num p)) ∘ (vertexEquiv hA).symm)) e)
    (hsum : ∑ i, |π i| ≤ bigQ A.h / 2 * ∑ e, |(testInput A (edgeList A j p)).scale e *
        ((incidence (testInput A (edgeList A j p)).G.graph)ᵀ *ᵥ
          ((scaleAt J j • (Pstar - priceVector num p)) ∘ (vertexEquiv hA).symm)) e|)
    {F₂ : CalcInput ℕ ℤ → Option (List ℤ)}
    (hF₂ : (∃ ustar π, IsWitness (calcOf A j p T).M (fun e => rowRules A j p e)
        (fun i => missing A j p T i) (calcOf A j p T).D (calcOf A j p T).ε ustar π) →
      ∃ out, F₂ (calcOf A j p T) = some out ∧ ∃ avg, IsPriceCalculation (calcOf A j p T).M
        (fun e => rowRules A j p e) (fun i => missing A j p T i) (calcOf A j p T).D
        (calcOf A j p T).ε ((calcOf A j p T).value out) avg) :
    ∃ out, F₂ (calcOf A j p T) = some out ∧ priceError num y Pstar (scaleAt J j)
      (finalPrices A j p T (scaleExps A (edgeList A j p) (signRows A (edgeList A j p) T)
        T.tests.length) out) ≤ J.bigD / 32 := by
  have hc := expOf_le_of_error hA hB h hE
  have hR := renames hA hB j p
  set γ := scaleAt J j
  set P := priceVector num p
  let S := testsOf hA T
  let τ := edgeEquiv hA hB j p
  -- the ideal change in the names of the split graph
  have hscale : ∀ e, (testInput A (edgeList A j p)).scale (τ e) *
      ((incidence (testInput A (edgeList A j p)).G.graph)ᵀ *ᵥ
        ((γ • (Pstar - P)) ∘ (vertexEquiv hA).symm)) (τ e) = J.idealPrice Pstar γ P e := fun e =>
    congrArg₂ (· * ·) (hR.scale e) (hR.incidence_mulVec (γ • (Pstar - P)) e)
  have hM₁ : ∀ e i, testMatrix J.splitGraph (J.edgeScales γ P) S e i =
      testMatrix (testInput A (edgeList A j p)).G.graph (testInput A (edgeList A j p)).scale
        (T.test _) (τ e) i := fun e i => hR.testMatrix _ e i
  have hπ' : testMatrix J.splitGraph (J.edgeScales γ P) S *ᵥ π = J.idealPrice Pstar γ P := by
    funext e
    rw [← hscale e, ← congrFun hπ (τ e)]
    exact mulVec_congr (hM₁ e) π
  have hsum' : ∑ i, |π i| ≤ bigQ J.logN / 2 * ∑ e, |J.idealPrice Pstar γ P e| := by
    rw [← Equiv.sum_comp τ, hA.h_eq] at hsum
    simpa only [hscale] using hsum
  have hS : ∀ i, IsTest J.splitGraph (S i) := fun i => hR.isTest (hT.isTest i)
  -- the witness in the names of the rows
  have hw := (isWitness h hE hS hπ' hsum').2
  have hM₂ : ∀ e i, testMatrix J.splitGraph (J.edgeScales γ P) S e i =
      (calcOf A j p T).M ((τ.trans (rowEquiv hB j p T)) e) i := fun e i =>
    (hM₁ e i).trans (testMatrix_eq_M hB hT hc (τ e) i)
  have hrule : ∀ e, edgeRules J γ P e = rowRules A j p ((τ.trans (rowEquiv hB j p T)) e : Fin _) :=
    fun e => by
      funext z
      change edgeRules J γ P e z = rowRules A j p (edgeNo num e) z
      rw [edgeRules, rowRules, scaledCost_eq hA, hA.h_eq]
  have hr : J.missingInflow γ P S = fun i : Fin T.tests.length => missing A j p T i :=
    funext fun i => (missing_eq hA hB hT hc i).symm
  have hD : ((calcOf A j p T).D : ℝ) = J.bigD := by
    change ((A.k * 2 ^ 18 : ℕ) : ℝ) = _
    rw [FlowInstance.bigD, k_eq num, mul_comm]
  have hε : (calcOf A j p T).ε = calcError J.logN := by rw [ε_calcOf, hA.h_eq]
  have hw' := isWitness_rename (τ := τ.trans (rowEquiv hB j p T)) (M' := (calcOf A j p T).M)
    (rule' := fun e => rowRules A j p e) hM₂ hrule hw
  rw [hr, ← hD, ← hε] at hw'
  obtain ⟨out, ho, avg, havg⟩ := hF₂ ⟨_, _, hw'⟩
  refine ⟨out, ho, ?_⟩
  have h1 := isPriceCalculation_rename (τ := τ.trans (rowEquiv hB j p T)) hM₂ hrule havg
  rw [hD, hε] at h1
  have h2 := error_newPrices_le h hE hS hπ' hsum' (by rw [hr]; exact h1)
  rw [priceError, priceVector_finalPrices hA hB hT hc hj out]
  exact h2

end Error

end MinCostFlowRandomizedNearLinear.Lemma4_13
