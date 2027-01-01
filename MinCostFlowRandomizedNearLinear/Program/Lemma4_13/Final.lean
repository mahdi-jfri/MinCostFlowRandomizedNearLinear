module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Calc

/-!
# Lemma 4.13: the new prices of the program

The stored new prices are the prices `newPrices` of Algorithm 3, and they have error at most `D/32` if the
tests are good for the ideal change of prices.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

open Matrix

theorem foldl_add {Y : Type*} (f : Y → ℤ) (l : List Y) (s : ℤ) :
    l.foldl (fun s y => s + f y) s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    ring

theorem sum_map_eq {N : ℕ} (f : ℕ → ℤ) {l : List ℕ} (hl : l.Nodup) (h : ∀ i ∈ l, i < N) :
    (l.map f).sum = ∑ i : Fin N, if (i : ℕ) ∈ l then f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ l then f i else 0) N, ← Finset.sum_filter,
    ← List.sum_toFinset f hl]
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  rw [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun hi => ⟨h i hi, hi⟩, fun hi => hi.2⟩

/-- `up √L` for `L = 2^(e + 1)`. -/
theorem up_sqrt (e : ℕ) : up √((2 : ℝ) ^ (e + 1)) = 2 ^ ((e + 2) / 2) := by
  have h : up √((2 : ℝ) ^ (e + 1)) = 2 ^ (((e + 2) / 2 : ℕ) : ℤ) := by
    apply up_eq
    · have e1 : (((e + 2) / 2 : ℕ) : ℤ) - 1 = ((e / 2 : ℕ) : ℤ) := by omega
      rw [e1, zpow_natCast]
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    · rw [zpow_natCast]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [h, zpow_natCast]

section Final

variable {A : StoredInstance} {j : ℕ} {p : List ℤ} {T : TestOutput}

/-- The numbers `priceStep`. -/
theorem priceStep_eq (hB : Bounds A) (hT : T.IsTestList (testInput A (edgeList A j p)))
    (hj : j ≤ 18 * A.h) (out : List ℤ) (i : Fin T.tests.length) :
    (priceStep A j (scaleExps A (edgeList A j p) (signRows A (edgeList A j p) T) T.tests.length)
      out i : ℝ) / 2 ^ (12 * A.h) =
      (1 - moveRest) * bigQ A.h / (2 ^ j / 2 ^ (10 * A.h)) * ((calcOf A j p T).value out i /
        (2 ^ (16 + scaleExp A j p T i) / 2 ^ (20 * A.h))) := by
  have h0 := hB.h_ge
  have h1 := scaleExp_le (j := j) (p := p) (T := T) hB i
  have h2 := (kappaExp_le h0).1
  have hL : up √((calcOf A j p T).L : ℝ) = 2 ^ ((kappaExp A.h + 2) / 2) := by
    rw [← up_sqrt]
    change up √((1 * 2 ^ (kappaExp A.h + 1) : ℕ) : ℝ) = _
    push_cast
    rw [one_mul]
  have hv : (calcOf A j p T).value out i = (out.getD (i : ℕ) 0 : ℝ) *
      (calcError A.h / (256 * (2 ^ ((kappaExp A.h + 2) / 2)) ^ 2)) := by
    rw [← hL, ← ε_calcOf (A := A) (j := j) (p := p) (T := T)]
    rfl
  rw [hv, calcError, moveRest, priceStep, getD_scaleExps hB hT i.2]
  set b := scaleExp A j p T i
  set f := (kappaExp A.h + 2) / 2
  set o := out.getD (i : ℕ) 0
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (show 68 + f * 2 + j + b ≤ 42 * A.h by omega)
  have hQ := Lemma5_8.one_le_bigQ A.h
  have hQ0 : (bigQ A.h : ℝ) ≠ 0 := by linarith
  have h3 : (2 : ℝ) ^ (12 * A.h) * (2 ^ (10 * A.h) * 2 ^ (20 * A.h)) =
      2 ^ 68 * (2 ^ f) ^ 2 * 2 ^ j * 2 ^ b * 2 ^ g := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← hg]
    congr 1
    ring
  have h4 : 42 * A.h - (68 + f * 2 + j + b) = g := by omega
  simp only [h4]
  push_cast
  rw [pow_add 2 16 b]
  field_simp
  linear_combination (-(o : ℝ)) * (2 ^ 16 - 1) * h3

theorem length_finalPrices (b : List ℕ) (out : List ℤ) :
    (finalPrices A j p T b out).length = A.n + 1 + A.k := by
  simp [finalPrices, groundPrices]

theorem root_finalPrices (b : List ℕ) (out : List ℤ) : (finalPrices A j p T b out).getD A.n 0 = 0 := by
  rw [finalPrices, groundPrices, getD_map_range _ (by omega), sub_self]

section Prices

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k}
  (hA : A.Stores J num) (hB : Bounds A) (hT : T.IsTestList (testInput A (edgeList A j p)))
  (hc : ∀ e < 2 * A.k, expOf A (costOf A j p e) ≤ 20 * A.h)

/-- The tests, with the names of the vertices of the split graph. -/
noncomputable def testsOf (hA : A.Stores J num) (T : TestOutput) (i : Fin T.tests.length) :
    Finset (SplitVertex J) := pull (vertexEquiv hA) (T.test (A.n + 1 + A.k) i)

include hB hT hc in
theorem testScale_testsOf (i : Fin T.tests.length) :
    testScale J.splitGraph (J.edgeScales (scaleAt J j) (priceVector num p)) (testsOf hA T i) =
      2 ^ (16 + scaleExp A j p T i) / 2 ^ (20 * A.h) :=
  ((renames hA hB j p).testScale _).trans (testScale_eq hB hT hc i)

include hT in
/-- The prices before they are grounded. -/
theorem rawPrices_eq (W : List ℤ) (x : SplitVertex J) :
    ((rawPrices A p T W).getD (splitNumber num x) 0 : ℤ) = p.getD (splitNumber num x) 0 +
      ∑ i : Fin T.tests.length, if x ∈ testsOf hA T i then W.getD i 0 else 0 := by
  have hx : splitNumber num x < A.n + 1 + A.k := by rw [hA.n_eq]; exact splitNumber_lt x
  have h1 : splitNumber num x < T.member.length := by rw [hT.member_length]; exact hx
  obtain ⟨g1, -, g2⟩ := hT.member _ (List.getElem_mem h1)
  have h2 : T.member[splitNumber num x] = T.member.getD (splitNumber num x) [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    rfl
  rw [h2] at g1 g2
  rw [rawPrices, getD_map_range _ hx, foldl_add, sum_map_eq _ g1 g2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := hT.mem_member ⟨splitNumber num x, hx⟩ i
  have h4 : x ∈ testsOf hA T i ↔ (⟨splitNumber num x, hx⟩ : Fin (A.n + 1 + A.k)) ∈
      T.test (A.n + 1 + A.k) i := mem_pull
  exact if_congr (h3.trans h4.symm) rfl rfl

include hB hT hc in
/-- The program computes the prices of the last two lines of Algorithm 3. -/
theorem priceVector_finalPrices (hj : j ≤ 18 * A.h) (out : List ℤ) :
    priceVector num (finalPrices A j p T
      (scaleExps A (edgeList A j p) (signRows A (edgeList A j p) T) T.tests.length) out) =
      J.newPrices (scaleAt J j) (priceVector num p) (testsOf hA T) ((calcOf A j p T).value out) := by
  set b := scaleExps A (edgeList A j p) (signRows A (edgeList A j p) T) T.tests.length with hb
  set W := (List.range T.tests.length).map (priceStep A j b out) with hW
  -- the prices before they are grounded
  have key : ∀ x : SplitVertex J, ((rawPrices A p T W).getD (splitNumber num x) 0 : ℝ) /
      2 ^ (12 * A.h) = priceVector num p x + (1 - moveRest) * bigQ J.logN / scaleAt J j *
        ∑ i, (calcOf A j p T).value out i / testScale J.splitGraph
          (J.edgeScales (scaleAt J j) (priceVector num p)) (testsOf hA T i) * ind (testsOf hA T i) x :=
      fun x => by
    rw [rawPrices_eq hA hT, priceVector_eq hA]
    push_cast
    rw [add_div, Finset.sum_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [testScale_testsOf hA hB hT hc, scaleAt_eq hA, ← hA.h_eq, ind]
    split
    · rw [mul_one, ← priceStep_eq hB hT hj out i, hW, getD_map_range _ i.2]
    · simp
  funext x
  have hx : splitNumber num x < A.n + 1 + A.k := by rw [hA.n_eq]; exact splitNumber_lt x
  have hr : splitNumber num (.inl none : SplitVertex J) = A.n := hA.n_eq.symm
  rw [priceVector_eq hA, finalPrices, groundPrices, getD_map_range _ hx, ← hr]
  push_cast
  rw [sub_div, key, key]
  rfl

include hB hT hc in
/-- `r_i = (γ d - B_s X)(S_i) / V_i`. -/
theorem missing_eq (i : Fin T.tests.length) :
    missing A j p T i = J.missingInflow (scaleAt J j) (priceVector num p) (testsOf hA T) i := by
  let τ := edgeEquiv hA hB j p
  have h1 := congrFun (Lemma5_8.transpose_mulVec_idealFlow J (y := J.midpoint) rfl (scaleAt J j)
    (priceVector num p) (testsOf hA T)) i
  rw [← h1, missing, flowSum, Int.cast_sum, Finset.sum_div, Finset.sum_div,
    ← m_testInput hB j p, ← Fin.sum_univ_eq_sum_range (fun e => (((if (i : ℕ) ∈ T.crossing.getD e []
      then (if tailIn A T e i then -flowOf A j (costOf A j p e) e else flowOf A j (costOf A j p e) e)
      else 0 : ℤ) : ℝ) / 2 ^ (22 * A.h) / (2 ^ (16 + scaleExp A j p T i) / 2 ^ (20 * A.h)))),
    ← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h2 : ind (testsOf hA T i) (J.splitGraph.tgt e) - ind (testsOf hA T i) (J.splitGraph.src e) =
      if (i : ℕ) ∈ T.crossing.getD (τ e) [] then (if tailIn A T (τ e) i then -1 else 1) else 0 := by
    rw [← ind_sub_ind hB hT, (renames hA hB j p).src, (renames hA hB j p).tgt, testsOf, ind_pull,
      ind_pull]
    rfl
  have h3 := flowOf_eq hA hB j p e
  have ha : J.edgeScales (scaleAt J j) (priceVector num p) e ≠ 0 := (Lemma5_8.edgeScale_pos _).ne'
  change _ = testMatrix _ _ _ e i * J.idealFlow _ _ _ e
  rw [testMatrix_apply, testScale_testsOf hA hB hT hc, FlowInstance.idealFlow, h3, h2]
  have h4 : ((τ e : Fin _) : ℕ) = edgeNo num e := rfl
  rw [h4]
  push_cast
  field_simp
  split
  · split <;> ring
  · ring

end Prices

end Final

end MinCostFlowRandomizedNearLinear.Lemma4_13
