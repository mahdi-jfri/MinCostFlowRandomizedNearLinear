module

public import MinCostFlowRandomizedNearLinear.Program.EdgeRule
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Tests

/-!
# Lemma 4.13: the input of the price calculation

The stored matrix is the test matrix, the stored vector is `r`, and the stored rules are the edge rules. All
hypotheses of Lemma 5.6 hold with `256 h` in place of `h`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

open Matrix

/-- Every column of a test matrix has absolute sum `a(∂S) / V ≤ 2^-16`. -/
theorem sum_abs_testMatrix_le {W B I : Type*} [Fintype W] [DecidableEq W] [Fintype B]
    {G : DirectedMultigraph W B} {a : B → ℝ} (ha : ∀ e, 0 < a e) (S : I → Finset W) (i : I)
    (hpos : 0 < ∑ e ∈ boundary G (S i), a e) : ∑ e, |testMatrix G a S e i| ≤ (2 ^ 16)⁻¹ := by
  classical
  have hup := Lemma5_8.le_up_of_pos hpos
  have hV : 0 < testScale G a (S i) := by
    rw [testScale]
    have := hpos.trans_le hup
    positivity
  have h1 : ∀ e, |testMatrix G a S e i| =
      (if e ∈ boundary G (S i) then a e else 0) / testScale G a (S i) := fun e => by
    rw [testMatrix_apply, abs_div, abs_mul, abs_of_pos hV, abs_of_pos (ha e)]
    congr 1
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, ind]
    by_cases g1 : G.src e ∈ S i <;> by_cases g2 : G.tgt e ∈ S i <;> simp [g1, g2]
  rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.sum_div, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, div_le_iff₀ hV, testScale]
  linarith

section Calc

variable {A : StoredInstance} {j : ℕ} {p : List ℤ} {T : TestOutput}

/-- The input of Lemma 5.6 in Algorithm 3. -/
abbrev calcOf (A : StoredInstance) (j : ℕ) (p : List ℤ) (T : TestOutput) : CalcInput ℕ ℤ :=
  calcInput A (edgeList A j p) (signRows A (edgeList A j p) T)
    (scaleExps A (edgeList A j p) (signRows A (edgeList A j p) T) T.tests.length) T.tests.length

variable (hB : Bounds A) (hT : T.IsTestList (testInput A (edgeList A j p)))

theorem length_rows : (calcOf A j p T).rows.length = 2 * A.k := by simp [calcInput]

include hB hT in
theorem getD_rows {e : ℕ} (he : e < 2 * A.k) : (calcOf A j p T).rows.getD e [] =
    (T.crossing.getD e []).map fun i => (i, tailIn A T e i, entryExp A j p T e i) := by
  change ((List.range (2 * A.k)).map _).getD e [] = _
  rw [getD_map_range _ he, getD_signRows he, List.map_map, getD_edgeList he]
  refine List.map_congr_left fun i hi => ?_
  simp only [Function.comp_apply, getD_scaleExps hB hT ((nodup_crossing hB hT he).2 i hi)]
  rfl

include hB hT in
theorem mem_rows {row : List (ℕ × Bool × ℕ)} (h : row ∈ (calcOf A j p T).rows) :
    ∃ e < 2 * A.k, row = (T.crossing.getD e []).map
      fun i => (i, tailIn A T e i, entryExp A j p T e i) := by
  obtain ⟨e, he, rfl⟩ := List.getElem_of_mem h
  have he' : e < 2 * A.k := by rwa [length_rows] at he
  refine ⟨e, he', ?_⟩
  rw [← getD_rows hB hT he', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
  rfl

include hB hT in
/-- The stored matrix. -/
theorem M_calcOf (e : Fin (calcOf A j p T).rows.length) (i : Fin T.tests.length) :
    (calcOf A j p T).M e i = if (i : ℕ) ∈ T.crossing.getD e [] then
      SparseRows.value (i, tailIn A T e i, entryExp A j p T e i) else 0 := by
  have he : (e : ℕ) < 2 * A.k := length_rows (A := A) (j := j) (p := p) (T := T) ▸ e.2
  change ((((calcOf A j p T).rows.getD e []).filter fun a => a.1 = (i : ℕ)).map
    SparseRows.value).sum = _
  rw [getD_rows hB hT he]
  exact sum_filter_map Prod.fst SparseRows.value (nodup_crossing hB hT he).1 _ (fun _ => rfl) i

include hB hT in
/-- An edge crosses at most `2 κ` tests, since each of them contains one of its two ends. -/
theorem length_crossing_le {e : ℕ} (he : e < 2 * A.k) :
    (T.crossing.getD e []).length ≤ 2 ^ (kappaExp A.h + 1) := by
  let e' := edgeFin hB j p he
  let G := (testInput A (edgeList A j p)).G
  have hsub : T.crossing.getD e [] ⊆ T.member.getD (G.graph.src e') [] ++
      T.member.getD (G.graph.tgt e') [] := by
    intro i hi
    have h1 := (nodup_crossing hB hT he).2 i hi
    have h2 := (hT.mem_crossing e' ⟨i, h1⟩).1 hi
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rw [List.mem_append]
    by_contra h3
    rw [not_or] at h3
    apply h2
    rw [← hT.mem_member, ← hT.mem_member]
    exact ⟨fun h => absurd h h3.1, fun h => absurd h h3.2⟩
  have h1 := ((nodup_crossing hB hT he).1.subperm hsub).length_le
  have h2 : ∀ v : Fin G.n, (T.member.getD v []).length ≤ 2 ^ kappaExp A.h := fun v => by
    have h3 : (v : ℕ) < T.member.length := by rw [hT.member_length]; exact v.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, ← kappa_eq]
    exact (hT.member _ (List.getElem_mem h3)).2.1
  rw [List.length_append] at h1
  have h3 := h2 (G.graph.src e')
  have h4 := h2 (G.graph.tgt e')
  rw [pow_succ]
  omega

/-- The names of the rows. -/
def rowEquiv (hB : Bounds A) (j : ℕ) (p : List ℤ) (T : TestOutput) :
    Fin (testInput A (edgeList A j p)).G.m ≃ Fin (calcOf A j p T).rows.length :=
  finCongr ((m_testInput hB j p).trans length_rows.symm)

variable (hc : ∀ e < 2 * A.k, expOf A (costOf A j p e) ≤ 20 * A.h)

include hB hc hT in
theorem testMatrix_eq_M (e : Fin (testInput A (edgeList A j p)).G.m) (i : Fin T.tests.length) :
    testMatrix (testInput A (edgeList A j p)).G.graph (testInput A (edgeList A j p)).scale
      (T.test _) e i = (calcOf A j p T).M (rowEquiv hB j p T e) i :=
  (testMatrix_eq hB hT hc e i).trans (M_calcOf hB hT (rowEquiv hB j p T e) i).symm

theorem ε_calcOf : (calcOf A j p T).ε = calcError A.h := by
  change ((2 : ℝ) ^ (28 + bigQExp A.h))⁻¹ = _
  rw [calcError, bigQ_eq, pow_add, mul_inv]
  push_cast
  rfl

theorem L_calcOf : (calcOf A j p T).L = 2 * kappa A.h := by
  change 1 * 2 ^ (kappaExp A.h + 1) = _
  rw [kappa_eq, pow_succ]
  ring

theorem bigQExp_le {h : ℕ} (hh : 128 ≤ h) : bigQExp h ≤ 5 * h := by
  have := (kappaExp_le hh).1
  rw [bigQExp]
  omega

include hB hT in
theorem length_tests_lt : T.tests.length < 4 * A.k := by
  have h1 := hT.length_lt
  have h2 := hB.n_lt
  change _ < 2 * (A.n + 1 + A.k) at h1
  omega

include hB hc hT in
/-- The sum of the magnitudes of a column is at most `2^-16`. -/
theorem col_sum_calcOf (i : Fin T.tests.length) :
    ∑ e, |(calcOf A j p T).M e i| ≤ (2 ^ 16)⁻¹ := by
  rw [← Equiv.sum_comp (rowEquiv hB j p T)]
  have h1 := fun e => testMatrix_eq_M hB hT hc e i
  simp only [← h1]
  have ha : ∀ e, 0 < (testInput A (edgeList A j p)).scale e := fun e => zpow_pos (by norm_num) _
  refine sum_abs_testMatrix_le ha _ i ?_
  rw [sum_boundary_eq hB hT hc i]
  have : 0 < scaleSum A j p T i := scaleSum_pos hB hT i
  positivity

include hB hc hT in
/-- The hypotheses of Lemma 5.6 hold, with `256 h` in place of `h`. -/
theorem isValid_calcOf (hj : j ≤ 18 * A.h) (hp : A.IsPrices p) :
    (calcOf A j p T).IsValid EdgeRuleGood (fun h => 256 * h) := by
  have h0 := hB.h_ge
  have hk1 : 1 ≤ A.k := by have := hB.n_lt; omega
  have hN : 2 ^ A.h ≤ 2 ^ (256 * A.h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hκ := kappaExp_le h0
  have hQ := bigQExp_le h0
  have hrow : ∀ e < 2 * A.k, |costOf A j p e| ≤ 2 ^ (62 * A.h) := fun e he =>
    abs_costOf_le hB hj hp he
  constructor
  · change 128 ≤ 256 * A.h
    omega
  · change 1 ≤ A.k * 2 ^ 18 ∧ A.k * 2 ^ 18 ≤ 2 ^ (256 * A.h)
    have := hB.k_le
    omega
  · change 1 ≤ 1 * 2 ^ (kappaExp A.h + 1) ∧ 1 * 2 ^ (kappaExp A.h + 1) ≤ 2 ^ (256 * A.h)
    rw [one_mul]
    exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  · change 4 ≤ 28 + bigQExp A.h ∧ 28 + bigQExp A.h ≤ 4 * (256 * A.h)
    omega
  · rw [length_rows]
    change 2 * A.k ≤ A.k * 2 ^ 18
    omega
  · change T.tests.length ≤ 1 * 2 ^ (kappaExp A.h + 1) * (A.k * 2 ^ 18)
    have h1 := length_tests_lt hB hT
    have h2 : A.k * 2 ^ 18 ≤ 1 * 2 ^ (kappaExp A.h + 1) * (A.k * 2 ^ 18) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · refine ⟨rfl, fun row hr a ha => ?_, fun row hr => ?_, fun row hr => ?_, fun row hr a ha => ?_⟩ <;>
      obtain ⟨e, he, rfl⟩ := mem_rows hB hT hr
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact (nodup_crossing hB hT he).2 i hi
    · rw [List.map_map]
      have e1 : Prod.fst ∘ (fun i => (i, tailIn A T e i, entryExp A j p T e i)) = id := rfl
      rw [e1, List.map_id]
      exact (nodup_crossing hB hT he).1
    · rw [List.length_map]
      exact (length_crossing_le hB hT he).trans (Nat.one_mul _).ge
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      change expOf A (costOf A j p e) + 16 + scaleExp A j p T i - 20 * A.h ≤ 64 * (256 * A.h)
      have h1 := hc e he
      have h2 := scaleExp_le (j := j) (p := p) (T := T) hB i
      omega
  · exact col_sum_calcOf hB hT hc
  · simp [calcInput]
  · intro a ha
    simp only [calcInput, List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [getD_scatter_flow hB hT hi, abs_mul, abs_of_nonneg (a := (2 : ℤ) ^ _) (by positivity)]
    calc _ ≤ (2 : ℤ) ^ (64 * A.h) * 2 ^ (2046 * A.h) :=
          mul_le_mul (abs_flowSum_le hB hj hp i) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
            (by positivity) (by positivity)
      _ = 2 ^ (64 * A.h + 2046 * A.h) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (64 * (256 * A.h)) := pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [length_rows]
    simp [calcInput, edgeList]
  · intro a ha
    simp only [calcInput, edgeList, List.map_map, List.mem_map, List.mem_range] at ha
    obtain ⟨e, he, rfl⟩ := ha
    exact ⟨rfl, h0, hrow e he⟩
  · exact le_rfl

/-- The row rules: the edge rules for the stored scaled reduced costs. -/
noncomputable def rowRules (A : StoredInstance) (j : ℕ) (p : List ℤ) (e : ℕ) (z : ℝ) : ℝ × ℝ :=
  ((edgeRule (bigQ A.h) (costOf A j p e / 2 ^ (22 * A.h)) z).u,
    (edgeRule (bigQ A.h) (costOf A j p e / 2 ^ (22 * A.h)) z).w)

/-- The vector `r`. -/
noncomputable def missing (A : StoredInstance) (j : ℕ) (p : List ℤ) (T : TestOutput) (i : ℕ) : ℝ :=
  (flowSum A j p T i : ℝ) / 2 ^ (22 * A.h) / (2 ^ (16 + scaleExp A j p T i) / 2 ^ (20 * A.h))

include hB hT in
/-- The stored data describe the edge rules and the vector `r`. The numbers of `r` are exact. -/
theorem describes_calcOf (hj : j ≤ 18 * A.h) (hp : A.IsPrices p) {approx : ℕ × ℕ × ℤ × ℤ → ℤ}
    (happrox : ∀ h s, EdgeRuleGood (256 * h) h s → ∀ ζ : ℤ, |ζ| ≤ 2 ^ (1400 * (256 * h)) →
      |(approx (256 * h, h, s, ζ) : ℝ) / 2 ^ (8 * (256 * h)) -
        (edgeRule (bigQ h) (s / 2 ^ (22 * h)) (ζ / 2 ^ (1100 * (256 * h)))).u| ≤
        calcError h / (1024 * √(2 * kappa h : ℕ))) :
    (calcOf A j p T).Describes approx (fun e => rowRules A j p e) fun i => missing A j p T i := by
  have h0 := hB.h_ge
  refine ⟨fun e => (lemma_5_10 (by omega) _).2, fun e a ha ζ hζ => ?_, fun i => ?_⟩
  · have he : (e : ℕ) < 2 * A.k := length_rows (A := A) (j := j) (p := p) (T := T) ▸ e.2
    have ha' : a = costOf A j p e := by
      simp only [calcInput, edgeList, List.map_map, List.getElem?_map, List.getElem?_range he,
        Option.map_some, Option.some.injEq] at ha
      exact ha.symm
    subst ha'
    rw [ε_calcOf, L_calcOf]
    exact happrox A.h _ ⟨rfl, h0, abs_costOf_le hB hj hp he⟩ ζ hζ
  · have h1 : dyadic (8 * (calcOf A j p T).h) (calcOf A j p T).r i = missing A j p T i := by
      have h2 : (calcOf A j p T).r.getD i 0 =
          flowSum A j p T i * 2 ^ (2046 * A.h - (16 + scaleExp A j p T i)) := by
        change ((List.range _).map _).getD (i : ℕ) 0 = _
        have hi : (i : ℕ) < T.tests.length := i.2
        rw [getD_map_range _ hi, getD_scatter_flow hB hT hi, getD_scaleExps hB hT hi]
      rw [dyadic, h2, missing]
      change _ / (2 : ℝ) ^ (8 * (256 * A.h)) = _
      have h3 := scaleExp_le (j := j) (p := p) (T := T) hB i
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show 16 + scaleExp A j p T i ≤ 2046 * A.h by omega)
      have h4 : 8 * (256 * A.h) + 20 * A.h = 22 * A.h + (16 + scaleExp A j p T i) + c := by omega
      have h5 : (2 : ℝ) ^ (8 * (256 * A.h)) * 2 ^ (20 * A.h) =
          2 ^ (22 * A.h) * 2 ^ (16 + scaleExp A j p T i) * 2 ^ c := by
        rw [← pow_add, h4, pow_add, pow_add]
      rw [hc, Nat.add_sub_cancel_left]
      push_cast
      field_simp
      linear_combination (-(flowSum A j p T i : ℝ)) * h5
    rw [h1, sub_self, abs_zero, ε_calcOf, calcError]
    positivity

end Calc

end MinCostFlowRandomizedNearLinear.Lemma4_13
