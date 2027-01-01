module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Names

/-!
# Lemma 4.13: the numbers of the tests

The stored signs, the scales `V_j`, the entries of the test matrix, and the sums over the edges that cross a
test. Everything here is about the stored graph.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

open Matrix

/-! ## Loops and sums over lists -/

theorem foldl_or {Y : Type*} (q : Y → Bool) (l : List Y) (s : Bool) :
    l.foldl (fun s y => if s then true else q y) s = (s || l.any q) := by
  induction l generalizing s with
  | nil => simp
  | cons y l ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    cases s <;> simp

theorem memList_eq (i : ℕ) (l : List ℕ) : memList i l = decide (i ∈ l) := by
  rw [memList, foldl_or]
  simp [List.any_eq]

theorem failed_eq_false {A : StoredInstance} {j : ℕ} {p : List ℤ} :
    failed A (edgeList A j p) = false ↔ ∀ e < 2 * A.k, expOf A (costOf A j p e) ≤ 20 * A.h := by
  rw [failed, foldl_or]
  simp only [edgeList, edgeData, Bool.false_or, List.any_map, List.any_eq_false, List.mem_range,
    Function.comp_apply]
  exact ⟨fun h e he => not_lt.1 fun h' => h e he (decide_eq_true h'),
    fun h e he h' => absurd (of_decide_eq_true h') (not_lt.2 (h e he))⟩

theorem sum_filter_flatten {N : ℕ} (f : ℕ → List (ℕ × ℤ)) (i : ℕ) :
    ((((List.range N).map f).flatten.filter fun a => a.1 = i).map Prod.snd).sum =
      ∑ e ∈ Finset.range N, (((f e).filter fun a => a.1 = i).map Prod.snd).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.filter_append, List.map_append,
      List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_filter_map {M : Type*} [AddCommMonoid M] {Y : Type*} (key : Y → ℕ) (v : Y → M) {c : List ℕ}
    (hc : c.Nodup) (g : ℕ → Y) (hg : ∀ i, key (g i) = i) (i : ℕ) :
    (((c.map g).filter fun a => key a = i).map v).sum = if i ∈ c then v (g i) else 0 := by
  induction c with
  | nil => simp
  | cons a c ih =>
    have h1 := ih hc.of_cons
    have h2 : a ∉ c := (List.nodup_cons.1 hc).1
    rw [List.map_cons, List.filter_cons, hg]
    by_cases h : a = i
    · subst h
      rw [ite_eq_left (by simp), List.map_cons, List.sum_cons, h1]
      simp [h2]
    · rw [ite_eq_right (by simpa using h), h1]
      simp [Ne.symm h]

theorem natAbs_sum_le {N : ℕ} (f : ℕ → ℤ) {B : ℕ} (h : ∀ e < N, |f e| ≤ B) :
    |∑ e ∈ Finset.range N, f e| ≤ N * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (B : ℤ) fun e he => h e (Finset.mem_range.1 he)).trans ?_
  simp

section Tests

variable {A : StoredInstance} {j : ℕ} {p : List ℤ} {T : TestOutput}

/-- Whether the tail of the edge `e` lies in the test `i`. -/
def tailIn (A : StoredInstance) (T : TestOutput) (e i : ℕ) : Bool :=
  memList i (T.member.getD (srcOf A e) [])

theorem getD_signRows {e : ℕ} (he : e < 2 * A.k) :
    (signRows A (edgeList A j p) T).getD e [] =
      (T.crossing.getD e []).map fun i => (i, tailIn A T e i) := by
  rw [signRows, getD_map_range _ he, signRow, getD_edgeList he]
  rfl

/-- The sum of `a(∂S_i)` in multiples of `N^-20`. -/
def scaleSum (A : StoredInstance) (j : ℕ) (p : List ℤ) (T : TestOutput) (i : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (2 * A.k), if i ∈ T.crossing.getD e [] then
    2 ^ (20 * A.h - expOf A (costOf A j p e)) else 0

/-- The sum of `± (γ y⁰ - X)` over the edges that cross the test. -/
def flowSum (A : StoredInstance) (j : ℕ) (p : List ℤ) (T : TestOutput) (i : ℕ) : ℤ :=
  ∑ e ∈ Finset.range (2 * A.k), if i ∈ T.crossing.getD e [] then
    (if tailIn A T e i then -flowOf A j (costOf A j p e) e else flowOf A j (costOf A j p e) e) else 0

variable (hB : Bounds A) (hT : T.IsTestList (testInput A (edgeList A j p)))

include hB hT in
theorem nodup_crossing {e : ℕ} (he : e < 2 * A.k) : (T.crossing.getD e []).Nodup ∧
    ∀ i ∈ T.crossing.getD e [], i < T.tests.length := by
  have h1 : e < T.crossing.length := by rw [hT.crossing_length, m_testInput hB]; exact he
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  exact hT.crossing_nodup _ (List.getElem_mem h1)

include hB hT in
theorem getD_scatter_scale {i : ℕ} (hi : i < T.tests.length) :
    (scatter T.tests.length (scalePairs A (edgeList A j p)
      (signRows A (edgeList A j p) T))).getD i 0 = scaleSum A j p T i := by
  rw [scatter, getD_map_range _ hi, scalePairs, sum_filter_flatten, scaleSum]
  push_cast
  refine Finset.sum_congr rfl fun e he => ?_
  have he := Finset.mem_range.1 he
  rw [getD_signRows he, List.map_map, getD_edgeList he]
  refine (sum_filter_map Prod.fst Prod.snd (nodup_crossing hB hT he).1 _ (fun _ => rfl) i).trans ?_
  simp [edgeData]

include hB hT in
theorem getD_scatter_flow {i : ℕ} (hi : i < T.tests.length) :
    (scatter T.tests.length (flowPairs A (edgeList A j p)
      (signRows A (edgeList A j p) T))).getD i 0 = flowSum A j p T i := by
  rw [scatter, getD_map_range _ hi, flowPairs, sum_filter_flatten, flowSum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he := Finset.mem_range.1 he
  rw [getD_signRows he, List.map_map, getD_edgeList he]
  exact sum_filter_map Prod.fst Prod.snd (nodup_crossing hB hT he).1 _ (fun _ => rfl) i

/-- The number `b_i` with `V_i = 2^(16 + b_i) N^-20`. -/
def scaleExp (A : StoredInstance) (j : ℕ) (p : List ℤ) (T : TestOutput) (i : ℕ) : ℕ :=
  Nat.size (scaleSum A j p T i - 1)

include hB hT in
theorem getD_scaleExps {i : ℕ} (hi : i < T.tests.length) :
    (scaleExps A (edgeList A j p) (signRows A (edgeList A j p) T) T.tests.length).getD i 0 =
      scaleExp A j p T i := by
  have h1 : i < (scatter T.tests.length (scalePairs A (edgeList A j p)
      (signRows A (edgeList A j p) T))).length := by rwa [length_scatter]
  have h2 := getD_scatter_scale hB hT hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at h2
  rw [scaleExps, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1]
  simp only [Option.map_some, Option.getD_some, h2, Int.natAbs_natCast, scaleExp]

/-- The edge number `e` in the stored graph. -/
def edgeFin (hB : Bounds A) (j : ℕ) (p : List ℤ) {e : ℕ} (he : e < 2 * A.k) :
    Fin (testInput A (edgeList A j p)).G.m := ⟨e, by rw [m_testInput hB]; exact he⟩

theorem tailIn_iff (e : Fin (testInput A (edgeList A j p)).G.m) (i : Fin T.tests.length)
    (hB : Bounds A) (hT : T.IsTestList (testInput A (edgeList A j p))) :
    tailIn A T e i = true ↔ (testInput A (edgeList A j p)).G.graph.src e ∈ T.test _ i := by
  rw [← hT.mem_member, (ends_testInput hB e).1, tailIn, memList_eq, decide_eq_true_iff]

include hB hT in
/-- The entry of the transposed incidence matrix at an edge and a test. -/
theorem ind_sub_ind (e : Fin (testInput A (edgeList A j p)).G.m) (i : Fin T.tests.length) :
    ind (T.test _ i) ((testInput A (edgeList A j p)).G.graph.tgt e) -
      ind (T.test _ i) ((testInput A (edgeList A j p)).G.graph.src e) =
      if (i : ℕ) ∈ T.crossing.getD e [] then (if tailIn A T e i then -1 else 1) else 0 := by
  have h1 := hT.mem_crossing e i
  have h2 := tailIn_iff e i hB hT
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  simp only [h1, h2, ind]
  by_cases g1 : (testInput A (edgeList A j p)).G.graph.src e ∈ T.test _ i <;>
    by_cases g2 : (testInput A (edgeList A j p)).G.graph.tgt e ∈ T.test _ i <;> simp [g1, g2]

variable (hc : ∀ e < 2 * A.k, expOf A (costOf A j p e) ≤ 20 * A.h)

include hB hc hT in
/-- `a(∂S_i)`. -/
theorem sum_boundary_eq (i : Fin T.tests.length) :
    ∑ e ∈ boundary (testInput A (edgeList A j p)).G.graph (T.test _ i),
      (testInput A (edgeList A j p)).scale e = (scaleSum A j p T i : ℝ) / 2 ^ (20 * A.h) := by
  have h1 : ∑ e ∈ boundary (testInput A (edgeList A j p)).G.graph (T.test _ i),
      (testInput A (edgeList A j p)).scale e = ∑ e : Fin (testInput A (edgeList A j p)).G.m,
        (fun e : ℕ => if (i : ℕ) ∈ T.crossing.getD e [] then
          ((2 : ℝ) ^ expOf A (costOf A j p e))⁻¹ else 0) e := by
    rw [boundary, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := hT.mem_crossing e i
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at this
    simp only [this, scale_testInput hB]
  rw [h1, Fin.sum_univ_eq_sum_range (fun e : ℕ => if (i : ℕ) ∈ T.crossing.getD e [] then
    ((2 : ℝ) ^ expOf A (costOf A j p e))⁻¹ else 0), m_testInput hB, scaleSum, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun e he => ?_
  have h2 := hc e (Finset.mem_range.1 he)
  split
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h2
    rw [hc, Nat.add_sub_cancel_left, pow_add]
    push_cast
    field_simp
  · simp

include hB hT in
theorem scaleSum_pos (i : Fin T.tests.length) : 1 ≤ scaleSum A j p T i := by
  obtain ⟨e, he⟩ := hT.isTest i
  have h1 := (hT.mem_crossing e i).2 he
  have h2 : (e : ℕ) < 2 * A.k := (m_testInput hB j p) ▸ e.2
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h2))
  rw [ite_eq_left h1]
  exact Nat.one_le_two_pow

theorem le_scaleSum {i e : ℕ} (he : e < 2 * A.k) (h : i ∈ T.crossing.getD e []) :
    2 ^ (20 * A.h - expOf A (costOf A j p e)) ≤ scaleSum A j p T i := by
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 he))
  rw [ite_eq_left h]

theorem scaleSum_le (i : ℕ) : scaleSum A j p T i ≤ 2 * A.k * 2 ^ (20 * A.h) := by
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ (20 * A.h)) fun e _ => ?_).trans (by simp)
  split
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact Nat.zero_le _

include hB in
/-- `b_i ≤ 21 h - 125`, since `V_i ≤ 2^18 k ≤ N`. -/
theorem scaleExp_le (i : ℕ) : scaleExp A j p T i ≤ 21 * A.h - 125 := by
  have h0 := hB.h_ge
  have h1 := scaleSum_le (A := A) (j := j) (p := p) (T := T) i
  have h2 : 2 * A.k * 2 ^ (20 * A.h) * 2 ^ 125 ≤ 2 ^ (21 * A.h) := by
    calc 2 * A.k * 2 ^ (20 * A.h) * 2 ^ 125 = 2 ^ 126 * A.k * 2 ^ (20 * A.h) := by ring
      _ ≤ 2 ^ A.h * 2 ^ (20 * A.h) := Nat.mul_le_mul_right _ hB.k_le
      _ = _ := by rw [← pow_add]; congr 1; ring
  have h3 : 2 ^ (21 * A.h) = 2 ^ (21 * A.h - 125) * 2 ^ 125 := by
    rw [← pow_add]
    congr 1
    omega
  rw [h3] at h2
  have h4 := Nat.le_of_mul_le_mul_right h2 (by positivity)
  have h5 : 0 < 2 ^ (21 * A.h - 125) := by positivity
  rw [scaleExp, Nat.size_le]
  omega

theorem le_scaleExp {i e : ℕ} (he : e < 2 * A.k) (h : i ∈ T.crossing.getD e []) :
    20 * A.h - expOf A (costOf A j p e) ≤ scaleExp A j p T i := by
  have h1 := (le_scaleSum (j := j) (p := p) he h).trans (le_two_pow_size _)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1

include hB hc hT in
/-- `V_i = 2^(16 + b_i) N^-20`. -/
theorem testScale_eq (i : Fin T.tests.length) :
    testScale (testInput A (edgeList A j p)).G.graph (testInput A (edgeList A j p)).scale
      (T.test _ i) = 2 ^ (16 + scaleExp A j p T i) / 2 ^ (20 * A.h) := by
  rw [testScale, sum_boundary_eq hB hT hc, up_div (scaleSum_pos hB hT i), pow_add, scaleExp]
  ring

/-- The exponent of an entry of the test matrix. -/
def entryExp (A : StoredInstance) (j : ℕ) (p : List ℤ) (T : TestOutput) (e i : ℕ) : ℕ :=
  expOf A (costOf A j p e) + 16 + scaleExp A j p T i - 20 * A.h

include hB hc hT in
/-- The entries of the test matrix. -/
theorem testMatrix_eq (e : Fin (testInput A (edgeList A j p)).G.m) (i : Fin T.tests.length) :
    testMatrix (testInput A (edgeList A j p)).G.graph (testInput A (edgeList A j p)).scale
      (T.test _) e i = if (i : ℕ) ∈ T.crossing.getD e [] then
        SparseRows.value (i, tailIn A T e i, entryExp A j p T e i) else 0 := by
  have he : (e : ℕ) < 2 * A.k := (m_testInput hB j p) ▸ e.2
  rw [testMatrix_apply, ind_sub_ind hB hT, testScale_eq hB hT hc, scale_testInput hB]
  split
  · rename_i h
    have h1 := le_scaleExp (j := j) (p := p) he h
    have h2 := hc e he
    have h3 : (2 : ℝ) ^ entryExp A j p T e i * 2 ^ (20 * A.h) =
        2 ^ expOf A (costOf A j p e) * 2 ^ (16 + scaleExp A j p T i) := by
      rw [← pow_add, ← pow_add, entryExp]
      congr 1
      omega
    have h4 : ((2 : ℝ) ^ expOf A (costOf A j p e))⁻¹ / (2 ^ (16 + scaleExp A j p T i) /
        2 ^ (20 * A.h)) = 1 / 2 ^ entryExp A j p T e i := by
      field_simp
      linear_combination h3
    rw [mul_div_right_comm, h4, SparseRows.value]
    split <;> ring
  · simp

theorem abs_flowSum_le (hB : Bounds A) (hj : j ≤ 18 * A.h) (hp : A.IsPrices p) (i : ℕ) :
    |flowSum A j p T i| ≤ 2 ^ (64 * A.h) := by
  have h1 : |flowSum A j p T i| ≤ (2 * A.k : ℕ) * ((2 ^ (63 * A.h) : ℕ) : ℤ) := by
    refine natAbs_sum_le _ fun e he => ?_
    have h2 := abs_flowOf_le hB hj (abs_costOf_le hB hj hp he) he
    push_cast
    split
    · split
      · rwa [abs_neg]
      · exact h2
    · simp
  refine h1.trans ?_
  have h3 : 2 * A.k ≤ 2 ^ A.h := by have := hB.k_le; omega
  calc ((2 * A.k : ℕ) : ℤ) * ((2 ^ (63 * A.h) : ℕ) : ℤ) ≤ ((2 ^ A.h : ℕ) : ℤ) * ((2 ^ (63 * A.h) : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by positivity)
    _ = 2 ^ (64 * A.h) := by push_cast; rw [← pow_add]; congr 1; ring

end Tests

end MinCostFlowRandomizedNearLinear.Lemma4_13
