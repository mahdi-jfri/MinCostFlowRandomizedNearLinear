module

public import Mathlib.Data.List.GetD
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Held
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Calc

/-!
# Lemma 4.13: the data that the steps of Algorithm 3 share

The bounds on the stored numbers, and the bounds on the numbers of passes of the loops. These are the
facts of the paragraphs "Precision" and "Time" in the proof of Lemma 4.13.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

variable {Γ X Y : Type*} {G : Layout Γ} {D : Γ → Prop} {h t : Γ → ℕ} {A : Γ → StoredInstance}

/-! ## Small numbers -/

theorem two_pow_add_le (K K' m : ℕ) : 2 ^ (K * (m + 1)) + 2 ^ (K' * (m + 1)) ≤
    2 ^ ((K + K' + 1) * (m + 1)) := by
  have h1 : 2 ^ (K * (m + 1)) ≤ 2 ^ ((K + K') * (m + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have h2 : 2 ^ (K' * (m + 1)) ≤ 2 ^ ((K + K') * (m + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  calc _ ≤ 2 ^ ((K + K') * (m + 1) + 1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_mul (K + K') 1]; omega)

theorem small_add {a b : Γ → ℕ} {K K' : ℕ} (sa : Small D h K a) (sb : Small D h K' b) :
    Small D h (K + K' + 1) fun x => a x + b x := fun x hx =>
  (Nat.add_le_add (sa x hx) (sb x hx)).trans (two_pow_add_le _ _ _)

theorem small_sub {a : Γ → ℕ} {K : ℕ} (sa : Small D h K a) (b : Γ → ℕ) :
    Small D h K fun x => a x - b x := fun x hx => (Nat.sub_le _ _).trans (sa x hx)

theorem small_shl {a b : Γ → ℕ} {K K' : ℕ} (sa : Small D h K a) (sb : ∀ x, D x → b x ≤ K' * (h x + 1)) :
    Small D h (K + K') fun x => a x * 2 ^ b x := fun x hx => by
  rw [Nat.add_mul, pow_add]
  exact Nat.mul_le_mul (sa x hx) (Nat.pow_le_pow_right (by norm_num) (sb x hx))

theorem intSmall_sub {a b : Γ → ℤ} {K K' : ℕ} (sa : IntSmall D h K a) (sb : IntSmall D h K' b) :
    IntSmall D h (K + K' + 1) fun x => a x - b x := fun x hx =>
  (abs_sub _ _).trans ((add_le_add (sa x hx) (sb x hx)).trans
    (by exact_mod_cast two_pow_add_le K K' (h x)))

theorem intSmall_shl {a : Γ → ℤ} {b : Γ → ℕ} {K K' : ℕ} (sa : IntSmall D h K a)
    (sb : ∀ x, D x → b x ≤ K' * (h x + 1)) :
    IntSmall D h (K + K') fun x => a x * 2 ^ b x := fun x hx => by
  rw [Nat.add_mul, pow_add, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ b x)]
  exact mul_le_mul (sa x hx) (pow_le_pow_right₀ (by norm_num) (sb x hx)) (by positivity)
    (by positivity)

/-- A constant multiple of a number that is `O(h)`. -/
theorem mulNum (c : ℕ) {a : Γ → ℕ} (ha : Computes G .nat a D h t) (K : ℕ)
    (sa : ∀ x, D x → a x ≤ K * (h x + 1)) : Computes G .nat (fun x => c * a x) D h t := by
  induction c with
  | zero => exact congr (num 0) fun _ _ => Nat.zero_mul _
  | succ c ih =>
    exact congr (add ih ha (small_of_le (c * K) fun x hx => by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (sa x hx)) (small_of_le K sa))
      fun _ _ => Nat.succ_mul _ _

/-- The bit `false`. -/
theorem zero_bit : Computes G .bool (fun _ => false) D h t :=
  (Computes.const (B := .bool) false (fun _ => 0) (fun _ => rfl) D h).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

/-! ## The stored data -/

/-- How the data of an arc are stored. -/
abbrev arcLayout : Layout (ℕ × ℕ × ℕ × ℤ) := Layout.nat.prod (Layout.nat.prod (Layout.nat.prod .int))

/-- How the data of an edge are stored. -/
abbrev edgeLayout : Layout EdgeData :=
  Layout.nat.prod (Layout.nat.prod (Layout.int.prod (Layout.int.prod .nat)))

/-- How the signed tests of the edges are stored. -/
abbrev signLayout : Layout (List (List (ℕ × Bool))) := (Layout.nat.prod .bool).list.list

theorem held_tuple (hA : Held G StoredInstance.layout A) : Held G (Layout.nat.prod (Layout.nat.prod
    (arcLayout.list.prod Layout.int.list))) fun x => ((A x).n, (A x).h, (A x).arcs, (A x).inflow) :=
  hA

theorem held_n (hA : Held G StoredInstance.layout A) : Held G .nat fun x => (A x).n :=
  (held_tuple hA).fst

theorem held_h (hA : Held G StoredInstance.layout A) : Held G .nat fun x => (A x).h :=
  (held_tuple hA).snd.fst

theorem held_arcs (hA : Held G StoredInstance.layout A) : Held G arcLayout.list fun x => (A x).arcs :=
  (held_tuple hA).snd.snd.fst

section Output

variable {T : Γ → TestOutput}

theorem held_output (hT : Held G TestOutput.layout T) : Held G (Layout.nat.list.list.prod
    (Layout.nat.list.list.prod Layout.nat.list.list))
    fun x => ((T x).tests, (T x).member, (T x).crossing) := hT

theorem held_tests (hT : Held G TestOutput.layout T) : Held G Layout.nat.list.list fun x => (T x).tests :=
  (held_output hT).fst

theorem held_member (hT : Held G TestOutput.layout T) :
    Held G Layout.nat.list.list fun x => (T x).member := (held_output hT).snd.fst

theorem held_crossing (hT : Held G TestOutput.layout T) :
    Held G Layout.nat.list.list fun x => (T x).crossing := (held_output hT).snd.snd

end Output

/-! ## What the data satisfy -/

/-- What the input of Algorithm 3 satisfies. -/
structure Good (A : StoredInstance) (j : ℕ) (p : List ℤ) : Prop where
  bounds : Bounds A
  j_le : j ≤ 18 * A.h
  prices : A.IsPrices p

/-- The data of an edge have `O(h)` bits. -/
structure EdgeGood (A : StoredInstance) (e : EdgeData) : Prop where
  src : e.1 < A.n + 1 + A.k
  tgt : e.2.1 < A.n + 1 + A.k
  cost : |e.2.2.1| ≤ 2 ^ (62 * A.h)
  flow : |e.2.2.2.1| ≤ 2 ^ (63 * A.h)
  exp : e.2.2.2.2 ≤ 41 * A.h

/-- The list of the data of the edges. -/
structure EdgesGood (A : StoredInstance) (E : List EdgeData) : Prop where
  length_eq : E.length = 2 * A.k
  mem : ∀ e ∈ E, EdgeGood A e
  getD : ∀ e < 2 * A.k, EdgeGood A (E.getD e (0, 0, 0, 0, 0))

theorem edgesGood {A : StoredInstance} {j : ℕ} {p : List ℤ} (hG : Good A j p) :
    EdgesGood A (edgeList A j p) := by
  have h1 : ∀ e < 2 * A.k, EdgeGood A (edgeData A j p e) := fun e he =>
    have h1 := abs_costOf_le hG.bounds hG.j_le hG.prices he
    ⟨(ends_lt hG.bounds he).1, (ends_lt hG.bounds he).2, h1, abs_flowOf_le hG.bounds hG.j_le h1 he,
      expOf_le hG.bounds h1⟩
  refine ⟨by simp [edgeList], fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact h1 i (List.mem_range.1 hi)
  · rw [getD_edgeList he]
    exact h1 e he

/-- The bounds on the output of Lemma 5.3. -/
structure TestsGood (A : StoredInstance) (T : TestOutput) : Prop where
  member_length : T.member.length = A.n + 1 + A.k
  crossing_length : T.crossing.length = 2 * A.k
  tests_le : T.tests.length ≤ 4 * A.k
  member : ∀ v, (T.member.getD v []).length ≤ 512 * A.h ∧ ∀ i ∈ T.member.getD v [], i < T.tests.length
  crossing : ∀ e < 2 * A.k, (T.crossing.getD e []).length ≤ 1024 * A.h ∧
    ∀ i ∈ T.crossing.getD e [], i < T.tests.length

theorem testsGood {A : StoredInstance} {j : ℕ} {p : List ℤ} {T : TestOutput} (hG : Good A j p)
    (hT : T.IsTestList (testInput A (edgeList A j p))) : TestsGood A T := by
  have h1 := kappa_lt (h := A.h) (by have := hG.bounds.h_ge; omega)
  refine ⟨hT.member_length, hT.crossing_length.trans (m_testInput hG.bounds j p),
    (length_tests_lt hG.bounds hT).le, fun v => ?_, fun e he => ⟨?_, (nodup_crossing hG.bounds hT he).2⟩⟩
  · by_cases hv : v < T.member.length
    · have h2 := hT.member (T.member.getD v []) (by
        rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem hv)
      refine ⟨h2.2.1.trans ?_, h2.2.2⟩
      change kappa A.h ≤ _
      rw [kappa_eq]
      exact h1.le
    · rw [List.getD_eq_default _ _ (not_lt.1 hv)]
      simp
  · refine (length_crossing_le hG.bounds hT he).trans ?_
    rw [pow_succ]
    omega

/-- The signed tests that the edges cross. There are `m` tests. -/
structure RowsGood (A : StoredInstance) (R : List (List (ℕ × Bool))) (m : ℕ) : Prop where
  length_eq : R.length = 2 * A.k
  m_le : m ≤ 4 * A.k
  row : ∀ e < 2 * A.k, (R.getD e []).length ≤ 1024 * A.h ∧ ∀ a ∈ R.getD e [], a.1 < m

theorem rowsGood {A : StoredInstance} {j : ℕ} {p : List ℤ} {T : TestOutput} (hG : Good A j p)
    (hT : T.IsTestList (testInput A (edgeList A j p))) :
    RowsGood A (signRows A (edgeList A j p) T) T.tests.length := by
  refine ⟨by simp [signRows], (length_tests_lt hG.bounds hT).le, fun e he => ?_⟩
  rw [getD_signRows he]
  constructor
  · rw [List.length_map]
    refine (length_crossing_le hG.bounds hT he).trans ?_
    have := kappa_lt (h := A.h) (by have := hG.bounds.h_ge; omega)
    rw [pow_succ]
    omega
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact (nodup_crossing hG.bounds hT he).2 i hi

/-- The numbers `b_j` of the scales. -/
structure ScalesGood (A : StoredInstance) (b : List ℕ) (m : ℕ) : Prop where
  length_eq : b.length = m
  getD : ∀ i < m, b.getD i 0 ≤ 21 * A.h

theorem scalesGood {A : StoredInstance} {j : ℕ} {p : List ℤ} {T : TestOutput} (hG : Good A j p)
    (hT : T.IsTestList (testInput A (edgeList A j p))) :
    ScalesGood A (scaleExps A (edgeList A j p) (signRows A (edgeList A j p) T) T.tests.length)
      T.tests.length := by
  refine ⟨by simp [scaleExps, length_scatter], fun i hi => ?_⟩
  rw [getD_scaleExps hG.bounds hT hi]
  exact (scaleExp_le hG.bounds i).trans (Nat.sub_le _ _)

/-! ## The number of passes -/

/-- The bound `k h^9` on the time. -/
def budget (A : StoredInstance) : ℕ := A.k * A.h ^ 9

/-- A loop over `O(k)` things with `O(h^a)` operations for each. -/
theorem loop_le {A : StoredInstance} (hB : Bounds A) {N c a : ℕ} (hN : N ≤ c * A.k) (ha : a ≤ 9) :
    N * (A.h ^ a + 1) ≤ 2 * c * (budget A + 1) := by
  have h0 := hB.h_ge
  have h1 : A.h ^ a + 1 ≤ 2 * A.h ^ 9 := by
    have h2 : A.h ^ a ≤ A.h ^ 9 := Nat.pow_le_pow_right (by omega) ha
    have h3 : 1 ≤ A.h ^ 9 := Nat.one_le_pow _ _ (by omega)
    omega
  calc N * (A.h ^ a + 1) ≤ c * A.k * (2 * A.h ^ 9) := Nat.mul_le_mul hN h1
    _ = 2 * c * budget A := by rw [budget]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A loop with `O(h)` operations in each pass. -/
theorem loop_h_le {A : StoredInstance} (hB : Bounds A) {N c : ℕ} (hN : N ≤ c * A.k) :
    N * (A.h + 1) ≤ 2 * c * (budget A + 1) := by
  have := loop_le hB (a := 1) hN (by norm_num)
  rwa [pow_one] at this

/-- `O(k)` operations. -/
theorem le_budget {A : StoredInstance} (hB : Bounds A) {N c : ℕ} (hN : N ≤ c * A.k) :
    N ≤ 2 * c * (budget A + 1) :=
  (Nat.le_mul_of_pos_right _ (by omega)).trans (loop_h_le hB hN)

theorem le_two_pow_h {A : StoredInstance} (hB : Bounds A) {N : ℕ} (hN : N ≤ 2 ^ 20 * A.k) :
    N ≤ 2 ^ (1 * A.h) := by
  have := hB.k_le
  rw [Nat.one_mul]
  omega

/-- A number that is `O(k)` is small. -/
theorem small_k {a : Γ → ℕ} (hB : ∀ x, D x → Bounds (A x)) (ha : ∀ x, D x → a x ≤ 2 ^ 20 * (A x).k) :
    Small D (fun x => (A x).h) 1 a := small 1 fun x hx => le_two_pow_h (hB x hx) (ha x hx)

theorem k_program (hA : Held G StoredInstance.layout A) :
    Computes G .nat (fun x => (A x).k) D h t := length (held_arcs hA).run

/-- The number of edges. -/
theorem twoK_program (hA : Held G StoredInstance.layout A) (hB : ∀ x, D x → Bounds (A x)) :
    Computes G .nat (fun x => 2 * (A x).k) D (fun x => (A x).h) t :=
  congr (add (k_program hA) (k_program hA) (small_k hB fun _ _ => by omega)
    (small_k hB fun _ _ => by omega)) fun _ _ => Nat.two_mul _

/-- The number of vertices. -/
theorem vertices_program (hA : Held G StoredInstance.layout A) (hB : ∀ x, D x → Bounds (A x)) :
    Computes G .nat (fun x => (A x).n + 1 + (A x).k) D (fun x => (A x).h) t :=
  add (add (held_n hA).run (num 1) (small_k hB fun x hx => by have := (hB x hx).n_lt; omega)
    (small_num 1)) (k_program hA) (small_k hB fun x hx => by have := (hB x hx).n_lt; omega)
    (small_k hB fun _ _ => by omega)

/-- The exponent of `κ`. -/
theorem kappaExp_program (hA : Held G StoredInstance.layout A) (K : ℕ)
    (ht : ∀ x, D x → (A x).h + 1 ≤ K * (t x + 1)) :
    Computes G .nat (fun x => kappaExp (A x).h) D (fun x => (A x).h) t :=
  size (sub (mulConst 256 (held_h hA).run) (num 1) (small_mulConst 256) (small_num 1))
    (small_sub (small_mulConst 256) _) K ht

theorem h_le_budget {A : StoredInstance} (hB : Bounds A) : A.h + 1 ≤ 2 * (budget A + 1) := by
  have h1 := loop_h_le hB (N := A.k) (c := 1) (by omega)
  have h2 : 1 ≤ A.k := by have := hB.n_lt; omega
  calc A.h + 1 ≤ A.k * (A.h + 1) := Nat.le_mul_of_pos_left _ h2
    _ ≤ _ := h1

end MinCostFlowRandomizedNearLinear.Lemma4_13
