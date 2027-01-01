module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Round

/-!
# The graph with the temporary arcs, and its adjacency lists
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

open Lemma4_15

variable {x : Inst} {h : ℕ}

/-- Split a conjunction. -/
scoped macro "conj" : tactic => `(tactic| repeat' refine And.intro ?_ ?_)

/-- The inflow at `v` from the first `k` arcs, plus the negative part of the net inflow, in units of
`2^-l`. -/
def inn (x : Inst) (v k : ℕ) : ℕ :=
  x.bn v * 2 ^ x.l + ∑ i ∈ Finset.range k, if x.hd i = v then x.f i else 0

/-- The outflow at `v` along the first `k` arcs, plus the positive part of the net inflow. -/
def outf (x : Inst) (v k : ℕ) : ℕ :=
  x.bp v * 2 ^ x.l + ∑ i ∈ Finset.range k, if x.tl i = v then x.f i else 0

theorem inn_succ (x : Inst) (v k : ℕ) :
    inn x v (k + 1) = inn x v k + if x.hd k = v then x.f k else 0 := by
  rw [inn, Finset.sum_range_succ, ← Nat.add_assoc, inn]

theorem outf_succ (x : Inst) (v k : ℕ) :
    outf x v (k + 1) = outf x v k + if x.tl k = v then x.f k else 0 := by
  rw [outf, Finset.sum_range_succ, ← Nat.add_assoc, outf]

theorem inn_mono (x : Inst) (v : ℕ) {k k' : ℕ} (hk : k ≤ k') : inn x v k ≤ inn x v k' :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hk)) _

theorem outf_mono (x : Inst) (v : ℕ) {k k' : ℕ} (hk : k ≤ k') : outf x v k ≤ outf x v k' :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hk)) _

/-- All numbers fit: the amounts have at most `B` bits, and words have `h` bits. -/
structure Good (x : Inst) (h B : ℕ) : Prop where
  fits : 8 * (x.m + x.n) + 8 ≤ 2 ^ h
  bits : B + 2 ≤ h
  l_le : x.l ≤ h
  tl_lt : ∀ i < x.m, x.tl i < x.n
  hd_lt : ∀ i < x.m, x.hd i < x.n
  inn_lt : ∀ v < x.n, inn x v x.m < 2 ^ B
  outf_lt : ∀ v < x.n, outf x v x.m < 2 ^ B
  f_lt : ∀ i < x.m, x.f i < 2 ^ B

/-- The state after the first `k` arcs and the temporary arcs of the first `j` vertices. -/
structure Pre (x : Inst) (k j : ℕ) (s₀ s : ST) : Prop where
  a1 : s.2 1 = s₀.2 1
  a2 : s.2 2 = s₀.2 2
  a3 : s.2 3 = s₀.2 3
  a5 : s.2 5 = s₀.2 5
  a6 : s.2 6 = s₀.2 6
  l0 : (s.2 0).length = 2 * (x.m + x.n)
  l4 : (s.2 4).length = x.m + x.n
  l7 : (s.2 7).length = x.n + 1
  l8 : (s.2 8).length = x.n + 1
  ends : ∀ i < k, (s.2 0).getD (i + i) 0 = x.tl i ∧ (s.2 0).getD (i + i + 1) 0 = x.hd i
  amt : ∀ i < k, (s.2 4).getD i 0 = x.f i
  a7 : ∀ v < x.n, (s.2 7).getD v 0 = inn x v k
  a8 : ∀ v < x.n, (s.2 8).getD v 0 = outf x v k
  temp : ∀ v < j, (s.2 4).getD (x.m + v) 0 =
      (inn x v x.m - outf x v x.m) + (outf x v x.m - inn x v x.m) ∧
    (outf x v x.m < inn x v x.m → (s.2 0).getD (x.m + v + (x.m + v)) 0 = v ∧
      (s.2 0).getD (x.m + v + (x.m + v) + 1) 0 = x.n) ∧
    (¬ outf x v x.m < inn x v x.m → (s.2 0).getD (x.m + v + (x.m + v)) 0 = x.n ∧
      (s.2 0).getD (x.m + v + (x.m + v) + 1) 0 = v)

theorem Pre.congr {k j : ℕ} {s₀ s s' : ST} (hP : Pre x k j s₀ s) (h' : s'.2 = s.2) :
    Pre x k j s₀ s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hP
  constructor <;> rwa [h']

theorem excess_ok {B : ℕ} (hG : Good x h B) {s : ST} (l0 : (s.2 0).length = 2 * (x.m + x.n))
    (l4 : (s.2 4).length = x.m + x.n) (l7 : (s.2 7).length = x.n + 1)
    (l8 : (s.2 8).length = x.n + 1) :
    Ok h x.env excessC s fun s' t => t = x.n + x.m + 2 ∧ Pre x x.m 0 s s' := by
  have hf := hG.fits
  have hl := hG.l_le
  have hB : 2 ^ B * 4 ≤ 2 ^ h := by
    have := Nat.pow_le_pow_right two_pos hG.bits
    rwa [pow_add] at this
  unfold excessC
  rw [ok_seq]
  refine ok_for x.n (fun k τ s' => s'.1 2 = k ∧ τ = k ∧ s'.2 0 = s.2 0 ∧ s'.2 1 = s.2 1 ∧
    s'.2 2 = s.2 2 ∧ s'.2 3 = s.2 3 ∧ s'.2 4 = s.2 4 ∧ s'.2 5 = s.2 5 ∧ s'.2 6 = s.2 6 ∧
    (s'.2 7).length = x.n + 1 ∧ (s'.2 8).length = x.n + 1 ∧
    ∀ v < k, (s'.2 7).getD v 0 = inn x v 0 ∧ (s'.2 8).getD v 0 = outf x v 0)
    (by omega) (fun k τ s' h1 => ⟨h1.1, nE_ok s'⟩) ?_ ?_ ?_
  · rintro k τ s' hk ⟨h1, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have g1 := (inn_mono x τ (Nat.zero_le x.m)).trans_lt (hG.inn_lt τ hk)
    have g2 := (outf_mono x τ (Nat.zero_le x.m)).trans_lt (hG.outf_lt τ hk)
    refine Ok.of (setArr (setArr s' 7 τ (inn x τ 0)) 8 τ (outf x τ 0)) (fun Q' hQ' => ?_)
      ⟨h1, setReg_self _ _ _, rfl, ?_⟩
    · simp only [setArr, inn, outf, Finset.range_zero, Finset.sum_empty, Nat.add_zero] at hQ' g1 g2
      exec [h1, h9, h10]
      simp only [Function.update_apply, Fin.isValue, Fin.reduceEq, ite_false] at hQ'
      exact ⟨⟨hk, by omega, hl⟩, by omega, ⟨hk, by omega, hl⟩, by omega, hQ'⟩
    · simp only [setReg, setArr]
      upd
      refine ⟨h2, h3, h4, h5, h6, h7, h8, by rw [List.length_set, h9], by rw [List.length_set, h10],
        fun v hv => ?_⟩
      rw [getD_set (by omega), getD_set (by omega)]
      by_cases hv' : v = τ
      · rw [ite_eq_left hv', ite_eq_left hv', hv']
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hv', ite_eq_right hv']
        exact h11 v (by omega)
  · exact ⟨setReg_self _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, l7, l8,
      fun v hv => absurd hv (Nat.not_lt_zero v)⟩
  rintro τ s₁ ⟨-, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ok_for x.m (fun k τ s' => s'.1 2 = k ∧ τ = k ∧ Pre x k 0 s s')
    (by omega) (fun k τ s' h1 => ⟨h1.1, mE_ok s'⟩) ?_ ?_ ?_
  · rintro k τ s' hk ⟨h1, rfl, hP⟩
    have ht := hG.tl_lt τ hk
    have hd := hG.hd_lt τ hk
    have g1 := (inn_mono x (x.hd τ) hk).trans_lt (hG.inn_lt _ hd)
    have g2 := (outf_mono x (x.tl τ) hk).trans_lt (hG.outf_lt _ ht)
    rw [Nat.succ_eq_add_one, inn_succ, ite_eq_left rfl] at g1
    rw [Nat.succ_eq_add_one, outf_succ, ite_eq_left rfl] at g2
    have e7 := hP.a7 _ hd
    have e8 := hP.a8 _ ht
    refine Ok.of (setArr (setArr (setArr (setArr (setArr s' 0 (τ + τ) (x.tl τ)) 0 (τ + τ + 1) (x.hd τ)) 4 τ
      (x.f τ)) 7 (x.hd τ) (inn x (x.hd τ) τ + x.f τ)) 8 (x.tl τ) (outf x (x.tl τ) τ + x.f τ))
      (fun Q' hQ' => ?_) ⟨h1, setReg_self _ _ _, rfl, Pre.congr (s := setArr (setArr (setArr (setArr
        (setArr s' 0 (τ + τ) (x.tl τ)) 0 (τ + τ + 1) (x.hd τ)) 4 τ (x.f τ)) 7 (x.hd τ)
          (inn x (x.hd τ) τ + x.f τ)) 8 (x.tl τ) (outf x (x.tl τ) τ + x.f τ)) ?_ rfl⟩
    · simp only [setArr] at hQ'
      simp only [Function.update_apply, Fin.isValue, Fin.reduceEq, ite_false, ite_true] at hQ'
      exec [h1, hP.l0, hP.l4, hP.l7, hP.l8, e7, e8]
      conj
      all_goals first | assumption | omega
    · simp only [setArr]
      constructor <;> upd
      · exact hP.a1
      · exact hP.a2
      · exact hP.a3
      · exact hP.a5
      · exact hP.a6
      · rw [List.length_set, List.length_set, hP.l0]
      · rw [List.length_set, hP.l4]
      · rw [List.length_set, hP.l7]
      · rw [List.length_set, hP.l8]
      · intro i hi
        have l0' := hP.l0
        rw [getD_set (by rw [List.length_set]; omega), getD_set (by omega),
          getD_set (by rw [List.length_set]; omega), getD_set (by omega)]
        by_cases hi' : i = τ
        · subst hi'
          simp
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
          exact hP.ends i (by omega)
      · intro i hi
        rw [getD_set (by rw [hP.l4]; omega)]
        by_cases hi' : i = τ
        · rw [ite_eq_left hi', hi']
        · rw [ite_eq_right hi']
          exact hP.amt i (by omega)
      · intro v hv
        rw [getD_set (by rw [hP.l7]; omega), inn_succ]
        by_cases hv' : v = x.hd τ
        · rw [ite_eq_left hv', ite_eq_left hv'.symm, hv']
        · rw [ite_eq_right hv', ite_eq_right (Ne.symm hv'), hP.a7 v hv, Nat.add_zero]
      · intro v hv
        rw [getD_set (by rw [hP.l8]; omega), outf_succ]
        by_cases hv' : v = x.tl τ
        · rw [ite_eq_left hv', ite_eq_left hv'.symm, hv']
        · rw [ite_eq_right hv', ite_eq_right (Ne.symm hv'), hP.a8 v hv, Nat.add_zero]
      · exact fun v hv => absurd hv (Nat.not_lt_zero v)
  · refine ⟨setReg_self _ _ _, rfl, ⟨h3, h4, h5, h7, h8, (congrArg _ h2).trans l0,
      (congrArg _ h6).trans l4, h9, h10, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i), fun v hv => (h11 v hv).1, fun v hv => (h11 v hv).2,
      fun v hv => absurd hv (Nat.not_lt_zero v)⟩⟩
  rintro τ s₂ ⟨-, rfl, hP⟩
  exact ⟨by omega, hP⟩

/-- The state after the temporary arc of `τ`, which goes from `p` to `r`. -/
def tempSt (x : Inst) (s : ST) (τ p r : ℕ) : ST :=
  setArr (setArr (setArr s 4 (x.m + τ)
    ((inn x τ x.m - outf x τ x.m) + (outf x τ x.m - inn x τ x.m))) 0 (x.m + τ + (x.m + τ)) p) 0
      (x.m + τ + (x.m + τ) + 1) r

theorem temp_ok {B : ℕ} (hG : Good x h B) {s₀ s : ST} (hP : Pre x x.m 0 s₀ s) :
    Ok h x.env tempC s fun s' t => t = x.n + 1 ∧ Pre x x.m x.n s₀ s' := by
  have hf := hG.fits
  have hB : 2 ^ B * 4 ≤ 2 ^ h := by
    have := Nat.pow_le_pow_right two_pos hG.bits
    rwa [pow_add] at this
  refine ok_for x.n (fun k τ s' => s'.1 2 = k ∧ τ = k ∧ Pre x x.m k s₀ s')
    (by omega) (fun k τ s' h1 => ⟨h1.1, nE_ok s'⟩) ?_ ⟨setReg_self _ _ _, rfl, hP.congr rfl⟩
    fun τ s' h1 => ⟨by omega, h1.2.2⟩
  rintro k τ s' hk ⟨h1, rfl, hP⟩
  have g1 := hG.inn_lt τ hk
  have g2 := hG.outf_lt τ hk
  have e7 := hP.a7 _ hk
  have e8 := hP.a8 _ hk
  -- The two cases differ only in the direction of the arc.
  have key : ∀ p r : ℕ, (outf x τ x.m < inn x τ x.m → p = τ ∧ r = x.n) →
      (¬ outf x τ x.m < inn x τ x.m → p = x.n ∧ r = τ) →
      Pre x x.m (τ + 1) s₀ (tempSt x s' τ p r) := by
    intro p r hp hr
    have l0' := hP.l0
    have l4' := hP.l4
    simp only [tempSt, setArr]
    constructor <;> upd
    · exact hP.a1
    · exact hP.a2
    · exact hP.a3
    · exact hP.a5
    · exact hP.a6
    · rw [List.length_set, List.length_set, hP.l0]
    · rw [List.length_set, hP.l4]
    · exact hP.l7
    · exact hP.l8
    · intro i hi
      rw [getD_set (by rw [List.length_set]; omega), getD_set (by omega),
        getD_set (by rw [List.length_set]; omega), getD_set (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hP.ends i hi
    · intro i hi
      rw [getD_set (by omega), ite_eq_right (by omega)]
      exact hP.amt i hi
    · exact hP.a7
    · exact hP.a8
    · intro v hv
      rw [getD_set (by omega), getD_set (by rw [List.length_set]; omega), getD_set (by omega),
        getD_set (by rw [List.length_set]; omega), getD_set (by omega)]
      by_cases hv' : v = τ
      · subst hv'
        simpa using ⟨hp, fun g => hr (Nat.not_lt.2 g)⟩
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hP.temp v (by omega)
  by_cases hc : outf x τ x.m < inn x τ x.m
  · refine Ok.of (tempSt x s' τ τ x.n) (fun Q' hQ' => ?_) ⟨h1, setReg_self _ _ _, rfl, (key τ x.n (fun _ => ⟨rfl, rfl⟩)
      fun hn => absurd hc hn).congr rfl⟩
    simp only [tempSt, setArr] at hQ'
    simp only [Function.update_apply, Fin.isValue, Fin.reduceEq, ite_false, ite_true] at hQ'
    exec [h1, hP.l0, hP.l4, hP.l7, hP.l8, e7, e8, hc]
    conj
    all_goals first
      | omega
      | (intro hn
         first
          | exact absurd trivial hn
          | (conj
             all_goals first | assumption | omega))
  · refine Ok.of (tempSt x s' τ x.n τ) (fun Q' hQ' => ?_) ⟨h1, setReg_self _ _ _, rfl, (key x.n τ (fun hn => absurd hn hc)
      fun _ => ⟨rfl, rfl⟩).congr rfl⟩
    simp only [tempSt, setArr] at hQ'
    simp only [Function.update_apply, Fin.isValue, Fin.reduceEq, ite_false, ite_true] at hQ'
    exec [h1, hP.l0, hP.l4, hP.l7, hP.l8, e7, e8, hc]
    conj
    all_goals first
      | omega
      | (intro hn
         first
          | exact False.elim hn
          | (conj
             all_goals first | assumption | omega))

/-! ### The adjacency lists -/

/-- The steps with numbers less than `k` that start at `v`, the last one first. -/
def adjl (e : List ℕ) (k v : ℕ) : List ℕ := ((List.range k).filter fun d => e.getD d 0 = v).reverse

theorem adjl_succ (e : List ℕ) (k v : ℕ) :
    adjl e (k + 1) v = if e.getD k 0 = v then k :: adjl e k v else adjl e k v := by
  unfold adjl
  rw [List.range_succ, List.filter_append]
  by_cases hv : e.getD k 0 = v
  · simp only [List.filter_cons, List.filter_nil, hv, decide_true, ite_true, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  · simp only [List.filter_cons, List.filter_nil, hv, decide_false, Bool.false_eq_true, ite_false,
      List.append_nil]

theorem mem_adjl {e : List ℕ} {k v d : ℕ} : d ∈ adjl e k v ↔ d < k ∧ e.getD d 0 = v := by
  simp [adjl]

theorem sum_adjl {e : List ℕ} {n : ℕ} :
    ∀ k : ℕ, (∀ i < k, e.getD i 0 ≤ n) → left n (adjl e k) = k
  | 0, _ => by simp [left, adjl]
  | k + 1, he => by
    have h1 := he k (by omega)
    have h2 := left_update h1 (rem := adjl e (k + 1)) (h := k) (L := adjl e k (e.getD k 0))
      (by rw [adjl_succ, ite_eq_left rfl])
    have h3 : Function.update (adjl e (k + 1)) (e.getD k 0) (adjl e k (e.getD k 0)) = adjl e k := by
      funext v
      by_cases hv : v = e.getD k 0
      · rw [hv, Function.update_self]
      · rw [Function.update_of_ne hv, adjl_succ, ite_eq_right (Ne.symm hv)]
    rw [h3, sum_adjl k fun i hi => he i (by omega)] at h2
    exact h2.symm

theorem adj_ok (hf : 8 * (x.m + x.n) + 8 ≤ 2 ^ h) {s : ST} {e : List ℕ} (h0 : s.2 0 = e)
    (l0 : e.length = 2 * (x.m + x.n)) (he : ∀ i < 2 * (x.m + x.n), e.getD i 0 ≤ x.n)
    (l1 : (s.2 1).length = 2 * (x.m + x.n)) (l2 : s.2 2 = List.replicate (x.n + 1) 0) :
    Ok h x.env adjC s fun s' t => t = 2 * (x.m + x.n) + 1 ∧ (s'.2 1).length = 2 * (x.m + x.n) ∧
      Adj x e (s'.2 1) (s'.2 2) (adjl e (2 * (x.m + x.n))) ∧ s'.2 0 = e ∧ s'.2 3 = s.2 3 ∧
      s'.2 4 = s.2 4 ∧ s'.2 5 = s.2 5 ∧ s'.2 6 = s.2 6 := by
  refine ok_for (2 * (x.m + x.n)) (fun k τ s' => s'.1 2 = k ∧ τ = k ∧ (s'.2 1).length = 2 * (x.m + x.n) ∧
      (s'.2 2).length = x.n + 1 ∧ (∀ v ≤ x.n, Chain (s'.2 1) ((s'.2 2).getD v 0) (adjl e k v)) ∧
      s'.2 0 = e ∧ s'.2 3 = s.2 3 ∧ s'.2 4 = s.2 4 ∧ s'.2 5 = s.2 5 ∧ s'.2 6 = s.2 6)
    (by omega) (fun k τ s' h1 => ⟨h1.1, ?_⟩) ?_ ?_ ?_
  · obtain ⟨g1, g2⟩ := kE_ok (x := x) (h := h) (by omega) s'
    refine ⟨⟨g1, g1, by rw [g2]; omega⟩, ?_⟩
    change kE.eval x.env s' + kE.eval x.env s' = _
    rw [g2]
    omega
  · rintro k τ s' hk ⟨h1, rfl, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hv := he τ hk
    refine Ok.of (setArr (setArr s' 1 τ ((s'.2 2).getD (e.getD τ 0) 0)) 2 (e.getD τ 0) (τ + 1))
      (fun Q' hQ' => ?_) ⟨h1, setReg_self _ _ _, rfl, ?_⟩
    · simp only [setArr] at hQ'
      simp only [Function.update_apply, Fin.isValue, Fin.reduceEq, ite_false] at hQ'
      exec [h1, h2, h3, h5, l0]
      conj
      all_goals first | assumption | omega
    · simp only [setReg, setArr]
      upd
      refine ⟨by rw [List.length_set, h2], by rw [List.length_set, h3], fun v hv' => ?_, h5, h6, h7, h8, h9⟩
      have h10 : Chain ((s'.2 1).set τ ((s'.2 2).getD (e.getD τ 0) 0)) ((s'.2 2).getD v 0) (adjl e τ v) :=
        (h4 v hv').set (by omega) fun hn => lt_irrefl _ (mem_adjl.1 hn).1
      rw [getD_set (by omega), adjl_succ]
      by_cases hv'' : v = e.getD τ 0
      · rw [ite_eq_left hv'', ite_eq_left hv''.symm]
        refine ⟨rfl, ?_⟩
        rw [getD_set (by omega), ite_eq_left rfl, ← hv'']
        rw [← hv''] at h10
        exact h10
      · rw [ite_eq_right hv'', ite_eq_right (Ne.symm hv'')]
        exact h10
  · refine ⟨setReg_self _ _ _, rfl, l1, (congrArg _ l2).trans (List.length_replicate ..), fun v hv => ?_,
      h0, rfl, rfl, rfl, rfl⟩
    change (s.2 2).getD v 0 = 0
    rw [l2, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  · rintro τ s' ⟨h1, rfl, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨rfl, h2, ⟨⟨h3, h4, fun v _ d hd => (mem_adjl.1 hd).1, fun v _ d hd => (mem_adjl.1 hd).2,
      fun d _ _ => mem_adjl.2 ⟨code_lt d, rfl⟩⟩, sum_adjl _ he⟩, h5, h6, h7, h8, h9⟩

end EulerProgram

end MinCostFlowRandomizedNearLinear
