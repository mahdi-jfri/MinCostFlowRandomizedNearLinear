module

public import Mathlib.Logic.Relation
public import MinCostFlowRandomizedNearLinear.Program.Finish.Tools

/-!
# A graph search in linear time

The input is a number `N` of vertices and a list of edges. The first loop links the edges with the same
tail: `prev` gives, for a vertex and a position in the list, the last edge before this position with this
tail. The second loop is a graph search with a stack. It marks all vertices that can be reached from the
last vertex `N - 1` by at least one edge.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SearchProgram

open Cslib.WordRAM BoxProgram FinishProgram

/-- A graph: the number of vertices, and the edges with their tails and heads. -/
abbrev Gr : Type := ℕ × List (ℕ × ℕ)

/-- The tail of edge `e`. -/
def tl (g : Gr) (e : ℕ) : ℕ := (g.2.getD e (0, 0)).1

/-- The head of edge `e`. -/
def hd (g : Gr) (e : ℕ) : ℕ := (g.2.getD e (0, 0)).2

/-- The ends of all edges are vertices, and there is a vertex. -/
structure Ok (g : Gr) : Prop where
  pos : 0 < g.1
  tl_lt : ∀ e < g.2.length, tl g e < g.1
  hd_lt : ∀ e < g.2.length, hd g e < g.1

/-- There is an edge from `x` to `y`. -/
def Edge (g : Gr) (x y : ℕ) : Prop := ∃ e < g.2.length, tl g e = x ∧ hd g e = y

/-! ### Linked edges -/

/-- The last edge before position `i` with tail `v`, plus one. It is zero if there is none. -/
def prev (g : Gr) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if tl g i = v then i + 1 else prev g v i

/-- The number of edges before position `i` with tail `v`. -/
def cnt (g : Gr) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => cnt g v i + if tl g i = v then 1 else 0

/-- The number of edges on the chain that starts at the pointer `p`. -/
def rem (g : Gr) : ℕ → ℕ
  | 0 => 0
  | e + 1 => cnt g (tl g e) (e + 1)

theorem prev_le (g : Gr) (v i : ℕ) : prev g v i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp only [prev]; split_ifs <;> omega

theorem rem_prev (g : Gr) (v i : ℕ) : rem g (prev g v i) = cnt g v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases h : tl g i = v
    · simp only [prev, h, ite_true, rem]
    · simp only [prev, cnt, h, ite_false, ih, add_zero]

theorem tl_prev (g : Gr) (v i : ℕ) (h : prev g v i ≠ 0) : tl g (prev g v i - 1) = v := by
  induction i with
  | zero => exact absurd rfl h
  | succ i ih =>
    by_cases hv : tl g i = v
    · simp only [prev, hv, ite_true, Nat.add_sub_cancel]
    · simp only [prev, hv, ite_false] at h ⊢
      exact ih h

/-- Every edge before position `i` with tail `v` is on the chain. -/
theorem lt_prev (g : Gr) (v i e : ℕ) (he : e < i) (hv : tl g e = v) : e < prev g v i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : tl g i = v
    · simp only [prev, h, ite_true]; exact he
    · simp only [prev, h, ite_false]
      refine ih (lt_of_le_of_ne (Nat.le_of_lt_succ he) ?_)
      rintro rfl
      exact h hv

theorem sum_cnt (g : Gr) (hg : Ok g) (i : ℕ) (hi : i ≤ g.2.length) :
    ∑ v ∈ Finset.range g.1, cnt g v i = i := by
  induction i with
  | zero => simp [cnt]
  | succ i ih =>
    simp only [cnt, Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq, Finset.mem_range,
      hg.tl_lt i hi, ite_true]

/-- The number of edges with tail `v`. -/
def deg (g : Gr) (v : ℕ) : ℕ := cnt g v g.2.length

/-! ### The search -/

/-- What is stored for the search: the last edge of each vertex, and for each edge the one before it with
the same tail. -/
structure Linked (g : Gr) (H X : List ℕ) : Prop where
  ok : Ok g
  lengthH : H.length = g.1
  lengthX : X.length = g.2.length
  head : ∀ v < g.1, H.getD v 0 = prev g v g.2.length
  next : ∀ e < g.2.length, X.getD e 0 = prev g (tl g e) e

/-- The input of the search. -/
abbrev SIn : Type := Gr × List ℕ × List ℕ

/-- The state: the pointer to the next edge, and the height of the stack. -/
abbrev St : Type := ℕ × ℕ

/-- The search has reached `x`: it is the start or it is marked. -/
def Seen (g : Gr) (M : List ℕ) (x : ℕ) : Prop := x = g.1 - 1 ∨ M.getD x 0 ≠ 0

/-- The invariant of the search. The arrays are the marks and the stack. -/
structure Inv (y : SIn × St) (a : Fin 2 → List ℕ) : Prop where
  linked : Linked y.1.1 y.1.2.1 y.1.2.2
  lengthM : (a 0).length = y.1.1.1
  lengthK : (a 1).length = y.1.1.1
  ptr_le : y.2.1 ≤ y.1.1.2.length
  /-- There is room on the stack for all vertices without a mark. -/
  room : y.2.2 + ∑ v ∈ Finset.range y.1.1.1, (if (a 0).getD v 0 = 0 then 1 else 0) ≤ y.1.1.1
  /-- Marked vertices can be reached. -/
  sound : ∀ v < y.1.1.1, (a 0).getD v 0 ≠ 0 → Relation.TransGen (Edge y.1.1) (y.1.1.1 - 1) v
  stack : ∀ i < y.2.2, (a 1).getD i 0 < y.1.1.1 ∧ (a 0).getD ((a 1).getD i 0) 0 ≠ 0
  ptr : y.2.1 ≠ 0 → Seen y.1.1 (a 0) (tl y.1.1 (y.2.1 - 1))
  /-- An edge from a reached vertex has a marked head, or it is still to come. -/
  complete : ∀ e < y.1.1.2.length, Seen y.1.1 (a 0) (tl y.1.1 e) →
    (a 0).getD (hd y.1.1 e) 0 ≠ 0 ∨ (∃ i < y.2.2, (a 1).getD i 0 = tl y.1.1 e) ∨
      (e < y.2.1 ∧ tl y.1.1 (y.2.1 - 1) = tl y.1.1 e)

/-- The number of passes that are left, at most. -/
def pot (y : SIn × St) (a : Fin 2 → List ℕ) : ℕ :=
  rem y.1.1 y.2.1 + ∑ i ∈ Finset.range y.2.2, (1 + deg y.1.1 ((a 1).getD i 0)) +
    ∑ v ∈ Finset.range y.1.1.1, if (a 0).getD v 0 = 0 then 1 + deg y.1.1 v else 0

/-- One pass. If the pointer is at an edge, look at the head of this edge, mark it and put it on the stack
if it has no mark, and move on. Otherwise take a vertex from the stack and go to its last edge. -/
def step (y : SIn × St) (a : Fin 2 → List ℕ) : St × (Fin 2 → List ℕ) :=
  if decide (0 < y.2.1) then
    let m := (a 0).getD (hd y.1.1 (y.2.1 - 1)) 0
    if decide (0 < m) then ((y.1.2.2.getD (y.2.1 - 1) 0, y.2.2), a)
    else
      let a := Function.update a 0 ((a 0).set (hd y.1.1 (y.2.1 - 1)) 1)
      ((y.1.2.2.getD (y.2.1 - 1) 0, y.2.2 + 1),
        Function.update a 1 ((a 1).set y.2.2 (hd y.1.1 (y.2.1 - 1))))
  else
    let k := (a 1).getD (y.2.2 - 1) 0
    ((y.1.2.1.getD k 0, y.2.2 - 1), a)

theorem getD_set (l : List ℕ) (i j v : ℕ) (hi : i < l.length) :
    (l.set i v).getD j 0 = if i = j then v else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> simp

/-- When one vertex gets a mark, its part of a sum over the vertices without a mark goes away. -/
theorem sum_mark (w : ℕ → ℕ) (M : List ℕ) (N u : ℕ) (hu : u < N) (hM : u < M.length)
    (h0 : M.getD u 0 = 0) :
    (∑ v ∈ Finset.range N, if (M.set u 1).getD v 0 = 0 then w v else 0) + w u =
      ∑ v ∈ Finset.range N, if M.getD v 0 = 0 then w v else 0 := by
  have hu' := Finset.mem_range.2 hu
  rw [← Finset.sum_erase_add _ _ hu', ← Finset.sum_erase_add (Finset.range N)
    (fun v => if M.getD v 0 = 0 then w v else 0) hu']
  simp only [getD_set _ _ _ _ hM, h0, ite_true, one_ne_zero, ite_false, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hv).symm]

/-- A pass keeps the invariant and lowers the potential. -/
theorem inv_step {y : SIn × St} {a : Fin 2 → List ℕ} (hI : Inv y a) (hgo : 0 < y.2.1 ∨ 0 < y.2.2) :
    Inv (y.1, (step y a).1) (step y a).2 ∧ pot (y.1, (step y a).1) (step y a).2 + 1 ≤ pot y a := by
  obtain ⟨⟨g, H, X⟩, p, t⟩ := y
  obtain ⟨hL, hM, hK, hp, hroom, hsound, hstack, hptr, hcomp⟩ := hI
  dsimp only at *
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · -- take a vertex from the stack
    have ht : 0 < t := by omega
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨hx, hmx⟩ := hstack t (Nat.lt_succ_self t)
    simp only [step, lt_irrefl, decide_false, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
    generalize hxe : (a 1).getD t 0 = x at *
    have hhead := hL.head x hx
    refine ⟨⟨hL, hM, hK, ?_, ?_, hsound, fun i hi => hstack i (Nat.lt_succ_of_lt hi), fun h => ?_,
      fun e he hs => ?_⟩, ?_⟩
    · dsimp only
      rw [hhead]; exact prev_le _ _ _
    · dsimp only; omega
    · dsimp only at h ⊢
      rw [hhead] at h ⊢
      rw [tl_prev _ _ _ h]
      exact .inr hmx
    · dsimp only at hs ⊢
      rcases hcomp e he hs with h | ⟨i, hi, h⟩ | h
      · exact .inl h
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact .inr (.inl ⟨i, hi, h⟩)
        · have hex : tl g e = x := h.symm.trans hxe
          have := lt_prev g x _ e he hex
          refine .inr (.inr ⟨by rw [hhead]; exact this, ?_⟩)
          rw [hhead, tl_prev _ _ _ (Nat.ne_zero_of_lt this), hex]
      · omega
    · have hr : rem g 0 = 0 := rfl
      simp only [pot, hhead, rem_prev, Finset.sum_range_succ, hxe, hr, deg]
      omega
  · -- look at an edge
    obtain ⟨e, rfl⟩ : ∃ e, p = e + 1 := ⟨p - 1, by omega⟩
    have he : e < g.2.length := hp
    have hnext := hL.next e he
    have hse := hptr (Nat.succ_ne_zero e)
    simp only [Nat.add_sub_cancel] at hse
    have hrem : rem g (prev g (tl g e) e) + 1 = rem g (e + 1) := by
      rw [rem_prev]; simp [rem, cnt]
    have hu := hL.ok.hd_lt e he
    have hreach : Relation.TransGen (Edge g) (g.1 - 1) (hd g e) := by
      rcases hse with h | h
      · exact .single ⟨e, he, h, rfl⟩
      · exact .tail (hsound _ (hL.ok.tl_lt e he) h) ⟨e, he, rfl, rfl⟩
    -- the edges that are still to come from the same tail
    have hlater : ∀ e' < e + 1, tl g e = tl g e' → e' ≠ e →
        e' < prev g (tl g e) e ∧ tl g (prev g (tl g e) e - 1) = tl g e' := fun e' h1 h2 h3 => by
      have := lt_prev g (tl g e) e e' (by omega) h2.symm
      exact ⟨this, by rw [tl_prev _ _ _ (by omega), h2]⟩
    simp only [step, Nat.succ_pos, decide_true, ite_true, Nat.add_sub_cancel, hnext]
    by_cases hm : 0 < (a 0).getD (hd g e) 0
    · simp only [hm, decide_true, ite_true]
      refine ⟨⟨hL, hM, hK, (prev_le _ _ _).trans he.le, hroom, hsound, hstack, fun h => ?_,
        fun e' he' hs => ?_⟩, ?_⟩
      · dsimp only at h ⊢
        rw [tl_prev _ _ _ h]
        exact hse
      · rcases hcomp e' he' hs with h | h | ⟨h1, h2⟩
        · exact .inl h
        · exact .inr (.inl h)
        · by_cases hee : e' = e
          · subst hee; exact .inl hm.ne'
          · exact .inr (.inr (hlater e' h1 h2 hee))
      · simp only [pot]; omega
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
      have hm0 : (a 0).getD (hd g e) 0 = 0 := by omega
      have huM : hd g e < (a 0).length := by rw [hM]; exact hu
      have hs1 := sum_mark (fun _ => 1) (a 0) g.1 (hd g e) hu huM hm0
      have hs2 := sum_mark (fun v => 1 + deg g v) (a 0) g.1 (hd g e) hu huM hm0
      have htK : t < (a 1).length := by rw [hK]; omega
      have hmark : ∀ v, (a 0).getD v 0 ≠ 0 → ((a 0).set (hd g e) 1).getD v 0 ≠ 0 := fun v hv => by
        rw [getD_set _ _ _ _ huM]; split_ifs <;> omega
      have hmark' : ((a 0).set (hd g e) 1).getD (hd g e) 0 ≠ 0 := by
        rw [getD_set _ _ _ _ huM]; simp
      have hold : ∀ i < t, ((a 1).set t (hd g e)).getD i 0 = (a 1).getD i 0 := fun i hi => by
        rw [getD_set _ _ _ _ htK, ite_eq_right (by omega)]
      have hnew : ((a 1).set t (hd g e)).getD t 0 = hd g e := by
        rw [getD_set _ _ _ _ htK, ite_eq_left rfl]
      refine ⟨⟨hL, ?_, ?_, (prev_le _ _ _).trans he.le, ?_, fun v hv h => ?_, fun i hi => ?_,
        fun h => ?_, fun e' he' hs => ?_⟩, ?_⟩ <;>
        simp only [Function.update_self, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
          Function.update_of_ne] at *
      · simpa using hM
      · simpa using hK
      · omega
      · rw [getD_set _ _ _ _ huM] at h
        split_ifs at h with huv
        · exact huv ▸ hreach
        · exact hsound v hv h
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [hold i hi]
          exact ⟨(hstack i hi).1, hmark _ (hstack i hi).2⟩
        · rw [hnew]
          exact ⟨hu, hmark'⟩
      · rw [tl_prev _ _ _ h]
        exact hse.imp id fun h => hmark _ h
      · by_cases hee : tl g e' = hd g e
        · exact .inr (.inl ⟨t, Nat.lt_succ_self t, by rw [hnew, hee]⟩)
        have hs' : Seen g (a 0) (tl g e') := by
          refine hs.imp id fun h => ?_
          rwa [getD_set _ _ _ _ huM, ite_eq_right (Ne.symm hee)] at h
        rcases hcomp e' he' hs' with h | ⟨i, hi, h⟩ | ⟨h1, h2⟩
        · exact .inl (hmark _ h)
        · exact .inr (.inl ⟨i, by omega, by rw [hold i hi, h]⟩)
        · by_cases hee : e' = e
          · subst hee; exact .inl hmark'
          · exact .inr (.inr (hlater e' h1 h2 hee))
      · simp only [pot, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
          Function.update_of_ne, Finset.sum_range_succ, hnew]
        rw [Finset.sum_congr rfl fun i hi => by rw [hold i (Finset.mem_range.1 hi)]]
        omega

/-- At the end the marked vertices are the reached ones. -/
theorem inv_end {x : SIn} {a : Fin 2 → List ℕ} (hI : Inv (x, (0, 0)) a) {v : ℕ} (hv : v < x.1.1) :
    (a 0).getD v 0 ≠ 0 ↔ Relation.TransGen (Edge x.1) (x.1.1 - 1) v := by
  refine ⟨hI.sound v hv, fun h => ?_⟩
  have hstep : ∀ w, Seen x.1 (a 0) w → ∀ z, Edge x.1 w z → (a 0).getD z 0 ≠ 0 := by
    rintro w hw z ⟨e, he, rfl, rfl⟩
    rcases hI.complete e he hw with h | ⟨i, hi, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hi (Nat.not_lt_zero _)
    · exact absurd h (Nat.not_lt_zero _)
  induction h with
  | single h => exact hstep _ (.inl rfl) _ h
  | tail _ h ih =>
    obtain ⟨e, he, h1, h2⟩ := h
    exact hstep _ (.inr (ih (h1 ▸ hI.linked.ok.tl_lt e he))) _ ⟨e, he, h1, h2⟩

/-- The search starts at the last edge of the vertex `N - 1`, with an empty stack and without marks. -/
theorem inv_start {x : SIn} (hL : Linked x.1 x.2.1 x.2.2) :
    Inv (x, (x.2.1.getD (x.1.1 - 1) 0, 0)) fun _ => List.replicate x.1.1 0 := by
  have h0 : ∀ v, (List.replicate x.1.1 0).getD v 0 = 0 := fun v => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  have hs : x.1.1 - 1 < x.1.1 := Nat.sub_lt hL.ok.pos one_pos
  have hhead := hL.head _ hs
  refine ⟨hL, by simp, by simp, ?_, by simp, fun v _ h => absurd (h0 v) h,
    fun i hi => absurd hi (Nat.not_lt_zero _), fun h => ?_, fun e he h => ?_⟩
  · dsimp only
    rw [hhead]; exact prev_le _ _ _
  · dsimp only at h ⊢
    rw [hhead] at h ⊢
    exact .inl (tl_prev _ _ _ h)
  · have h1 : tl x.1 e = x.1.1 - 1 := h.resolve_right fun h => h (h0 _)
    have := lt_prev _ _ _ e he h1
    dsimp only
    rw [hhead]
    exact .inr (.inr ⟨this, by rw [tl_prev _ _ _ (Nat.ne_zero_of_lt this), h1]⟩)

theorem pot_start {x : SIn} (hL : Linked x.1 x.2.1 x.2.2) :
    pot (x, (x.2.1.getD (x.1.1 - 1) 0, 0)) (fun _ => List.replicate x.1.1 0) ≤
      x.1.1 + 2 * x.1.2.length := by
  have h0 : ∀ v, (List.replicate x.1.1 0).getD v 0 = 0 := fun v => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  have hs : x.1.1 - 1 < x.1.1 := Nat.sub_lt hL.ok.pos one_pos
  have h1 := sum_cnt x.1 hL.ok _ le_rfl
  have h2 := Finset.single_le_sum (f := fun v => cnt x.1 v x.1.2.length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hs)
  simp only [pot, hL.head _ hs, rem_prev, Finset.range_zero, Finset.sum_empty, h0, ite_true]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, deg, h1, smul_eq_mul] at h2 ⊢
  omega

end SearchProgram

end MinCostFlowRandomizedNearLinear
