module

public import MinCostFlowRandomizedNearLinear.Program.Section6.Track

/-!
# Lemma 5.6(b): the start, the time between two saves, and the output

The state at time zero agrees with the start of the trajectory (`track_start`). The head of the heap is a
position with the least save time (`head_spec`), and up to this time the state follows the trajectory
(`track_advance_to`). If the state agrees with the trajectory at the time `T`, then the output is the vector of
Definition 6.18 (`entry_cast`). `Passes.lean` has the passes of the loop.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

open Matrix CalcData.Estimates

variable {S ρ : Type*} {E : Net S ρ} {approx : ℕ × S × ρ × ℤ → ℤ} {R C : Type*} [Fintype R]
  [DecidableEq R] [Fintype C] [DecidableEq C] {X : CalcData R C} {Y : Rounding X} {P : ℕ}
  {num : X.Pos → ℕ} {rI : ℕ → ℤ}

variable (L : Link X Y E approx P num rI)
include L

/-! ## The start -/

theorem Link.rI_lt {y : ℕ} (hy : y < P) : (rI y).natAbs < 2 ^ (300 * E.h) := by
  have hh := L.gr.num.h_ge
  have hq := L.gr.num.q_le
  obtain ⟨x, rfl⟩ := L.surj y hy
  have h1 : (rI (num x) : ℝ) = 2 ^ (E.q + 8) * X.rtilde Y x := by
    rw [← L.r_eq x, L.rho_eq]
    field_simp
  refine L.natAbs_lt (c := 0) h1 ?_ (by omega)
  rw [pow_zero, one_mul]
  exact (L.abs_rtilde_le x).trans L.D_le_R

theorem Link.shift_lt {y : ℕ} (hy : y < P) {a : ℕ} (ha : a ≤ 1200 * E.h) :
    (cut E.wd (rI y) * 2 ^ a).natAbs < 2 ^ E.wd := by
  have hh := L.gr.num.h_ge
  rw [cut_eq ((L.rI_lt hy).trans (pow_lt_wd (by omega))), Int.natAbs_mul, Int.natAbs_pow]
  refine (Nat.mul_lt_mul_of_pos_right (L.rI_lt hy) (Nat.pow_pos (by norm_num))).trans ?_
  change 2 ^ _ * 2 ^ _ < _
  rw [← pow_add]
  exact pow_lt_wd (by omega)

/-- The state after the first `j` positions got their entries of `r̃`. -/
structure Started (E : Net S ρ) (approx : ℕ × S × ρ × ℤ → ℤ) (P : ℕ) (rI : ℕ → ℤ) (j : ℕ) (s : Sim) :
    Prop where
  good : ∃ p : ℕ → Prop, Good E 0 p s ∧ (∀ y < j, p y) ∧ ∀ y, p y → y < P
  bad : s.bad = false
  prop1 : Prop1 E approx P (fun y => y < j) s
  sum1 : ∀ z < P, (E.look s z).s1 ≡ (if z < j then K1 E rI z else 0) [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)]
  sum2 : Sum2 E P (fun z => if z < j then K2 E rI z else 0) s
  same : ∀ z < P, Same E 0 rec0 (E.look s z)

theorem started (j : ℕ) (hj : j ≤ P) :
    Started E approx P rI j (E.start approx ((List.range j).map fun y => (y, rI y))) := by
  have hh := L.gr.num.h_ge
  have hg := g_le L.gr.num
  induction j with
  | zero =>
    have hl : ∀ y, E.look ⟨[], [], false⟩ y = rec0 := fun y => (clk_rec0 L.gr.num).fit.norm_eq
    refine ⟨⟨fun _ => False, ⟨⟨isKeyed_nil, isKeyed_nil, fun k => ?_⟩, fun y _ => ?_, fun y _ => ?_,
      fun _ _ h => h.elim⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => h.elim⟩, rfl,
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun z _ => ?_, fun z _ => ?_, fun z _ => ?_⟩
    · simp [Net.start, keyedFind]
    · simp [Net.start, keyedFind]
    · change Clk E 0 (E.look ⟨[], [], false⟩ y)
      rw [hl]
      exact clk_rec0 L.gr.num
    · change (E.look ⟨[], [], false⟩ z).s1 ≡ _ [ZMOD _]
      rw [hl]
      exact modEq_of_eq (by simp [rec0])
    · change (E.look ⟨[], [], false⟩ z).s2 ≡ _ + ∑ y ∈ _, _ * (E.look ⟨[], [], false⟩ y).u [ZMOD _]
      simp only [hl]
      exact modEq_of_eq (by simp [rec0])
    · change Same E 0 rec0 (E.look ⟨[], [], false⟩ z)
      rw [hl]
      exact .refl _ _
  | succ j ih =>
    obtain ⟨⟨p, h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := ih (by omega)
    set s := E.start approx ((List.range j).map fun y => (y, rI y)) with hs
    have hjP : j < P := by omega
    have hstart : E.start approx ((List.range (j + 1)).map fun y => (y, rI y)) =
        E.prop approx 0 s j (cut E.wd (rI j) * 2 ^ (E.g + 65 * E.h - (E.q + 8)))
          (cut E.wd (rI j) * 2 ^ (E.g + 130 * E.h - (E.q + 8))) := by
      rw [hs, Net.start, Net.start, List.range_succ, List.map_append, List.foldl_append]
      rfl
    have d1 := L.shift_lt hjP (a := E.g + 65 * E.h - (E.q + 8)) (by omega)
    have d2 := L.shift_lt hjP (a := E.g + 130 * E.h - (E.q + 8)) (by omega)
    have hcut : cut E.wd (rI j) = rI j := cut_eq ((L.rI_lt hjP).trans (pow_lt_wd (by omega)))
    obtain ⟨p', a1, a2, a3, a4, a5⟩ :=
      prop_spec (approx := approx) L.gr (Nat.zero_le _) h1 hjP d1 d2
    obtain ⟨b1, b2⟩ := prop_inv L.gr (Nat.zero_le _) h1 hjP d1 d2 h5 h7
    rw [hstart]
    have hz : ∀ (z : ℕ) (K : ℕ → ℤ), ((if z < j then K z else 0) + if j = z then K j else 0) =
        if z < j + 1 then K z else 0 := by
      intro z K
      rcases lt_trichotomy z j with h | h | h
      · rw [ite_eq_left h, ite_eq_right h.ne', ite_eq_left (h.trans (Nat.lt_succ_self j)), add_zero]
      · subst h
        simp
      · rw [ite_eq_right h.not_gt, ite_eq_right h.ne, ite_eq_right (by omega), add_zero]
    refine ⟨⟨p', a1, fun y hy => a2 y ?_, fun y hy => (a4 y hy).elim (h3 y) id⟩, a3.trans h4,
      fun z hz' h => b1 z hz' (by omega), fun z hz' => ?_, fun z hz' => ?_, fun z hz' =>
        (h8 z hz').trans (a5 z hz').1⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hy with h | h
      · exact .inl (h2 y h)
      · exact .inr h
    · refine ((a5 z hz').2.1.trans ((h6 z hz').add_right _)).trans (modEq_of_eq ?_)
      rw [hcut, ← hz]
      rfl
    · refine (b2 z hz').trans (modEq_of_eq ?_)
      rw [hcut]
      exact congrArg (· + _) (hz z (K2 E rI))

/-- The start of the algorithm is the start of the trajectory. -/
theorem track_start :
    Track X Y E approx P num rI 0 (E.start approx ((List.range P).map fun y => (y, rI y))) 0 := by
  classical
  obtain ⟨⟨p, h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := started L P le_rfl
  have hp : p = fun y => y < P := funext fun y => propext ⟨h3 y, h2 y⟩
  subst hp
  have hnu : ∀ z < P, nuI E (E.start approx ((List.range P).map fun y => (y, rI y))) z = 0 := by
    intro z hz
    rw [nuI, (h8 z hz).om]
    simp [rec0, betaI]
  refine ⟨⟨h1, fun z hz _ => h5 z hz hz, fun z hz => ?_, fun z hz => ?_⟩, h4, fun x => ?_, fun x => ?_,
    fun x => ?_, ?_⟩
  · refine (h6 z hz).trans (modEq_of_eq ?_)
    rw [ite_eq_left hz, hnu z hz, Finset.sum_eq_zero fun y hy => by
      rw [hnu y (Finset.mem_range.1 hy), mul_zero]]
    ring
  · refine (h7 z hz).trans (modEq_of_eq ?_)
    dsimp only
    rw [ite_eq_left hz]
  · rw [(h8 _ (L.lt x)).cur, cur_self E (r := rec0) (n := 0) rfl]
    simp [rec0, CalcData.traj]
  · refine .inl ⟨?_, ?_⟩
    · rw [(h8 _ (L.lt x)).om]
      simp [rec0, CalcData.traj]
    · rw [(h8 _ (L.lt x)).last]
      rfl
  · rw [(h8 _ (L.lt x)).acc, (h8 _ (L.lt x)).last]
    simp [rec0]
  · rw [Finset.filter_eq_empty_iff.2 fun x _ => ?_]
    · rfl
    · rintro ⟨m, hm, -⟩
      omega

/-! ## The loop -/

/-- Several ticks, if no save time is reached before. -/
theorem track_advance_to {n k t : ℕ} {s : Sim}
    (hT : Track X Y E approx P num rI n s k) (hnt : n ≤ t) (ht : t ≤ 2 ^ E.lT)
    (hnxt : ∀ x, t ≤ (E.look s (num x)).nxt) : Track X Y E approx P num rI t s k := by
  induction t, hnt using Nat.le_induction with
  | base => exact hT
  | succ t _ ih =>
    exact track_advance L (ih (by omega) fun x => (Nat.le_succ t).trans (hnxt x)) ht hnxt

/-- The first key of the heap belongs to a position with the least save time. -/
theorem head_spec {n k : ℕ} {s : Sim} (hT : Track X Y E approx P num rI n s k) :
    (IsEmpty X.Pos ∧ s.heap.head? = none) ∨ ∃ x : X.Pos,
      s.heap.head? = some ((E.look s (num x)).nxt * 2 ^ (4 * E.h) + num x, ()) ∧
        ∀ x', (E.look s (num x)).nxt ≤ (E.look s (num x')).nxt := by
  have hH := hT.inv.good.heap
  have hM : ∀ x, num x < 2 ^ (4 * E.h) := fun x => (L.lt x).trans_le L.gr.P_le
  have hin : ∀ x, ((E.look s (num x)).nxt * 2 ^ (4 * E.h) + num x, ()) ∈ s.heap := fun x =>
    (hH.mem _).2 ⟨num x, hM x, (hT.inv.good.some_iff _ (hM x)).2 (L.lt x), rfl⟩
  cases hhead : s.heap.head? with
  | none =>
    refine .inl ⟨⟨fun x => ?_⟩, rfl⟩
    have h1 := hin x
    rw [List.head?_eq_none_iff.1 hhead] at h1
    cases h1
  | some a =>
    obtain ⟨a, u⟩ := a
    obtain ⟨y, hy, h1, h2⟩ := (hH.mem a).1 (List.mem_of_mem_head? hhead)
    obtain ⟨x, rfl⟩ := L.surj y ((hT.inv.good.some_iff y hy).1 h1)
    refine .inr ⟨x, by rw [h2], fun x' => ?_⟩
    have h3 := head_le hH.heap hhead (hin x')
    rw [h2] at h3
    dsimp only at h3
    have h4 := hM x'
    by_contra h5
    have h6 := Nat.mul_le_mul_right (2 ^ (4 * E.h)) (Nat.succ_le_of_lt (not_le.1 h5))
    rw [Nat.succ_mul] at h6
    omega

/-! ## The output -/

theorem close_cast {s : Sim} {k : ℕ} (hT : Track X Y E approx P num rI (2 ^ E.lT) s k) (x : X.Pos) :
    (E.close s (num x) : ℝ) = 2 ^ (E.g + E.lT) * X.avgDisplay Y x := by
  have hcl := (hT.inv.good.clk _ ((L.lt x).trans_le L.gr.P_le)).last_le
  have h1 := hT.acc x
  have h2 : X.avgDisplay Y x = (∑ m ∈ Finset.range (2 ^ E.lT), X.ν Y m x) / 2 ^ E.lT := by
    have ht : X.ticks = 2 ^ E.lT := by exact_mod_cast L.ticks_eq
    have h3 := tick_mul_ticks L.valid
    have h4 := tick_pos X
    rw [CalcData.avgDisplay, CalcData.integral, ← h3, mul_div_mul_left _ _ h4.ne', ht]
    push_cast
    rfl
  rw [Net.close, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_sub hcl]
  unfold nuI at h1
  rw [h1, h2, pow_add]
  field_simp

omit L [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
/-- The sum over a list of neighbors as a sum over all positions. -/
theorem sum_list_co (l : List (ℕ × ℤ)) (hl : ∀ a ∈ l, a.1 < P) (f : ℕ → ℤ) :
    (l.map fun a => a.2 * f a.1).sum = ∑ w ∈ Finset.range P, co l w * f w := by
  induction l with
  | nil => simp [co]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
    simp only [co_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hl a List.mem_cons_self))]

omit L [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem total_modEq (s : Sim) (y : ℕ) (hl : ∀ a ∈ E.nbrs y, cut E.wd a.2 = a.2) :
    E.total s y ≡ E.close s y * 2 ^ (65 * E.h) - ((E.nbrs y).map fun a => a.2 * E.close s a.1).sum
      [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)] ∧ (E.total s y).bmod (2 ^ (E.md + 1)) = E.total s y := by
  unfold Net.total
  have key : ∀ (l : List (ℕ × ℤ)) (v w : ℤ), (∀ a ∈ l, cut E.wd a.2 = a.2) →
      v ≡ w [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)] → v.bmod (2 ^ (E.md + 1)) = v →
      l.foldl (fun x a => (x - cut E.wd a.2 * E.close s a.1).bmod (2 ^ (E.md + 1))) v ≡
        w - (l.map fun a => a.2 * E.close s a.1).sum [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)] ∧
      (l.foldl (fun x a => (x - cut E.wd a.2 * E.close s a.1).bmod (2 ^ (E.md + 1))) v).bmod
        (2 ^ (E.md + 1)) =
        l.foldl (fun x a => (x - cut E.wd a.2 * E.close s a.1).bmod (2 ^ (E.md + 1))) v := by
    intro l
    induction l with
    | nil => intro v w _ h h'; exact ⟨by simpa using h, h'⟩
    | cons a l ih =>
      intro v w ha h _
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ← sub_sub]
      refine ih _ _ (fun b hb => ha b (List.mem_cons_of_mem _ hb)) ?_ (Int.bmod_bmod ..)
      rw [ha a List.mem_cons_self]
      exact (bmod_modEq _ _).trans (h.sub_right _)
  exact key _ _ _ hl (bmod_modEq _ _) (Int.bmod_bmod ..)

/-- The entry of the output at an output position, in multiples of `ρ / H²`. -/
theorem entry_cast {s : Sim} {k : ℕ} (hT : Track X Y E approx P num rI (2 ^ E.lT) s k) (j : C) :
    (E.entry s (num (.inr (.inl j)), rI (num (.inr (.inl j)))) : ℝ) * (X.ρ / X.H ^ 2) = X.output Y j := by
  have hh := L.gr.num.h_ge
  have hg := g_le L.gr.num
  have hlh := L.gr.num.lh_le
  have hlT := L.gr.num.lT_le
  set x : X.Pos := .inr (.inl j)
  have hρ := rho_pos L.valid
  have hbar : ∀ y, |X.avgDisplay Y y| ≤ X.bigR := by
    intro y
    have h1 := abs_mean_le L.valid fun n => X.ν Y n y
    have h2 := mean_mono L.valid (f := fun n => |X.ν Y n y|) (g := fun _ => X.bigR) fun n =>
      abs_beta_le X _
    rw [mean_const L.valid] at h2
    exact h1.trans h2
  have hnb := L.gr.nbr _ (L.lt x)
  obtain ⟨h1, h2⟩ := total_modEq (E := E) s (num x) fun a ha =>
    cut_eq ((hnb a ha).2.trans (pow_lt_wd (by omega)))
  rw [sum_list_co (P := P) _ (fun a ha => (hnb a ha).1)] at h1
  -- the real value of the sum
  have hV : ((E.close s (num x) * 2 ^ (65 * E.h) -
      ∑ w ∈ Finset.range P, co (E.nbrs (num x)) w * E.close s w : ℤ) : ℝ) =
      2 ^ (E.g + 65 * E.h + E.lT) * (X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y) x := by
    rw [Link.sum_range L.inj L.lt L.surj]
    push_cast
    rw [close_cast L hT, Pi.add_apply, mulVec, dotProduct, mul_add, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · rw [pow_add, pow_add, pow_add]
      ring
    · refine Finset.sum_congr rfl fun w _ => ?_
      have h3 : X.skew w x = -X.skew x w := by
        rcases w with w | w
        · change X.A w (.inl j) = - -(X.A w (.inl j))
          rw [neg_neg]
        · change (0 : Matrix X.Cols X.Cols ℝ) w (.inl j) = -(0 : Matrix X.Cols X.Cols ℝ) (.inl j) w
          simp
      rw [L.co, close_cast L hT, h3, pow_add, pow_add, pow_add]
      ring
  have hb : |(X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y) x| ≤ 2 ^ (E.lh + 1) * X.bigR := by
    have h3 := abs_skew_le L.valid (by linarith [one_le_bigR X]) hbar x
    have h4 := abs_add_le (X.avgDisplay Y x) ((X.skew *ᵥ X.avgDisplay Y) x)
    have h5 := hbar x
    have h6 : 1 * X.bigR ≤ X.H * X.bigR :=
      mul_le_mul_of_nonneg_right (one_le_H L.valid) (by linarith [one_le_bigR X])
    rw [Pi.add_apply, pow_succ, ← L.H_eq]
    linarith
  have htot := eq_of_modEq h1 h2 (L.natAbs_lt hV hb (by unfold Net.md; omega))
  -- the rounding
  have hr1 := L.rI_lt (L.lt x)
  have hrn : ((rnd (E.g + 65 * E.h + E.lT - (E.q + 8)) (E.total s (num x)) +
      cut E.wd (rI (num x)) : ℤ) : ℝ) * X.ρ = X.nearest
        ((X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y + X.rtilde Y) x) := by
    have h3 : ((E.total s (num x) : ℤ) : ℝ) / 2 ^ (E.g + 65 * E.h + E.lT - (E.q + 8)) =
        (X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y) x / X.ρ := by
      rw [htot, hV, L.two_pow_eq (by have := q8_le_g E; omega)]
      exact mul_div_mul_left _ _ (by positivity)
    rw [rnd_eq_round (by have := q8_le_g E; omega), h3,
      cut_eq (hr1.trans (pow_lt_wd (by omega))), CalcData.nearest, Pi.add_apply _ (X.rtilde Y),
      ← L.r_eq x, add_div, mul_div_cancel_right₀ _ hρ.ne', round_add_intCast]
  have hsmall : (rnd (E.g + 65 * E.h + E.lT - (E.q + 8)) (E.total s (num x)) +
      cut E.wd (rI (num x))).natAbs < 2 ^ (300 * E.h) := by
    have h3 := abs_nearest_sub_le L.valid ((X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y + X.rtilde Y) x)
    have h4 := L.abs_first_le hbar x
    have hq := L.gr.num.q_le
    have h5 : ((rnd (E.g + 65 * E.h + E.lT - (E.q + 8)) (E.total s (num x)) +
      cut E.wd (rI (num x)) : ℤ) : ℝ) = 2 ^ (E.q + 8) * X.nearest
        ((X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y + X.rtilde Y) x) := by
      rw [← hrn, L.rho_eq]
      field_simp
    refine L.natAbs_lt (c := E.lh + 3) h5 ?_ (by omega)
    have h6 : X.ρ ≤ 1 := by
      rw [L.rho_eq]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h7 := abs_sub_abs_le_abs_sub (X.nearest
      ((X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y + X.rtilde Y) x))
        ((X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y + X.rtilde Y) x)
    have h8 : 1 * 1 ≤ X.H * X.bigR :=
      mul_le_mul (one_le_H L.valid) (one_le_bigR X) zero_le_one (by linarith [one_le_H L.valid])
    rw [pow_add, ← L.H_eq]
    linarith
  rw [Net.entry, cut_eq hsmall, ← mul_div_assoc, hrn]
  rfl

end CalcProgram

end MinCostFlowRandomizedNearLinear
