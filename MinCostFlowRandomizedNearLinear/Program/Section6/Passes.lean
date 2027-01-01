module

public import MinCostFlowRandomizedNearLinear.Program.Section6.Loop

/-!
# Lemma 5.6(b): the main loop is the loop of Algorithm 4

`Fails` is the condition of line 8 of Algorithm 4 for the set `I` of all positions that are saved at one tick.
`loop_spec` says that the program reports failure in the loop exactly if line 8 does so at some tick before
`T`, and that it follows the trajectory to its end otherwise. It needs no witness. It also shows that the loop
has enough passes.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

open Matrix

variable {S ρ : Type*} {E : Net S ρ} {approx : ℕ × S × ρ × ℤ → ℤ} {R C : Type*} [Fintype R]
  [DecidableEq R] [Fintype C] [DecidableEq C] {X : CalcData R C} {Y : Rounding X} {P : ℕ}
  {num : X.Pos → ℕ} {rI : ℕ → ℤ}

/-! ## Line 8 of Algorithm 4 -/

/-- Position `x` is saved at the tick `m + 1`, so it is in the set `I` of this tick. -/
def Saved (X : CalcData R C) (Y : Rounding X) (m : ℕ) (x : X.Pos) : Prop :=
  X.MustSave (X.traj Y m) (m + 1) ((X.traj Y (m + 1)).mem x) x

/-- The position `x'` is `x` or a neighbor of `x` in `A`. -/
def Near (X : CalcData R C) (x x' : X.Pos) : Prop := x' = x ∨ X.skew x' x ≠ 0

/-- The position `x'` is within distance two of `x` in `A`. -/
def Near2 (X : CalcData R C) (x x' : X.Pos) : Prop := ∃ y, Near X x y ∧ Near X y x'

/-- Line 8 of Algorithm 4 reports failure at the tick `m + 1`: some positions are saved at this tick, and the
memory of a position within distance two of one of them exceeds `ℓ + 1` in magnitude, or more than
`2^24 H² D T` saves were made at the earlier ticks. -/
def Fails (X : CalcData R C) (Y : Rounding X) (m : ℕ) : Prop :=
  (∃ x x', Saved X Y m x ∧ Near2 X x x' ∧ X.ell + 1 < |(X.traj Y (m + 1)).mem x'|) ∨
    (∃ x, Saved X Y m x) ∧ 2 ^ 24 * X.H ^ 2 * X.D * X.T < X.saves Y m

/-- The loop of Algorithm 4 reports failure at a tick before `T`. -/
def LoopFails (X : CalcData R C) (Y : Rounding X) : Prop := ∃ m, m + 1 < X.ticks ∧ Fails X Y m

theorem saves_mono {n m : ℕ} (h : n ≤ m) : X.saves Y n ≤ X.saves Y m :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- If a witness exists, then the loop does not report failure (Corollary 6.17 and the bound on the number of
saves). -/
theorem not_loopFails (hX : X.IsValid) {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) : ¬LoopFails X Y := by
  rintro ⟨m, hm, ⟨x, x', -, -, h⟩ | ⟨-, h⟩⟩
  · have h1 := (norm_le_pi_norm (X.traj Y (m + 1)).mem x').trans
      ((CalcData.cor_6_17 hX Y hw).1 (m + 1) (by exact_mod_cast hm.le))
    rw [Real.norm_eq_abs] at h1
    exact absurd h (not_lt.2 h1)
  · have h1 : (X.saves Y m : ℝ) ≤ X.saves Y X.ticks := by
      exact_mod_cast saves_mono (by omega)
    exact absurd h (not_lt.2 (h1.trans (saves_le hX Y hw)))

variable (L : Link X Y E approx P num rI)
include L

/-! ## The test of the memories -/

theorem big_iff {n k : ℕ} {s : Sim} (hT : Track X Y E approx P num rI n s k) (x : X.Pos) :
    E.big n s (num x) = true ↔ X.ell + 1 < |(X.traj Y n).mem x| := by
  have h1 : (((256 * E.h + 1) * 2 ^ E.g : ℕ) : ℝ) = 2 ^ E.g * (X.ell + 1) := by
    rw [CalcData.ell, L.h_eq]
    push_cast
    ring
  have h2 : (((E.cur n (E.look s (num x))).natAbs : ℕ) : ℝ) = 2 ^ E.g * |(X.traj Y n).mem x| := by
    rw [Nat.cast_natAbs, Int.cast_abs, hT.mem x, abs_mul, abs_of_pos (by positivity)]
  rw [Net.big, decide_eq_true_eq, ← Nat.cast_lt (α := ℝ), h1, h2]
  exact mul_lt_mul_iff_right₀ (by positivity)

/-- A search in the list of neighbors. -/
theorem near_iff (x : X.Pos) (p : ℕ → Bool) :
    (E.nbrs (num x)).foldl (fun b a => if b then true else p a.1) (p (num x)) = true ↔
      ∃ y, Near X x y ∧ p (num y) = true := by
  rw [foldl_or, Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · exact ⟨x, .inl rfl, h⟩
    · obtain ⟨y, hy⟩ := L.surj _ (L.gr.nbr _ (L.lt x) a ha).1
      exact ⟨y, .inr ((L.nbr_iff x y).1 ⟨a, ha, hy.symm⟩), by rw [hy]; exact h⟩
  · rintro ⟨y, rfl | hy, h⟩
    · exact .inl h
    · obtain ⟨a, ha, h1⟩ := (L.nbr_iff x y).2 hy
      exact .inr ⟨a, ha, by rw [h1]; exact h⟩

theorem bigNear2_iff {n k : ℕ} {s : Sim} (hT : Track X Y E approx P num rI n s k) (x : X.Pos) :
    E.bigNear2 n s (num x) = true ↔ ∃ x', Near2 X x x' ∧ X.ell + 1 < |(X.traj Y n).mem x'| := by
  rw [Net.bigNear2, near_iff L x (E.bigNear n s)]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨x', hx', h'⟩ := (near_iff L y (E.big n s)).1 h
    exact ⟨x', ⟨y, hy, hx'⟩, (big_iff L hT x').1 h'⟩
  · rintro ⟨x', ⟨y, hy, hx'⟩, h⟩
    exact ⟨y, hy, (near_iff L y (E.big n s)).2 ⟨x', hx', (big_iff L hT x').2 h⟩⟩

/-! ## The passes -/

theorem card_pos_le : Fintype.card X.Pos ≤ P := by
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ L.inj, ← Finset.card_range P]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  exact Finset.mem_range.2 (L.lt x)

omit L in
/-- The state of the loop before a pass, if there was no failure. The set `I` of the time `c.now` may be only
partly saved. The tests of line 8 were made for all earlier times and for the saved positions of this time. -/
structure Running (X : CalcData R C) (Y : Rounding X) (E : Net S ρ) (approx : ℕ × S × ρ × ℤ → ℤ) (P : ℕ)
    (num : X.Pos → ℕ) (rI : ℕ → ℤ) (B : ℕ) (c : LoopState) : Prop where
  track : Track X Y E approx P num rI c.now c.sim c.cnt
  le : c.now ≤ 2 ^ E.lT
  few : ∀ m x, m + 1 ≤ c.now → Saved X Y m x → X.saves Y m ≤ B
  small : ∀ m x, m + 1 ≤ c.now → Saved X Y m x → ¬(m + 1 = c.now ∧ Pending X Y E num c.now c.sim x) →
    ∀ x', Near2 X x x' → |(X.traj Y (m + 1)).mem x'| ≤ X.ell + 1
  cnt_le : c.cnt ≤ B + P

theorem running_start (B : ℕ) : Running X Y E approx P num rI B
    ⟨E.start approx ((List.range P).map fun y => (y, rI y)), 0, 0⟩ :=
  ⟨track_start L, Nat.zero_le _, fun _ _ h => absurd h (Nat.not_succ_le_zero _),
    fun _ _ h => absurd h (Nat.not_succ_le_zero _), Nat.zero_le _⟩

/-- Up to the least save time nothing is saved, and the tests of line 8 are complete for all earlier times. -/
theorem Running.quiet {B : ℕ} {c : LoopState} (hc : Running X Y E approx P num rI B c) {t : ℕ}
    (ht : t ≤ 2 ^ E.lT) (hnxt : ∀ x, t ≤ (E.look c.sim (num x)).nxt) :
    (∀ m x, m + 1 < t → Saved X Y m x → X.saves Y m ≤ B ∧
      ∀ x', Near2 X x x' → |(X.traj Y (m + 1)).mem x'| ≤ X.ell + 1) ∧
    ∀ m, t = m + 1 → c.now < t → X.saves Y m = c.cnt ∧
      ∀ x, Saved X Y m x → Pending X Y E num t c.sim x := by
  classical
  have hstep : ∀ m, c.now ≤ m → m < t → X.saves Y m = c.cnt ∧
      ∀ x, Saved X Y m x → Pending X Y E num (m + 1) c.sim x := by
    intro m h1 h2
    have hT := track_advance_to L hc.track h1 (h2.le.trans ht) fun x => h2.le.trans (hnxt x)
    have h3 := fun x => (fresh_or_pending L hT x).1 (h2.trans_le (hnxt x))
    refine ⟨?_, fun x hx => ⟨m, rfl, hx, (h3 x).1⟩⟩
    have h4 := hT.count
    rw [Finset.filter_eq_empty_iff.2 fun x _ => (h3 x).2, Finset.card_empty, Nat.add_zero] at h4
    exact h4.symm
  refine ⟨fun m x hm hx => ?_, fun m hm h => hstep m (by omega) (by omega) |>.imp id fun h' x hx => by
    rw [hm]; exact h' x hx⟩
  by_cases h1 : m + 1 ≤ c.now
  · refine ⟨hc.few m x h1 hx, hc.small m x h1 hx ?_⟩
    rintro ⟨h2, h3⟩
    exact ((fresh_or_pending L hc.track x).1 (by have := hnxt x; omega)).2 h3
  · -- no position is saved between the last save and the time `t`
    have h2 := (hstep m (by omega) (by omega)).2 x hx
    have hT := track_advance_to L hc.track (t := m + 1) (by omega) (hm.le.trans ht) fun x =>
      hm.le.trans (hnxt x)
    exact absurd h2 ((fresh_or_pending L hT x).1 (hm.trans_le (hnxt x))).2

/-- **One pass.** It reports failure, and then line 8 of Algorithm 4 does so, or the loop is finished without a
failure, or the pass makes one save. -/
theorem step_spec {B : ℕ} (hB : (B : ℝ) = 2 ^ 24 * X.H ^ 2 * X.D * X.T) (hBP : B + P < 2 ^ E.wd)
    {c : LoopState} (hc : Running X Y E approx P num rI B c) :
    ((E.step approx B c).sim.bad = true ∧ LoopFails X Y) ∨
    (E.finished c.sim = true ∧ E.step approx B c = c ∧ ¬LoopFails X Y ∧
      Track X Y E approx P num rI (2 ^ E.lT) c.sim c.cnt) ∨
    (Running X Y E approx P num rI B (E.step approx B c) ∧ (E.step approx B c).cnt = c.cnt + 1) := by
  classical
  have hM : 0 < 2 ^ (4 * E.h) := Nat.two_pow_pos _
  have hticks : X.ticks = 2 ^ E.lT := by exact_mod_cast L.ticks_eq
  have hT := hc.track
  -- the loop is finished
  have hend : (∀ x, 2 ^ E.lT ≤ (E.look c.sim (num x)).nxt) → ¬LoopFails X Y ∧
      Track X Y E approx P num rI (2 ^ E.lT) c.sim c.cnt := by
    intro h
    refine ⟨?_, track_advance_to L hT hc.le le_rfl h⟩
    have hq := (hc.quiet L le_rfl h).1
    rw [LoopFails, hticks]
    rintro ⟨m, hm, ⟨x, x', h1, h2, h3⟩ | ⟨⟨x, h1⟩, h2⟩⟩
    · exact absurd h3 (not_lt.2 ((hq m x hm h1).2 x' h2))
    · rw [← hB, Nat.cast_lt] at h2
      exact absurd h2 (not_lt.2 (hq m x hm h1).1)
  rcases head_spec L hT with ⟨hem, h1⟩ | ⟨x, h1, h2⟩
  · obtain ⟨h3, h4⟩ := hend fun x => isEmptyElim x
    exact .inr (.inl ⟨by simp [Net.finished, h1, hT.bad], by simp [Net.step, h1], h3, h4⟩)
  have hx := (L.lt x).trans_le L.gr.P_le
  set t := (E.look c.sim (num x)).nxt with htdef
  have hdiv : (t * 2 ^ (4 * E.h) + num x) / 2 ^ (4 * E.h) = t := by
    rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hx, Nat.add_zero]
  have hmod : (t * 2 ^ (4 * E.h) + num x) % 2 ^ (4 * E.h) = num x := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have hstep : E.step approx B c = if decide (t < 2 ^ E.lT) && !c.sim.bad then
      E.visit approx B c t (num x) else c := by
    rw [Net.step, h1]
    dsimp only [Option.elim]
    rw [hdiv, hmod]
  by_cases ht : t < 2 ^ E.lT
  swap
  · obtain ⟨h3, h4⟩ := hend fun x' => (not_lt.1 ht).trans (h2 x')
    refine .inr (.inl ⟨?_, by rw [hstep, ite_eq_right (by simp [ht])], h3, h4⟩)
    simp only [Net.finished, h1, hT.bad, Option.elim, hdiv, ht]
    rfl
  rw [ite_eq_left (by simp [ht, hT.bad])] at hstep
  have hle : c.now ≤ t := (hT.inv.good.next _ hx (L.lt x)).le
  have hT' := track_advance_to L hT hle ht.le h2
  obtain ⟨hq1, hq2⟩ := hc.quiet L ht.le h2
  have hpx := (fresh_or_pending L hT' x).2 rfl
  obtain ⟨m, hm, hsx, -⟩ := id hpx
  have hsx : Saved X Y m x := hsx
  have hmt : m + 1 < X.ticks := by rw [hticks, ← hm]; exact ht
  by_cases h3 : (E.bigNear2 t c.sim (num x) || (decide (c.now < t) && decide (B < c.cnt))) = true
  · refine .inl ⟨by rw [hstep, Net.visit, ite_eq_left h3], m, hmt, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
    rcases h3 with h3 | ⟨h3, h4⟩
    · obtain ⟨x', h4, h5⟩ := (bigNear2_iff L hT' x).1 h3
      rw [hm] at h5
      exact .inl ⟨x, x', hsx, h4, h5⟩
    · refine .inr ⟨⟨x, hsx⟩, ?_⟩
      rw [← hB, (hq2 m hm h3).1]
      exact_mod_cast h4
  · rw [Net.visit, ite_eq_right h3] at hstep
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, not_lt] at h3
    obtain ⟨h3, h4⟩ := h3
    rw [cutN_eq (hc.cnt_le.trans_lt hBP)] at hstep
    obtain ⟨hT2, hpend⟩ := track_save L hT' ht.le (x := x) rfl
    have hfew : X.saves Y m ≤ B := by
      rcases hle.lt_or_eq with h5 | h5
      · rw [(hq2 m hm h5).1]
        exact h4 h5
      · exact hc.few m x (by omega) hsx
    rw [hstep]
    refine .inr (.inr ⟨⟨hT2, ht.le, fun m' x1 h5 h6 => ?_, fun m' x1 h5 h6 h7 => ?_, ?_⟩, rfl⟩)
    · rcases Nat.lt_or_ge (m' + 1) t with h8 | h8
      · exact (hq1 m' x1 h8 h6).1
      · obtain rfl : m' = m := by dsimp only at h5; omega
        exact hfew
    · rcases Nat.lt_or_ge (m' + 1) t with h8 | h8
      · exact (hq1 m' x1 h8 h6).2
      · obtain rfl : m' = m := by dsimp only at h5; omega
        dsimp only at h7
        rw [hpend x1] at h7
        by_cases h9 : x1 = x
        · subst h9
          intro x' h10
          by_contra h11
          refine h3 ((bigNear2_iff L hT' x1).2 ⟨x', h10, ?_⟩)
          rw [hm]
          exact not_le.1 h11
        · have h10 : ¬Pending X Y E num t c.sim x1 := fun h => h7 ⟨hm.symm, h9, h⟩
          rcases hle.lt_or_eq with h11 | h11
          · exact absurd ((hq2 m' hm h11).2 x1 h6) h10
          · refine hc.small m' x1 (by omega) h6 ?_
            rintro ⟨-, h12⟩
            rw [h11] at h12
            exact h10 h12
    · have h5 := hT2.count
      have h6 : X.saves Y t ≤ X.saves Y m + Fintype.card X.Pos := by
        rw [hm, CalcData.saves, CalcData.saves, Finset.sum_range_succ]
        exact Nat.add_le_add_left (Finset.card_le_univ _) _
      have h7 := card_pos_le L
      dsimp only
      omega

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] L in
/-- After a failure nothing changes. -/
theorem step_bad {B : ℕ} {c : LoopState} (h : c.sim.bad = true) : E.step approx B c = c := by
  unfold Net.step
  cases c.sim.heap.head? with
  | none => rfl
  | some a => simp [h]

/-- **The main loop.** After `B + P + 1` passes, either line 8 of Algorithm 4 reports failure at a tick before
`T`, and the program reports failure, or line 8 never reports failure, and the state agrees with the trajectory
at the time `T`. So the program fails in the same cases as the box, and the loop has enough passes: before the
last time there are at most `B` saves, and at the last time at most one save for each of the `P` positions. -/
theorem loop_spec {B : ℕ} (hB : (B : ℝ) = 2 ^ 24 * X.H ^ 2 * X.D * X.T) (hBP : B + P < 2 ^ E.wd) :
    let c := (E.step approx B)^[B + P + 1] ⟨E.start approx ((List.range P).map fun y => (y, rI y)), 0, 0⟩
    (E.finished c.sim = false ∧ LoopFails X Y) ∨
      (E.finished c.sim = true ∧ ¬LoopFails X Y ∧ ∃ k, Track X Y E approx P num rI (2 ^ E.lT) c.sim k) := by
  have key : ∀ j,
      let c := (E.step approx B)^[j] ⟨E.start approx ((List.range P).map fun y => (y, rI y)), 0, 0⟩
      (c.sim.bad = true ∧ LoopFails X Y) ∨
      (E.finished c.sim = true ∧ E.step approx B c = c ∧ ¬LoopFails X Y ∧
        ∃ k, Track X Y E approx P num rI (2 ^ E.lT) c.sim k) ∨
      (Running X Y E approx P num rI B c ∧ c.cnt = j) := by
    intro j
    induction j with
    | zero => exact .inr (.inr ⟨running_start L B, rfl⟩)
    | succ j ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [step_bad h1]
        exact .inl ⟨h1, h2⟩
      · rw [h2]
        exact .inr (.inl ⟨h1, h2, h3⟩)
      · rcases step_spec L hB hBP h1 with h3 | ⟨h3, h4, h5, h6⟩ | ⟨h3, h4⟩
        · exact .inl h3
        · rw [h4]
          exact .inr (.inl ⟨h3, h4, h5, _, h6⟩)
        · exact .inr (.inr ⟨h3, h4.trans (by rw [h2])⟩)
  dsimp only
  rcases key (B + P + 1) with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨?_, h2⟩
    rw [Net.finished, h1]
    rfl
  · exact .inr ⟨h1, h2⟩
  · have := h1.cnt_le
    omega

end CalcProgram

end MinCostFlowRandomizedNearLinear
