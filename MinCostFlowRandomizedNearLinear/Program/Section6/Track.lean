module

public import MinCostFlowRandomizedNearLinear.Program.Section6.Bridge
public import MinCostFlowRandomizedNearLinear.Program.Section6Parts

/-!
# Lemma 5.6(b): the algorithm follows the trajectory

`Track n s k` says that the state `s` of the algorithm agrees with the trajectory of Definition 6.14 at the
tick `n`, after `k` saves. Positions that must be saved at the tick `n` can still wait for it (`Pending`).
`track_advance` goes to the next tick if no save time is `n`, and `track_save` does one save.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

open Matrix CalcData.Estimates

variable {S ρ : Type*} {E : Net S ρ} {approx : ℕ × S × ρ × ℤ → ℤ} {R C : Type*} [Fintype R]
  [DecidableEq R] [Fintype C] [DecidableEq C] {X : CalcData R C} {Y : Rounding X} {P : ℕ}
  {num : X.Pos → ℕ} {rI : ℕ → ℤ}

/-! ## The trajectory -/

section Trajectory

variable (X Y)

theorem traj_mem (n : ℕ) (x : X.Pos) : (X.traj Y (n + 1)).mem x =
    (X.traj Y n).mem x + X.tick * X.rate Y (X.ν Y n) x := rfl

open Classical in
theorem traj_saved (n : ℕ) (x : X.Pos) : (X.traj Y (n + 1)).saved x =
    if X.MustSave (X.traj Y n) (n + 1) ((X.traj Y (n + 1)).mem x) x then (X.traj Y (n + 1)).mem x
      else (X.traj Y n).saved x := rfl

open Classical in
theorem traj_last (n : ℕ) (x : X.Pos) : (X.traj Y (n + 1)).last x =
    if X.MustSave (X.traj Y n) (n + 1) ((X.traj Y (n + 1)).mem x) x then n + 1
      else (X.traj Y n).last x := rfl

theorem traj_last_le (n : ℕ) (x : X.Pos) : (X.traj Y n).last x ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [traj_last]
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ n)

/-- After the saves of a tick, no position must be saved. -/
theorem not_must_traj (n : ℕ) (x : X.Pos) :
    ¬(1 / 256 ≤ |(X.traj Y n).mem x - (X.traj Y n).saved x| ∨
      1 / 256 ≤ ((n : ℝ) - (X.traj Y n).last x) * X.tick * (1 + |X.β ((X.traj Y n).saved x)|)) := by
  cases n with
  | zero =>
    change ¬(1 / 256 ≤ |(0 : ℝ) - 0| ∨ 1 / 256 ≤ (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * _ * _)
    norm_num
  | succ n =>
    rw [traj_saved, traj_last]
    split_ifs with h
    · rw [sub_self, sub_self, abs_zero]
      norm_num
    · exact fun h' => h (by simpa [CalcData.MustSave, CalcData.display] using h')

end Trajectory

/-- Position `x` must be saved at the tick `n`, and this save was not processed yet. -/
def Pending (X : CalcData R C) (Y : Rounding X) (E : Net S ρ) (num : X.Pos → ℕ) (n : ℕ) (s : Sim)
    (x : X.Pos) : Prop :=
  ∃ m, n = m + 1 ∧ X.MustSave (X.traj Y m) (m + 1) ((X.traj Y (m + 1)).mem x) x ∧
    ((E.look s (num x)).om : ℝ) = 2 ^ E.g * (X.traj Y m).saved x ∧
    (E.look s (num x)).last = (X.traj Y m).last x

/-- The saved value and the last save time of position `x` are those of the trajectory after the tick. -/
def Fresh (X : CalcData R C) (Y : Rounding X) (E : Net S ρ) (num : X.Pos → ℕ) (n : ℕ) (s : Sim)
    (x : X.Pos) : Prop :=
  ((E.look s (num x)).om : ℝ) = 2 ^ E.g * (X.traj Y n).saved x ∧
    (E.look s (num x)).last = (X.traj Y n).last x

open Classical in
/-- The state `s` agrees with the trajectory at the tick `n`, after `k` saves. -/
structure Track (X : CalcData R C) (Y : Rounding X) (E : Net S ρ) (approx : ℕ × S × ρ × ℤ → ℤ) (P : ℕ)
    (num : X.Pos → ℕ) (rI : ℕ → ℤ) (n : ℕ) (s : Sim) (k : ℕ) : Prop where
  inv : Inv E approx P rI n s
  bad : s.bad = false
  mem : ∀ x, (E.cur n (E.look s (num x)) : ℝ) = 2 ^ E.g * (X.traj Y n).mem x
  state : ∀ x, Fresh X Y E num n s x ∨ Pending X Y E num n s x
  acc : ∀ x, ((E.look s (num x)).acc : ℝ) + nuI E s (num x) * ((n : ℝ) - (E.look s (num x)).last) =
    2 ^ E.g * ∑ m ∈ Finset.range n, X.ν Y m x
  count : k + (Finset.univ.filter fun x => Pending X Y E num n s x).card = X.saves Y n

variable (L : Link X Y E approx P num rI)
include L

/-- The condition for a save in the record of `x`, for the values of the trajectory. -/
theorem Link.must_iff {r : Rec} {n m : ℕ} {x : X.Pos} {μ : ℝ} (hn : r.last ≤ n) {v : ℤ}
    (hv : (v : ℝ) = 2 ^ E.g * μ) (hom : (r.om : ℝ) = 2 ^ E.g * (X.traj Y m).saved x)
    (hlast : r.last = (X.traj Y m).last x) : mustI E v r.om r.last n ↔
    1 / 256 ≤ |μ - (X.traj Y m).saved x| ∨
      1 / 256 ≤ ((n : ℝ) - (X.traj Y m).last x) * X.tick * (1 + |X.β ((X.traj Y m).saved x)|) := by
  rw [L.mustI_iff L.gr.num hn hv hom, hlast]

/-- A position waits for its save exactly if its save time is now. -/
theorem fresh_or_pending {n k : ℕ} {s : Sim} (hT : Track X Y E approx P num rI n s k) (x : X.Pos) :
    (n < (E.look s (num x)).nxt → Fresh X Y E num n s x ∧ ¬Pending X Y E num n s x) ∧
    ((E.look s (num x)).nxt = n → Pending X Y E num n s x) := by
  have hx := (L.lt x).trans_le L.gr.P_le
  have hc := hT.inv.good.clk _ hx
  have hN := hT.inv.good.next _ hx (L.lt x)
  constructor
  · intro h
    have hnp : ¬Pending X Y E num n s x := by
      rintro ⟨m, rfl, h1, h2, h3⟩
      refine hN.not_must _ le_rfl h ((L.must_iff hc.last_le (hT.mem x) h2 h3).2 ?_)
      exact h1
    exact ⟨(hT.state x).resolve_right hnp, hnp⟩
  · intro h
    refine (hT.state x).resolve_left fun hf => ?_
    have h1 := hN.must
    rw [h] at h1
    exact not_must_traj X Y n x ((L.must_iff hc.last_le (hT.mem x) hf.1 hf.2).1 h1)

omit L in
/-- If all positions are up to date, then the displays are those of the trajectory. -/
theorem nu_eq {n : ℕ} {s : Sim} (hf : ∀ x, Fresh X Y E num n s x) : Link.nu X E num s = X.ν Y n := by
  funext x
  rw [Link.nu, (hf x).1, mul_div_cancel_left₀ _ (by positivity)]
  rfl

/-- The rates are at most `32 H² R` in magnitude. This needs no witness. -/
theorem abs_rate_le {ν : X.Pos → ℝ} (hν : ∀ x, |ν x| ≤ X.bigR) (x : X.Pos) :
    |X.rate Y ν x| ≤ 32 * X.H ^ 2 * X.bigR := by
  have hH := CalcData.Estimates.one_le_H L.valid
  have hR : 1 ≤ X.bigR := CalcData.Estimates.one_le_bigR X
  have hρ : X.ρ ≤ 1 := by
    rw [L.rho_eq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hρ0 : 0 < X.ρ := by rw [L.rho_eq]; positivity
  have hε : X.ε = 256 * X.ρ := by rw [CalcData.ρ]; ring
  have hε1 : X.ε ≤ 1 / 16 := L.valid.ε_range.2
  have h1 := L.abs_second_le hν x
  have hHR : X.H * X.bigR ≤ X.H ^ 2 * X.bigR :=
    mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left (by linarith) hH) (by linarith)
  have hone : 1 ≤ X.H ^ 2 * X.bigR := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) hR
  have h2 : |X.Wtilde Y ν x| ≤ 12 * (X.H ^ 2 * X.bigR) := by
    rcases x with (i | x) | c
    · have h3 := L.abs_first_le hν (.inl (.inl i))
      have h4 := L.abs_Utilde_le hν (.inl (.inl i))
      have h5 : (ν + X.skew *ᵥ ν + X.rtilde Y) (.inl (.inl i)) = X.H * X.arg ν i := by
        rw [CalcData.Estimates.H_mul_arg L.valid, CalcData.firstSum]
        simp [CalcData.rtilde, CalcData.rhat]
      rw [h5] at h3
      have h6 := abs_sub (X.H * X.arg ν i) (Y.u i (X.arg ν i))
      change |X.H * X.arg ν i - Y.u i (X.arg ν i)| ≤ _
      change |Y.u i (X.arg ν i)| ≤ _ at h4
      linarith
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      linarith
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      linarith
  have h3 := CalcData.Estimates.abs_nearest_sub_le L.valid
    ((X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x)
  have h4 := abs_sub ((X.skew *ᵥ X.Utilde Y ν + X.rtilde Y) x) (X.Wtilde Y ν x)
  have h5 := abs_sub_abs_le_abs_sub (X.nearest ((X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x))
    ((X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x)
  have h6 : |65 / 64 * X.ε * (SignType.sign (ν x) : ℝ)| ≤ 1 := by
    have h7 : |(SignType.sign (ν x) : ℝ)| ≤ 1 := by
      rcases lt_trichotomy (ν x) 0 with h | h | h
      · rw [sign_neg h]; simp
      · rw [h]; simp
      · rw [sign_pos h]; simp
    rw [abs_mul, abs_of_nonneg (by rw [hε]; positivity)]
    calc 65 / 64 * X.ε * |(SignType.sign (ν x) : ℝ)| ≤ 65 / 64 * X.ε * 1 :=
          mul_le_mul_of_nonneg_left h7 (by rw [hε]; positivity)
      _ ≤ 1 := by linarith
  have h7 := abs_sub (X.nearest ((X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x))
    (65 / 64 * X.ε * (SignType.sign (ν x) : ℝ))
  change |X.nearest _ - _| ≤ _
  rw [Pi.sub_apply] at h3 h5 h7 ⊢
  linarith

/-- The memories have `O(h)` bits also when there is no witness ("Size of numbers"). -/
theorem abs_mem_le {n : ℕ} (hn : n ≤ 2 ^ E.lT) (x : X.Pos) :
    |(X.traj Y n).mem x| ≤ 2 ^ (E.lT + 5 + 2 * E.lh) * X.bigR := by
  have h1 : ∀ n : ℕ, |(X.traj Y n).mem x| ≤ n * (32 * X.H ^ 2 * X.bigR) := by
    intro n
    induction n with
    | zero =>
      change |(0 : ℝ)| ≤ _
      simp
    | succ n ih =>
      rw [traj_mem]
      have h2 := abs_rate_le L (fun x => CalcData.Estimates.abs_beta_le X _) x (ν := X.ν Y n)
      have h3 : |X.tick| ≤ 1 := by
        rw [L.tick_eq, abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have h4 := abs_add_le ((X.traj Y n).mem x) (X.tick * X.rate Y (X.ν Y n) x)
      have h5 : |X.tick * X.rate Y (X.ν Y n) x| ≤ 1 * (32 * X.H ^ 2 * X.bigR) := by
        rw [abs_mul]
        exact mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
      push_cast
      linarith
  refine (h1 n).trans ?_
  have h2 : (0 : ℝ) ≤ X.bigR := zero_le_one.trans (CalcData.Estimates.one_le_bigR X)
  have h3 : (n : ℝ) ≤ 2 ^ E.lT := by exact_mod_cast hn
  calc (n : ℝ) * (32 * X.H ^ 2 * X.bigR) ≤ 2 ^ E.lT * (32 * X.H ^ 2 * X.bigR) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by rw [L.H_eq, pow_add, pow_add, pow_mul']; ring

/-- One more tick, if no save time is reached. -/
theorem track_advance {n k : ℕ} {s : Sim} (hT : Track X Y E approx P num rI n s k) (hn : n + 1 ≤ 2 ^ E.lT)
    (hnxt : ∀ x, n < (E.look s (num x)).nxt) : Track X Y E approx P num rI (n + 1) s k := by
  classical
  have hh := L.gr.num.h_ge
  have hf : ∀ x, Fresh X Y E num n s x := fun x => ((fresh_or_pending L hT x).1 (hnxt x)).1
  have hν := nu_eq hf
  have hrate : ∀ x, (E.rate (E.look s (num x)) : ℝ) * X.ρ = X.rate Y (X.ν Y n) x := fun x => by
    rw [L.rate_cast hT.inv x, hν]
  have hclk : ∀ x, Clk E n (E.look s (num x)) := fun x =>
    hT.inv.good.clk _ ((L.lt x).trans_le L.gr.P_le)
  -- the memories move with the rates of the trajectory
  have hmem : ∀ x, (E.cur (n + 1) (E.look s (num x)) : ℝ) = 2 ^ E.g * (X.traj Y (n + 1)).mem x := by
    intro x
    have h1 : E.cur (n + 1) (E.look s (num x)) = E.cur n (E.look s (num x)) +
        E.rate (E.look s (num x)) := by
      unfold Net.cur
      rw [Nat.succ_sub (hclk x).tm_le]
      push_cast
      ring
    rw [h1, traj_mem, ← hrate x, Int.cast_add, hT.mem x]
    linear_combination -(E.rate (E.look s (num x)) : ℝ) * L.unit_eq
  have hcur : ∀ x, (E.cur (n + 1) (E.look s (num x))).natAbs < 2 ^ E.wd := by
    intro x
    have hlh := L.gr.num.lh_le
    have hlT := L.gr.num.lT_le
    have hg := g_le L.gr.num
    exact L.natAbs_lt (hmem x) (abs_mem_le L hn x) (by unfold Net.wd; omega)
  have hpend : ∀ x, Pending X Y E num (n + 1) s x ↔
      X.MustSave (X.traj Y n) (n + 1) ((X.traj Y (n + 1)).mem x) x := by
    intro x
    constructor
    · rintro ⟨m, h1, h2, -⟩
      obtain rfl : n = m := by omega
      exact h2
    · intro h
      exact ⟨n, rfl, h, hf x⟩
  refine ⟨⟨⟨hT.inv.good.heap, hT.inv.good.some_iff, fun y hy => ?_, fun y hy hyP => ?_⟩,
    hT.inv.prop1, hT.inv.sum1, hT.inv.sum2⟩, hT.bad, hmem, fun x => ?_, fun x => ?_, ?_⟩
  · have h1 := hT.inv.good.clk y hy
    by_cases hyP : y < P
    · obtain ⟨x, rfl⟩ := L.surj y hyP
      exact ⟨h1.fit, h1.tm_le.trans (Nat.le_succ n), h1.last_le.trans (Nat.le_succ n), hcur x, h1.s1_mod,
        h1.s2_mod, h1.u_lt, h1.acc_le⟩
    · -- there is no record of `y`
      have h2 : keyedFind s.recs y = none := by
        have := (hT.inv.good.some_iff y hy).not.2 hyP
        simpa using this
      have h3 : E.look s y = rec0 := by
        unfold Net.look
        rw [pos_eq hy, h2]
        exact (clk_rec0 L.gr.num).fit.norm_eq
      rw [h3] at h1 ⊢
      refine ⟨h1.fit, Nat.zero_le _, Nat.zero_le _, ?_, h1.s1_mod, h1.s2_mod, h1.u_lt, h1.acc_le⟩
      have h4 : E.rate rec0 = 0 := by
        have h5 : betaI E.h E.g 0 = 0 := by simp [betaI]
        have h6 : (2 : ℤ) ^ (E.g + 130 * E.h - (E.q + 8) - 1) / 2 ^ (E.g + 130 * E.h - (E.q + 8)) = 0 :=
          Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by
            have := q8_le_g E
            omega))
        simp [Net.rate, rec0, h5, sgn, rnd, h6]
      rw [Net.cur, h4, zero_mul]
      exact Nat.two_pow_pos _
  · obtain ⟨x, rfl⟩ := L.surj y hyP
    have h1 := hT.inv.good.next _ hy hyP
    exact ⟨hnxt x, h1.must, fun n' h2 h3 => h1.not_must n' (by omega) h3⟩
  · by_cases h : X.MustSave (X.traj Y n) (n + 1) ((X.traj Y (n + 1)).mem x) x
    · exact .inr ((hpend x).2 h)
    · refine .inl ⟨?_, ?_⟩
      · rw [traj_saved, ite_eq_right h]
        exact (hf x).1
      · rw [traj_last, ite_eq_right h]
        exact (hf x).2
  · rw [Finset.sum_range_succ, mul_add, ← hT.acc x, ← hν, ← L.nuI_cast]
    push_cast
    ring
  · have h1 : (Finset.univ.filter fun x => Pending X Y E num n s x) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ => ((fresh_or_pending L hT x).1 (hnxt x)).2
    have h2 := hT.count
    rw [h1, Finset.card_empty, add_zero] at h2
    rw [h2, CalcData.saves, CalcData.saves, Finset.sum_range_succ]
    congr 1
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [hpend x]

/-- One save, at the time in the heap. The other positions wait for their saves as before. -/
theorem track_save {n k : ℕ} {s : Sim} (hT : Track X Y E approx P num rI n s k) (hn : n ≤ 2 ^ E.lT)
    {x : X.Pos} (hx : (E.look s (num x)).nxt = n) :
    Track X Y E approx P num rI n (E.save approx n s (num x)) (k + 1) ∧
      ∀ x', Pending X Y E num n (E.save approx n s (num x)) x' ↔ x' ≠ x ∧ Pending X Y E num n s x' := by
  classical
  obtain ⟨h1, h2, h3⟩ := hT.inv.save L.gr hn (L.lt x)
  have hp := (fresh_or_pending L hT x).2 hx
  obtain ⟨m, rfl, hm, hm2, hm3⟩ := id hp
  have hcl := (hT.inv.good.clk _ ((L.lt x).trans_le L.gr.P_le)).last_le
  -- the saved position
  have hfx : Fresh X Y E num (m + 1) (E.save approx (m + 1) s (num x)) x := by
    obtain ⟨-, k2, k3, -⟩ := h3 _ (L.lt x)
    rw [ite_eq_left rfl] at k2 k3
    refine ⟨?_, ?_⟩
    · rw [k2, hT.mem x, traj_saved, ite_eq_left hm]
    · rw [k3, traj_last, ite_eq_left hm]
  have hnx : ¬Pending X Y E num (m + 1) (E.save approx (m + 1) s (num x)) x := by
    rintro ⟨m', h4, -, -, h5⟩
    obtain rfl : m = m' := by omega
    have h6 := hfx.2
    rw [h5, traj_last, ite_eq_left hm] at h6
    have := traj_last_le X Y m x
    omega
  -- the other positions
  have hne : ∀ x', x' ≠ x → (E.look (E.save approx (m + 1) s (num x)) (num x')).om =
      (E.look s (num x')).om ∧ (E.look (E.save approx (m + 1) s (num x)) (num x')).last =
      (E.look s (num x')).last ∧ (E.look (E.save approx (m + 1) s (num x)) (num x')).acc =
      (E.look s (num x')).acc := by
    intro x' h
    obtain ⟨-, k2, k3, k4⟩ := h3 _ (L.lt x')
    have h' : num x' ≠ num x := fun h'' => h (L.inj h'')
    rw [ite_eq_right h'] at k2 k3 k4
    exact ⟨k2, k3, k4⟩
  have hpe : ∀ x', x' ≠ x → (Pending X Y E num (m + 1) (E.save approx (m + 1) s (num x)) x' ↔
      Pending X Y E num (m + 1) s x') := by
    intro x' h
    unfold Pending
    rw [(hne x' h).1, (hne x' h).2.1]
  refine ⟨⟨h1, h2.trans hT.bad, fun x' => ?_, fun x' => ?_, fun x' => ?_, ?_⟩, fun x' => ?_⟩
  · rw [(h3 _ (L.lt x')).1]
    exact hT.mem x'
  · by_cases h : x' = x
    · subst h
      exact .inl hfx
    · rw [hpe x' h]
      refine (hT.state x').imp_left fun h' => ?_
      unfold Fresh
      rw [(hne x' h).1, (hne x' h).2.1]
      exact h'
  · rw [← hT.acc x']
    by_cases h : x' = x
    · subst h
      obtain ⟨-, k2, k3, k4⟩ := h3 _ (L.lt x')
      rw [ite_eq_left rfl] at k3 k4
      rw [k3, k4, sub_self, mul_zero, add_zero]
      push_cast [Nat.cast_sub hcl]
      rfl
    · unfold nuI
      rw [(hne x' h).1, (hne x' h).2.1, (hne x' h).2.2]
  · rw [← hT.count]
    have h4 : (Finset.univ.filter fun x' => Pending X Y E num (m + 1) s x') =
        insert x (Finset.univ.filter fun x' =>
          Pending X Y E num (m + 1) (E.save approx (m + 1) s (num x)) x') := by
      ext x'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h : x' = x
      · subst h
        exact ⟨fun _ => .inl rfl, fun _ => hp⟩
      · rw [hpe x' h]
        simp [h]
    rw [h4, Finset.card_insert_of_notMem (by simp [hnx])]
    omega
  · by_cases h : x' = x
    · subst h
      simp [hnx]
    · rw [hpe x' h]
      simp [h]

end CalcProgram

end MinCostFlowRandomizedNearLinear
