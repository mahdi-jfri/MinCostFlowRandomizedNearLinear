module

public import MinCostFlowRandomizedNearLinear.Program.Section6.Algorithm

/-!
# Lemma 5.6(b): one record between two saves

`mustI` is the condition for a save in integers. `next_spec` says that `Net.next` is the first time from now
on at which it holds, if the rate stays constant. `Clk` collects what is true for every record at the time
`n`, and `clk_upd` says that every operation keeps it.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ : Type*} (E : Net S ρ)

/-- The condition for a save, for the memory `m`, the saved value `om`, the last save time `last` and the
time `n`. -/
def mustI (m om : ℤ) (last n : ℕ) : Prop :=
  2 ^ (E.g - 8) ≤ (m - om).natAbs ∨
    2 ^ (E.g + (1024 * E.h - 8)) ≤ (n - last) * (2 ^ E.g + (betaI E.h E.g om).natAbs)

theorem ceilDiv_le {a b n : ℕ} (hb : 0 < b) : ceilDiv a b ≤ n ↔ a ≤ n * b := by
  unfold ceilDiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  omega

theorem ceilDiv_le_self {a b : ℕ} (hb : 0 < b) : ceilDiv a b ≤ a :=
  (ceilDiv_le hb).2 (Nat.le_mul_of_pos_right _ hb)

theorem slow_iff {r : Rec} {n : ℕ} (hn : r.last ≤ n) : E.slowTime r ≤ n ↔
    2 ^ (E.g + (1024 * E.h - 8)) ≤ (n - r.last) * (2 ^ E.g + (betaI E.h E.g r.om).natAbs) := by
  have hb : 0 < 2 ^ E.g + (betaI E.h E.g r.om).natAbs := Nat.add_pos_left (Nat.two_pow_pos _) _
  rw [← ceilDiv_le hb]
  unfold Net.slowTime
  omega

/-- The time at which `|x + k d|` reaches `θ`. -/
theorem fast_iff {x k : ℤ} {θ d : ℕ} (hx : x.natAbs < θ) (hk : k ≠ 0) :
    ceilDiv (if 0 < k then (θ : ℤ) - x else θ + x).natAbs k.natAbs ≤ d ↔ θ ≤ (x + k * d).natAbs := by
  have h1 : 0 < k.natAbs := Int.natAbs_pos.2 hk
  rw [ceilDiv_le h1]
  have h2 : ((d * k.natAbs : ℕ) : ℤ) = |k * d| := by
    rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs]
    push_cast
    ring
  split_ifs with h
  · have h3 : 0 ≤ k * d := mul_nonneg h.le (Int.natCast_nonneg _)
    rw [abs_of_nonneg h3] at h2
    generalize k * (d : ℤ) = p at *
    generalize d * k.natAbs = p' at *
    omega
  · have h3 : k * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Int.natCast_nonneg _)
    rw [abs_of_nonpos h3] at h2
    generalize k * (d : ℤ) = p at *
    generalize d * k.natAbs = p' at *
    omega

theorem cur_self {n : ℕ} {r : Rec} (h : r.tm = n) : E.cur n r = r.mem := by
  simp [Net.cur, h]

/-- `Net.next` is the first time at which the position must be saved. -/
theorem next_spec {n : ℕ} {r : Rec} (htm : r.tm = n) (hlast : r.last ≤ n) :
    n ≤ E.next n r ∧ E.next n r ≤ max n (E.slowTime r) ∧
      mustI E (E.cur (E.next n r) r) r.om r.last (E.next n r) ∧
      ∀ n', n ≤ n' → n' < E.next n r → ¬mustI E (E.cur n' r) r.om r.last n' := by
  have hcast : ((2 : ℤ) ^ (E.g - 8)) = ((2 ^ (E.g - 8) : ℕ) : ℤ) := by push_cast; rfl
  unfold Net.next
  rw [hcast]
  by_cases h0 : (r.mem - r.om).natAbs < 2 ^ (E.g - 8)
  · rw [ite_eq_left h0]
    -- the condition on the memory at a later time
    have hc : ∀ n', n ≤ n' → E.cur n' r - r.om = (r.mem - r.om) + E.rate r * ((n' - n : ℕ) : ℤ) := by
      intro n' _
      rw [Net.cur, htm]
      ring
    have hs : ∀ n', n ≤ n' → (E.slowTime r ≤ n' ↔ _) := fun n' hn' => slow_iff E (hlast.trans hn')
    by_cases hk : (E.rate r).natAbs < 1
    · rw [ite_eq_left hk]
      have hk0 : E.rate r = 0 := by omega
      have hm : ∀ n', n ≤ n' → (mustI E (E.cur n' r) r.om r.last n' ↔ E.slowTime r ≤ n') := by
        intro n' hn'
        rw [hs n' hn', mustI, hc n' hn', hk0, zero_mul, add_zero]
        exact or_iff_right (not_le.2 h0)
      refine ⟨le_max_left _ _, le_rfl, (hm _ (le_max_left _ _)).2 (le_max_right _ _),
        fun n' h1 h2 h3 => ?_⟩
      have := (hm n' h1).1 h3
      omega
    · rw [ite_eq_right hk]
      have hk0 : E.rate r ≠ 0 := by omega
      set c := ceilDiv (if 0 < E.rate r then ((2 ^ (E.g - 8) : ℕ) : ℤ) - (r.mem - r.om)
        else ((2 ^ (E.g - 8) : ℕ) : ℤ) + (r.mem - r.om)).natAbs (E.rate r).natAbs with hcdef
      have hm : ∀ n', n ≤ n' → (mustI E (E.cur n' r) r.om r.last n' ↔
          n + c ≤ n' ∨ E.slowTime r ≤ n') := by
        intro n' hn'
        rw [hs n' hn', mustI, hc n' hn', ← fast_iff h0 hk0, ← hcdef]
        refine or_congr ?_ Iff.rfl
        omega
      refine ⟨by omega, by omega, (hm _ (by omega)).2 ?_, fun n' h1 h2 h3 => ?_⟩
      · rcases le_total (max n (E.slowTime r)) (n + c) with h | h
        · rw [min_eq_left h]
          exact .inr (le_max_right _ _)
        · rw [min_eq_right h]
          exact .inl le_rfl
      · have := (hm n' h1).1 h3
        omega
  · rw [ite_eq_right h0]
    refine ⟨le_rfl, le_max_left _ _, .inl ?_, fun n' h1 h2 => absurd h1 (not_le.2 h2)⟩
    rw [cur_self E htm]
    exact not_lt.1 h0

/-! ## Sizes -/

/-- `|β| ≤ R`. -/
theorem natAbs_betaI_le (h g : ℕ) (w : ℤ) : (betaI h g w).natAbs ≤ 2 ^ (256 * h + g) := by
  unfold betaI
  dsimp only
  split_ifs
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact min_le_left _ _
  · rw [Int.natAbs_natCast]
    exact min_le_left _ _

/-- Bounds on the parameters. -/
structure NetNum (E : Net S ρ) : Prop where
  h_ge : 128 ≤ E.h
  q_le : E.q ≤ 4 * E.h
  lh_le : E.lh ≤ E.h
  lT_le : E.lT ≤ 1100 * E.h

/-- All numbers of a record are one word. -/
structure Fit (r : Rec) : Prop where
  mem : r.mem.natAbs < 2 ^ E.wd
  tm : r.tm < 2 ^ E.wd
  om : r.om.natAbs < 2 ^ E.wd
  last : r.last < 2 ^ E.wd
  s1 : r.s1.natAbs < 2 ^ E.wd
  u : r.u.natAbs < 2 ^ E.wd
  s2 : r.s2.natAbs < 2 ^ E.wd
  acc : r.acc.natAbs < 2 ^ E.wd
  nxt : r.nxt < 2 ^ E.wd

variable {E}

theorem Fit.norm_eq {r : Rec} (h : Fit E r) : E.norm r = r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  unfold Net.norm
  rw [cut_eq h1, cutN_eq h2, cut_eq h3, cutN_eq h4, cut_eq h5, cut_eq h6, cut_eq h7, cut_eq h8, cutN_eq h9]

/-- What holds for every record at the time `n`. -/
structure Clk (E : Net S ρ) (n : ℕ) (r : Rec) : Prop where
  fit : Fit E r
  tm_le : r.tm ≤ n
  last_le : r.last ≤ n
  cur_lt : (E.cur n r).natAbs < 2 ^ E.wd
  s1_mod : r.s1.bmod (2 ^ (E.md + 1)) = r.s1
  s2_mod : r.s2.bmod (2 ^ (E.md + 1)) = r.s2
  u_lt : r.u.natAbs < 2 ^ (3001 * E.h)
  acc_le : r.acc.natAbs ≤ 2 ^ (256 * E.h + E.g) * r.last

/-- The save time in the record is the first one from `n` on. -/
structure ClkNext (E : Net S ρ) (n : ℕ) (r : Rec) : Prop where
  le : n ≤ r.nxt
  must : mustI E (E.cur r.nxt r) r.om r.last r.nxt
  not_must : ∀ n', n ≤ n' → n' < r.nxt → ¬mustI E (E.cur n' r) r.om r.last n'

theorem pow_lt_wd {a : ℕ} (h : a < 4000 * E.h) : 2 ^ a < 2 ^ E.wd :=
  Nat.pow_lt_pow_right (by norm_num) h

theorem rnd_natAbs_le (e : ℕ) (z : ℤ) : (rnd e z).natAbs ≤ z.natAbs + 1 := by
  unfold rnd
  have h1 : (0 : ℤ) < 2 ^ e := by positivity
  have h2 : (2 : ℤ) ^ (e - 1) ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h0 : (0 : ℤ) < 2 ^ (e - 1) := by positivity
  have h3 := Int.ediv_mul_le (z + 2 ^ (e - 1)) h1.ne'
  have h4 := Int.lt_ediv_add_one_mul_self (z + 2 ^ (e - 1)) h1
  generalize (z + 2 ^ (e - 1)) / 2 ^ e = d at *
  generalize (2 : ℤ) ^ (e - 1) = b at *
  generalize (2 : ℤ) ^ e = a at *
  have h5 : d ≤ z.natAbs + 1 := by
    by_contra h
    push Not at h
    have : (z.natAbs + 2 : ℤ) * a ≤ d * a := mul_le_mul_of_nonneg_right (by omega) h1.le
    have : (z.natAbs : ℤ) ≤ z.natAbs * a := le_mul_of_one_le_right (by positivity) h1
    have : (z.natAbs + 2 : ℤ) * a = z.natAbs * a + 2 * a := by ring
    omega
  have h6 : -(z.natAbs + 1 : ℤ) ≤ d := by
    by_contra h
    push Not at h
    have : (d + 1) * a ≤ (-(z.natAbs + 1 : ℤ)) * a := mul_le_mul_of_nonneg_right (by omega) h1.le
    have : (z.natAbs : ℤ) ≤ z.natAbs * a := le_mul_of_one_le_right (by positivity) h1
    have : (-(z.natAbs + 1 : ℤ)) * a = -(z.natAbs * a) - a := by ring
    omega
  omega

theorem g_le (hE : NetNum E) : E.g ≤ 1029 * E.h := by
  have := hE.h_ge
  have := hE.q_le
  unfold Net.g gr
  omega

variable {approx : ℕ × S × ρ × ℤ → ℤ}

/-- A proposal has at most `3001 h` digits. -/
theorem uOf_lt (hE : NetNum E) (y : ℕ) {s1 : ℤ} (hs : s1.natAbs < 2 ^ (E.md + 1)) :
    (E.uOf approx y s1).natAbs < 2 ^ (3001 * E.h) := by
  have h0 := hE.h_ge
  unfold Net.uOf Net.uFin
  cases E.uRaw approx y (E.arg s1) with
  | none => exact hs.trans_le (Nat.pow_le_pow_right (by norm_num) (by unfold Net.md; omega))
  | some t =>
    have h1 := rnd_natAbs_le (8 * E.h - (E.q + 8) - E.lh) (cut (320 * E.h) t)
    have h2 := natAbs_cut_lt (320 * E.h) t
    have h3 := g_le hE
    dsimp only [Option.elim]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    calc _ ≤ 2 ^ (320 * E.h) * 2 ^ (E.g + 65 * E.h - (E.q + 8)) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (320 * E.h + (E.g + 65 * E.h - (E.q + 8))) := (pow_add _ _ _).symm
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- A balanced remainder is less than the modulus. -/
theorem natAbs_bmod_lt' (z : ℤ) (k : ℕ) : (z.bmod (2 ^ (k + 1))).natAbs < 2 ^ (k + 1) := by
  have h := Nat.two_pow_pos (k + 1)
  have h1 := Int.bmod_lt (x := z) h
  have h2 := Int.le_bmod (x := z) h
  generalize z.bmod (2 ^ (k + 1)) = b at *
  generalize 2 ^ (k + 1) = m at *
  omega

/-- Every operation keeps `Clk`, does not change the memory at the time `n`, and computes the right save
time. -/
theorem clk_upd (hE : NetNum E) {n : ℕ} {r : Rec} (hr : Clk E n r) (hn : n ≤ 2 ^ E.lT) (y : ℕ) (d1 d2 : ℤ)
    (m1 sv : Bool) :
    let r' := E.upd approx n y d1 d2 m1 sv r
    E.norm r' = r' ∧ Clk E n r' ∧ ClkNext E n r' ∧ E.cur n r' = E.cur n r ∧
      r'.om = (if sv then E.cur n r else r.om) ∧ r'.last = (if sv then n else r.last) ∧
      r'.s1 = (r.s1 + cut E.wd d1).bmod (2 ^ (E.md + 1)) ∧
      r'.u = (if m1 then E.uOf approx y r'.s1 else r.u) ∧
      r'.s2 = (r.s2 + cut E.wd d2).bmod (2 ^ (E.md + 1)) ∧
      r'.acc = (if sv then r.acc + betaI E.h E.g r.om * ((n - r.last : ℕ) : ℤ) else r.acc) := by
  have h0 := hE.h_ge
  have hg := g_le hE
  have hlT := hE.lT_le
  have hm : E.md + 1 < 4000 * E.h := by unfold Net.md; omega
  have hn' : n < 2 ^ E.wd := hn.trans_lt (pow_lt_wd (by omega))
  have hs1 := natAbs_bmod_lt' (r.s1 + cut E.wd d1) E.md
  have hu1 := uOf_lt (approx := approx) hE y hs1
  have hu2 : (E.uOf approx y ((r.s1 + cut E.wd d1).bmod (2 ^ (E.md + 1)))).natAbs < 2 ^ E.wd :=
    hu1.trans (pow_lt_wd (by omega))
  intro r'
  have e1 : r'.mem = E.cur n r := rfl
  have e2 : r'.tm = n := rfl
  have e3 : r'.om = if sv then E.cur n r else r.om := rfl
  have e4 : r'.last = if sv then n else r.last := rfl
  have e5 : r'.s1 = (r.s1 + cut E.wd d1).bmod (2 ^ (E.md + 1)) := rfl
  have e6 : r'.u = if m1 then E.uOf approx y r'.s1 else r.u := by
    rw [e5, ← cut_eq hu2]
    exact rfl
  have e7 : r'.s2 = (r.s2 + cut E.wd d2).bmod (2 ^ (E.md + 1)) := rfl
  have e8 : r'.acc = if sv then r.acc + betaI E.h E.g r.om * ((n - r.last : ℕ) : ℤ) else r.acc := rfl
  -- the save time does not depend on the old one
  have e9 : r'.nxt = E.next n r' := rfl
  have hlast : r'.last ≤ n := by
    rw [e4]
    split_ifs
    · exact le_rfl
    · exact hr.last_le
  obtain ⟨n1, n2, n3, n4⟩ := next_spec E e2 hlast
  have hacc : r'.acc.natAbs ≤ 2 ^ (256 * E.h + E.g) * r'.last := by
    rw [e8, e4]
    split_ifs
    · refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h1 := Nat.mul_le_mul_right (n - r.last) (natAbs_betaI_le E.h E.g r.om)
      have h2 := hr.acc_le
      have h3 : 2 ^ (256 * E.h + E.g) * n =
          2 ^ (256 * E.h + E.g) * r.last + 2 ^ (256 * E.h + E.g) * (n - r.last) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hr.last_le]
      omega
    · exact hr.acc_le
  have hslow : E.slowTime r' < 2 ^ E.wd := by
    have h1 : E.slowTime r' ≤ n + 2 ^ (E.g + (1024 * E.h - 8)) :=
      Nat.add_le_add hlast (ceilDiv_le_self (Nat.add_pos_left (Nat.two_pow_pos _) _))
    have h2 : 2 ^ E.lT ≤ 2 ^ (2060 * E.h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (E.g + (1024 * E.h - 8)) ≤ 2 ^ (2060 * E.h) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (2060 * E.h + 1) < 2 ^ E.wd := pow_lt_wd (by omega)
    rw [pow_succ] at h4
    omega
  have hu3 : r'.u.natAbs < 2 ^ (3001 * E.h) := by
    rw [e6]
    split_ifs
    · rw [e5]
      exact hu1
    · exact hr.u_lt
  have hfit : Fit E r' := by
    refine ⟨hr.cur_lt, hn', ?_, hlast.trans_lt hn', hs1.trans (pow_lt_wd hm), hu3.trans (pow_lt_wd (by omega)),
      (natAbs_bmod_lt' _ _).trans (pow_lt_wd hm), ?_, ?_⟩
    · rw [e3]
      split_ifs
      · exact hr.cur_lt
      · exact hr.fit.om
    · refine (hacc.trans (Nat.mul_le_mul_left _ (hlast.trans hn))).trans_lt ?_
      rw [← pow_add]
      exact pow_lt_wd (by omega)
    · rw [e9]
      exact n2.trans_lt (max_lt hn' hslow)
  have hcur : E.cur n r' = E.cur n r := (cur_self E e2).trans e1
  refine ⟨hfit.norm_eq, ⟨hfit, le_rfl, hlast, by rw [hcur]; exact hr.cur_lt, ?_, ?_, hu3, hacc⟩,
    ⟨by rw [e9]; exact n1, by rw [e9]; exact n3, by rw [e9]; exact n4⟩, hcur, e3, e4, e5, e6, e7, e8⟩
  · rw [e5, Int.bmod_bmod]
  · rw [e7, Int.bmod_bmod]

/-- The record at the start. -/
theorem clk_rec0 (hE : NetNum E) : Clk E 0 rec0 := by
  have h : 0 < 2 ^ E.wd := Nat.two_pow_pos _
  have h0 := hE.h_ge
  refine ⟨⟨h, h, h, h, h, h, h, h, h⟩, le_rfl, le_rfl, ?_, ?_, ?_, Nat.two_pow_pos _, Nat.zero_le _⟩
  · rw [cur_self E (r := rec0) (n := 0) rfl]
    exact h
  · exact Int.zero_bmod
  · exact Int.zero_bmod

end CalcProgram

end MinCostFlowRandomizedNearLinear
