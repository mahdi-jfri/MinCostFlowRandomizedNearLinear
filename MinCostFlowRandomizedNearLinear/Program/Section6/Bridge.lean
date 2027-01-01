module

public import MinCostFlowRandomizedNearLinear.Program.Section6.Save
public import MinCostFlowRandomizedNearLinear.Program.Section6.Units

/-!
# Lemma 5.6(b): the records have the sums and rates of Definition 6.12

`Link` says that the fixed data of the algorithm describe the setting of Section 6. `Inv` is the invariant of
the main loop on the integers. `s1_cast`, `u_cast`, `s2_cast` and `rate_cast` say that the numbers in the
records are the sums, the proposals and the rates of Definition 6.12 for the current displays. The bounds on
these numbers ("Size of numbers") say that nothing was cut off.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

open Matrix

variable {S ρ : Type*} {E : Net S ρ} {approx : ℕ × S × ρ × ℤ → ℤ}

/-- Numbers with the same remainder are equal, if both are small. -/
theorem eq_of_modEq {a b : ℤ} {k : ℕ} (h : a ≡ b [ZMOD ((2 ^ (k + 1) : ℕ) : ℤ)])
    (ha : a.bmod (2 ^ (k + 1)) = a) (hb : b.natAbs < 2 ^ k) : a = b := by
  have h1 : a.bmod (2 ^ (k + 1)) = b.bmod (2 ^ (k + 1)) := by
    unfold Int.bmod
    rw [h]
  have h2 : b.bmod (2 ^ (k + 1)) = b := by
    refine Int.bmod_eq_of_le ?_ ?_ <;>
    · rw [pow_succ]
      push_cast
      have : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
      omega
  rw [← ha, h1, h2]

theorem q8_le_g (E : Net S ρ) : E.q + 8 ≤ E.g := by unfold Net.g gr; omega

section Link

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

/-- The data `E` describe the setting `X` with the rounded values `Y`. Position `x` has the number `num x`,
and `r̃` is `rI ρ`. -/
structure Link (X : CalcData R C) (Y : Rounding X) (E : Net S ρ) (approx : ℕ × S × ρ × ℤ → ℤ) (P : ℕ)
    (num : X.Pos → ℕ) (rI : ℕ → ℤ) : Prop extends Param X E where
  valid : X.IsValid
  r_le : ∀ j, |X.r j| ≤ 2 * X.D
  gr : NetGr E P
  inj : Function.Injective num
  lt : ∀ x, num x < P
  surj : ∀ y < P, ∃ x, num x = y
  co : ∀ x x', (co (E.nbrs (num x)) (num x') : ℝ) = 2 ^ (65 * E.h) * X.skew x' x
  nbr_iff : ∀ x x', (∃ a ∈ E.nbrs (num x), a.1 = num x') ↔ X.skew x' x ≠ 0
  u_node : ∀ x s1, (∀ i, x ≠ .inl (.inl i)) → E.uOf approx (num x) s1 = s1
  u_input : ∀ i s1, s1.natAbs < 2 ^ (300 * E.h + (E.g + 65 * E.h + E.lh)) →
    (E.uOf approx (num (.inl (.inl i))) s1 : ℝ) =
      2 ^ (E.g + 65 * E.h) * Y.u i (s1 / 2 ^ (E.g + 65 * E.h + E.lh))
  r_eq : ∀ x, (rI (num x) : ℝ) * X.ρ = X.rtilde Y x

/-- The part of the first sums that comes from `r̃`. -/
def K1 (E : Net S ρ) (rI : ℕ → ℤ) (z : ℕ) : ℤ := rI z * 2 ^ (E.g + 65 * E.h - (E.q + 8))

/-- The part of the second sums that comes from `r̃`. -/
def K2 (E : Net S ρ) (rI : ℕ → ℤ) (z : ℕ) : ℤ := rI z * 2 ^ (E.g + 130 * E.h - (E.q + 8))

/-- The display of position `y`. -/
def nuI (E : Net S ρ) (s : Sim) (y : ℕ) : ℤ := betaI E.h E.g (E.look s y).om

/-- The invariant of the main loop. -/
structure Inv (E : Net S ρ) (approx : ℕ × S × ρ × ℤ → ℤ) (P : ℕ) (rI : ℕ → ℤ) (n : ℕ) (s : Sim) :
    Prop where
  good : Good E n (fun y => y < P) s
  prop1 : Prop1 E approx P (fun _ => True) s
  sum1 : ∀ z < P, (E.look s z).s1 ≡ K1 E rI z + (nuI E s z * 2 ^ (65 * E.h) +
    ∑ y ∈ Finset.range P, co (E.nbrs y) z * nuI E s y) [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)]
  sum2 : Sum2 E P (K2 E rI) s

/-- A save keeps the invariant. -/
theorem Inv.save {P : ℕ} {rI : ℕ → ℤ} (hE : NetGr E P) {n : ℕ} (hn : n ≤ 2 ^ E.lT) {s : Sim}
    (hs : Inv E approx P rI n s) {i : ℕ} (hi : i < P) :
    let s' := E.save approx n s i
    Inv E approx P rI n s' ∧ s'.bad = s.bad ∧
      ∀ z < P, E.cur n (E.look s' z) = E.cur n (E.look s z) ∧
        (E.look s' z).om = (if z = i then E.cur n (E.look s i) else (E.look s z).om) ∧
        (E.look s' z).last = (if z = i then n else (E.look s z).last) ∧
        (E.look s' z).acc = (if z = i then (E.look s i).acc + betaI E.h E.g (E.look s i).om *
          ((n - (E.look s i).last : ℕ) : ℤ) else (E.look s z).acc) := by
  obtain ⟨p', g1, g2, g3, g4, g5, g6, g7⟩ :=
    save_spec (approx := approx) hE hn hs.good hi hs.prop1 hs.sum2
  have hp : p' = fun y => y < P := funext fun y => propext ⟨fun h => (g4 y h).elim id id, g2 y⟩
  subst hp
  refine ⟨⟨g1, g5, fun z hz => ?_, g6⟩, g3, fun z hz => ?_⟩
  · obtain ⟨-, -, -, -, k5⟩ := g7 z hz
    refine k5.trans (((hs.sum1 z hz).add_right _).trans (modEq_of_eq ?_))
    have h1 : ∀ w < P, nuI E (E.save approx n s i) w = nuI E s w + if i = w then
        betaI E.h E.g (E.cur n (E.look s i)) - betaI E.h E.g (E.look s i).om else 0 := by
      intro w hw
      unfold nuI
      rw [(g7 w hw).2.1]
      by_cases h : w = i
      · subst h
        simp
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, add_zero]
    have h2 : ∑ w ∈ Finset.range P, co (E.nbrs w) z * nuI E (E.save approx n s i) w =
        ∑ w ∈ Finset.range P, co (E.nbrs w) z * nuI E s w + co (E.nbrs i) z *
          (betaI E.h E.g (E.cur n (E.look s i)) - betaI E.h E.g (E.look s i).om) := by
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [h1 i hi, ite_eq_left rfl]
        ring
      · intro w hw hwi
        rw [h1 w (Finset.mem_range.1 hw), ite_eq_right fun h => hwi h.symm, add_zero, sub_self]
      · intro h
        exact absurd (Finset.mem_range.2 hi) h
    rw [h2, h1 z hz]
    split_ifs <;> ring
  · obtain ⟨k1, k2, k3, k4, -⟩ := g7 z hz
    exact ⟨k1, k2, k3, k4⟩

namespace Link

variable {X : CalcData R C} {Y : Rounding X} {P : ℕ} {num : X.Pos → ℕ} {rI : ℕ → ℤ}
  (L : Link X Y E approx P num rI)

/-- The displays of a state. -/
noncomputable def nu (X : CalcData R C) (E : Net S ρ) (num : X.Pos → ℕ) (s : Sim) (x : X.Pos) : ℝ :=
  X.β ((E.look s (num x)).om / 2 ^ E.g)

omit [Fintype R] in
theorem abs_nu_le (s : Sim) (x : X.Pos) : |nu X E num s x| ≤ X.bigR := CalcData.Estimates.abs_beta_le X _

/-- The sum over the positions as a sum over their numbers. -/
theorem sum_range (hinj : Function.Injective num) (hlt : ∀ x, num x < P)
    (hsurj : ∀ y < P, ∃ x, num x = y) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ y ∈ Finset.range P, f y = ∑ x, f (num x) := by
  symm
  refine Finset.sum_bij (fun x _ => num x) (fun x _ => Finset.mem_range.2 (hlt x))
    (fun _ _ _ _ h => hinj h) (fun y hy => ?_) fun _ _ => rfl
  obtain ⟨x, hx⟩ := hsurj y (Finset.mem_range.1 hy)
  exact ⟨x, Finset.mem_univ _, hx⟩

include L

theorem nuI_cast (s : Sim) (x : X.Pos) : (nuI E s (num x) : ℝ) = 2 ^ E.g * nu X E num s x :=
  L.beta_cast _

/-- A sum over the neighbors in integers. -/
theorem sum_co (f : ℕ → ℤ) (F : X.Pos → ℝ) (c : ℝ) (hf : ∀ x, (f (num x) : ℝ) = c * F x) (x : X.Pos) :
    ((∑ y ∈ Finset.range P, CalcProgram.co (E.nbrs y) (num x) * f y : ℤ) : ℝ) =
      2 ^ (65 * E.h) * c * (X.skew *ᵥ F) x := by
  rw [sum_range L.inj L.lt L.surj]
  push_cast
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [L.co, hf]
  ring

theorem two_pow_eq {a : ℕ} (ha : E.q + 8 ≤ a) : (2 : ℝ) ^ (a - (E.q + 8)) = 2 ^ a * X.ρ := by
  rw [L.rho_eq, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add]
  congr 1
  omega

theorem abs_rtilde_le (x : X.Pos) : |X.rtilde Y x| ≤ 2 * X.D + 1 := by
  have hρ : X.ρ ≤ 1 := by
    rw [L.rho_eq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hD : (0 : ℝ) ≤ X.D := Nat.cast_nonneg _
  rcases x with x | (j | x)
  · simp only [CalcData.rtilde, Sum.elim_inl, Pi.zero_apply, abs_zero]
    positivity
  · simp only [CalcData.rtilde, Sum.elim_inl, Sum.elim_inr]
    have h1 := Y.r_near j
    have h2 := L.r_le j
    have h3 := abs_sub_abs_le_abs_sub (Y.r j) (X.r j)
    linarith
  · simp only [CalcData.rtilde, Sum.elim_inr, Pi.zero_apply, abs_zero]
    positivity

/-- `2 D + 1 ≤ R`. -/
theorem D_le_R : 2 * (X.D : ℝ) + 1 ≤ X.bigR := by
  have h1 := CalcData.Estimates.pow_le_bigR L.valid
  have h2 := CalcData.Estimates.D_le L.valid
  have h3 : (1 : ℝ) ≤ 2 ^ X.h := one_le_pow₀ (by norm_num)
  have h4 : (1 : ℝ) ≤ 2 ^ X.h * 2 ^ X.h := one_le_mul_of_one_le_of_one_le h3 h3
  have h5 : (2 : ℝ) ^ X.h * 1 ≤ 2 ^ X.h * (2 ^ X.h * 2 ^ X.h) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

/-- The first sum `ν + 𝒮 ν + r̃`. -/
theorem abs_first_le {ν : X.Pos → ℝ} (hν : ∀ x, |ν x| ≤ X.bigR) (x : X.Pos) :
    |(ν + X.skew *ᵥ ν + X.rtilde Y) x| ≤ 4 * X.H * X.bigR := by
  have hH := CalcData.Estimates.one_le_H L.valid
  have hR : 0 ≤ X.bigR := (abs_nonneg _).trans (hν x)
  have h1 := CalcData.Estimates.abs_skew_le L.valid hR hν x
  have h2 := L.abs_rtilde_le x
  have h3 := L.D_le_R
  have h4 : X.bigR ≤ X.H * X.bigR := le_mul_of_one_le_left hR hH
  have h5 := abs_add_le (ν x + (X.skew *ᵥ ν) x) (X.rtilde Y x)
  have h6 := abs_add_le (ν x) ((X.skew *ᵥ ν) x)
  have h7 := hν x
  simp only [Pi.add_apply]
  linarith

theorem abs_Utilde_le {ν : X.Pos → ℝ} (hν : ∀ x, |ν x| ≤ X.bigR) (x : X.Pos) :
    |X.Utilde Y ν x| ≤ 8 * X.H * X.bigR := by
  have hH := CalcData.Estimates.one_le_H L.valid
  have hR : 1 ≤ X.bigR := CalcData.Estimates.one_le_bigR X
  have h1 := L.abs_first_le hν x
  have h0 : 0 ≤ X.H * X.bigR := by positivity
  rcases x with (i | x) | c
  · have h2 : (ν + X.skew *ᵥ ν + X.rtilde Y) (.inl (.inl i)) = X.H * X.arg ν i := by
      rw [CalcData.Estimates.H_mul_arg L.valid, CalcData.firstSum]
      simp [CalcData.rtilde, CalcData.rhat]
    rw [h2, abs_mul, abs_of_nonneg (by linarith : 0 ≤ X.H)] at h1
    have h3 := Y.u_near i (X.arg ν i)
    have h4 := (L.valid.isRowRule i).abs_le (X.arg ν i)
    have h5 : X.ρ ≤ 1 := by
      rw [L.rho_eq]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ X.H)
    have h7 := abs_sub_abs_le_abs_sub (Y.u i (X.arg ν i)) (X.H * (X.rule i (X.arg ν i)).1)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ X.H)] at h7
    have h8 : X.H ≤ X.H * X.bigR := le_mul_of_one_le_right (by linarith) hR
    change |Y.u i (X.arg ν i)| ≤ _
    linarith
  · change |(ν + X.skew *ᵥ ν + X.rtilde Y) _| ≤ _
    linarith
  · change |(ν + X.skew *ᵥ ν + X.rtilde Y) _| ≤ _
    linarith

theorem abs_second_le {ν : X.Pos → ℝ} (hν : ∀ x, |ν x| ≤ X.bigR) (x : X.Pos) :
    |(X.skew *ᵥ X.Utilde Y ν + X.rtilde Y) x| ≤ 16 * X.H ^ 2 * X.bigR := by
  have hH := CalcData.Estimates.one_le_H L.valid
  have hR : 1 ≤ X.bigR := CalcData.Estimates.one_le_bigR X
  have h1 := CalcData.Estimates.abs_skew_le L.valid (by positivity) (L.abs_Utilde_le hν) x
  have h2 := L.abs_rtilde_le x
  have h3 := L.D_le_R
  have h4 : 1 * X.bigR ≤ X.H ^ 2 * X.bigR :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ hH) (by linarith)
  have h5 := abs_add_le ((X.skew *ᵥ X.Utilde Y ν) x) (X.rtilde Y x)
  have h6 : X.H * (8 * X.H * X.bigR) = 8 * (X.H ^ 2 * X.bigR) := by ring
  simp only [Pi.add_apply]
  linarith

/-- A real bound as a bound on the number of digits. -/
theorem natAbs_lt {v : ℤ} {a c k : ℕ} {b : ℝ} (hv : (v : ℝ) = 2 ^ a * b)
    (hb : |b| ≤ 2 ^ c * X.bigR) (hk : a + c + 256 * E.h < k) : v.natAbs < 2 ^ k := by
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_natAbs, Int.cast_abs, hv, abs_mul, abs_of_pos (by positivity)]
  push_cast
  calc (2 : ℝ) ^ a * |b| ≤ 2 ^ a * (2 ^ c * X.bigR) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 ^ (a + c + 256 * E.h) := by rw [L.bigR_eq, pow_add, pow_add]; ring
    _ < 2 ^ k := pow_lt_pow_right₀ (by norm_num) hk

variable {n : ℕ} {s : Sim}

/-- The first sums. -/
theorem s1_cast (hs : Inv E approx P rI n s) (x : X.Pos) : ((E.look s (num x)).s1 : ℝ) =
    2 ^ (E.g + 65 * E.h) * (nu X E num s + X.skew *ᵥ nu X E num s + X.rtilde Y) x := by
  have hh := L.gr.num.h_ge
  have hg := g_le L.gr.num
  have hlh := L.gr.num.lh_le
  have hx := L.lt x
  have hV : ((K1 E rI (num x) + (nuI E s (num x) * 2 ^ (65 * E.h) + ∑ y ∈ Finset.range P,
      CalcProgram.co (E.nbrs y) (num x) * nuI E s y) : ℤ) : ℝ) =
      2 ^ (E.g + 65 * E.h) * (nu X E num s + X.skew *ᵥ nu X E num s + X.rtilde Y) x := by
    rw [Int.cast_add, Int.cast_add, L.sum_co _ _ _ (L.nuI_cast s), Int.cast_mul, L.nuI_cast, K1]
    push_cast
    rw [L.two_pow_eq (by have := q8_le_g E; omega), Pi.add_apply, Pi.add_apply, ← L.r_eq x, pow_add]
    ring
  rw [← hV]
  congr 1
  refine eq_of_modEq (hs.sum1 _ hx) (hs.good.clk _ (hx.trans_le L.gr.P_le)).s1_mod
    (L.natAbs_lt (c := E.lh + 2) hV ?_ (by unfold Net.md; omega))
  refine (L.abs_first_le (abs_nu_le s) x).trans (le_of_eq ?_)
  rw [L.H_eq, pow_add]
  ring

/-- The proposals. -/
theorem u_cast (hs : Inv E approx P rI n s) (x : X.Pos) : ((E.look s (num x)).u : ℝ) =
    2 ^ (E.g + 65 * E.h) * X.Utilde Y (nu X E num s) x := by
  have hh := L.gr.num.h_ge
  have hlh := L.gr.num.lh_le
  have h1 := L.s1_cast hs x
  rw [hs.prop1 _ (L.lt x) trivial]
  rcases x with (i | x) | c
  · have h2 : (nu X E num s + X.skew *ᵥ nu X E num s + X.rtilde Y) (.inl (.inl i)) =
        X.firstSum (nu X E num s) (.inl (.inl i)) := by
      simp [CalcData.rtilde, CalcData.rhat, CalcData.firstSum]
    rw [L.u_input i _ (L.natAbs_lt (c := E.lh + 2) h1 ?_ (by omega)), h1, h2]
    · congr 1
      change _ = Y.u i (X.arg _ i)
      congr 1
      rw [CalcData.arg, L.H_eq, pow_add _ _ E.lh, mul_div_mul_left _ _ (by positivity)]
    · refine (L.abs_first_le (abs_nu_le s) _).trans (le_of_eq ?_)
      rw [L.H_eq, pow_add]
      ring
  · rw [L.u_node _ _ (by simp), h1]
    rfl
  · rw [L.u_node _ _ (by simp), h1]
    rfl

/-- The second sums. -/
theorem s2_cast (hs : Inv E approx P rI n s) (x : X.Pos) : ((E.look s (num x)).s2 : ℝ) =
    2 ^ (E.g + 130 * E.h) * (X.skew *ᵥ X.Utilde Y (nu X E num s) + X.rtilde Y) x := by
  have hh := L.gr.num.h_ge
  have hg := g_le L.gr.num
  have hlh := L.gr.num.lh_le
  have hx := L.lt x
  have hV : ((K2 E rI (num x) + ∑ y ∈ Finset.range P,
      CalcProgram.co (E.nbrs y) (num x) * (E.look s y).u : ℤ) : ℝ) =
      2 ^ (E.g + 130 * E.h) * (X.skew *ᵥ X.Utilde Y (nu X E num s) + X.rtilde Y) x := by
    rw [Int.cast_add, L.sum_co _ _ _ (L.u_cast hs), K2]
    push_cast
    rw [L.two_pow_eq (by have := q8_le_g E; omega), Pi.add_apply, ← L.r_eq x,
      show E.g + 130 * E.h = 65 * E.h + (E.g + 65 * E.h) by omega, pow_add]
    ring
  rw [← hV]
  congr 1
  refine eq_of_modEq (hs.sum2 _ hx) (hs.good.clk _ (hx.trans_le L.gr.P_le)).s2_mod
    (L.natAbs_lt (c := 2 * E.lh + 4) hV ?_ (by unfold Net.md; omega))
  refine (L.abs_second_le (abs_nu_le s) x).trans (le_of_eq ?_)
  rw [L.H_eq, pow_add, pow_mul']
  ring

/-- The rates. -/
theorem rate_cast (hs : Inv E approx P rI n s) (x : X.Pos) :
    (E.rate (E.look s (num x)) : ℝ) * X.ρ = X.rate Y (nu X E num s) x := by
  have hh := L.gr.num.h_ge
  have hW : ((E.look s (num x)).s1 : ℝ) - (E.look s (num x)).u =
      2 ^ (E.g + 65 * E.h) * X.Wtilde Y (nu X E num s) x := by
    rw [L.s1_cast hs, L.u_cast hs, ← mul_sub]
    congr 1
    rcases x with (i | x) | c
    · change _ - Y.u i _ = X.H * _ - Y.u i _
      rw [CalcData.Estimates.H_mul_arg L.valid, CalcData.firstSum]
      simp [CalcData.rtilde, CalcData.rhat]
    · exact sub_self _
    · exact sub_self _
  have hsum : (((E.look s (num x)).s2 - ((E.look s (num x)).s1 - (E.look s (num x)).u) *
      2 ^ (65 * E.h) : ℤ) : ℝ) / 2 ^ (E.g + 130 * E.h - (E.q + 8)) =
      (X.skew *ᵥ X.Utilde Y (nu X E num s) + X.rtilde Y - X.Wtilde Y (nu X E num s)) x / X.ρ := by
    push_cast
    rw [hW, L.s2_cast hs, L.two_pow_eq (by have := q8_le_g E; omega), Pi.sub_apply,
      show E.g + 130 * E.h = 65 * E.h + (E.g + 65 * E.h) by omega, pow_add,
      show (2 : ℝ) ^ (65 * E.h) * 2 ^ (E.g + 65 * E.h) * (X.skew *ᵥ X.Utilde Y (nu X E num s) +
        X.rtilde Y) x - 2 ^ (E.g + 65 * E.h) * X.Wtilde Y (nu X E num s) x * 2 ^ (65 * E.h) =
        2 ^ (65 * E.h) * 2 ^ (E.g + 65 * E.h) * ((X.skew *ᵥ X.Utilde Y (nu X E num s) +
          X.rtilde Y) x - X.Wtilde Y (nu X E num s) x) by ring]
    exact mul_div_mul_left _ _ (by positivity)
  have hsign : (sgn (betaI E.h E.g (E.look s (num x)).om) : ℝ) = SignType.sign (nu X E num s x) := by
    rw [sgn_cast]
    have h1 := L.nuI_cast s x
    unfold nuI at h1
    rw [h1, sign_mul, sign_pos (by positivity), one_mul]
  rw [Net.rate, Int.cast_sub, rnd_eq_round (by have := q8_le_g E; omega), hsum, Int.cast_mul, hsign,
    CalcData.rate, CalcData.nearest, sub_mul, CalcData.ρ]
  push_cast
  ring

end Link

end Link

end CalcProgram

end MinCostFlowRandomizedNearLinear
