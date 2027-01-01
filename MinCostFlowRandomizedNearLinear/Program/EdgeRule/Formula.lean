module

public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import MinCostFlowRandomizedNearLinear.Paper.Section5Defs

/-!
# The edge rule as one fraction of integers

"If we keep fractions, only one long division is needed" (the proof of Lemma 4.13). The numbers `a`, `√Q`,
`p` and `λ` of Definition 5.9 are powers of two. So `u(z)` is a fraction of two integers, and both come
from shifts, additions and multiplications. The function `approx` rounds this fraction down to a multiple
of `2^(-8 h')`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EdgeRuleProgram

/-! ### The exponents -/

/-- The exponent of `κ`. -/
def kExp (h : ℕ) : ℕ := Nat.size (256 * h - 1)

/-- The exponent of `√Q`. -/
def qExp (h : ℕ) : ℕ := (69 + 5 * kExp h) / 2

/-- The exponent of `1 / a`. -/
def aExp (h : ℕ) (σ : ℤ) : ℕ := Nat.size (2 ^ (22 * h) + max σ 0 - 1).natAbs - 22 * h

/-- The number of digits of `n - 1` is the logarithm of `n`, rounded up. -/
theorem size_pred (n : ℕ) : Nat.size (n - 1) = Nat.clog 2 n := by
  refine eq_of_forall_ge_iff fun y => ?_
  rw [Nat.size_le, Nat.clog_le_iff_le_pow (by norm_num)]
  have := Nat.two_pow_pos y
  omega

theorem kappa_eq (h : ℕ) : kappa h = 2 ^ kExp h := by
  rw [kappa, kExp, size_pred]

theorem bigQ_eq (h : ℕ) : bigQ h = (2 ^ qExp h) ^ 2 := by
  have h1 : 2 ^ 30 * kappa h * bigQ0 h = 2 ^ (68 + 5 * kExp h) := by
    rw [bigQ0, kappa_eq]
    ring
  have h2 : Nat.clog 4 (2 ^ (68 + 5 * kExp h)) = qExp h := by
    have := Nat.clog_pow_left 2 2 (2 ^ (68 + 5 * kExp h))
    rw [Nat.clog_pow _ _ (by norm_num)] at this
    rw [qExp, show (4 : ℕ) = 2 ^ 2 by norm_num, this]
    congr 1
    omega
  rw [bigQ, h1, h2, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem sqrt_bigQ (h : ℕ) : √(bigQ h : ℝ) = 2 ^ qExp h := by
  rw [bigQ_eq, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  push_cast
  rfl

/-- `up` of a number with `m` binary digits after the point. -/
theorem up_div {n m : ℕ} (hn : 2 ^ m ≤ n) :
    up ((n : ℝ) / 2 ^ m) = 2 ^ (Nat.clog 2 n - m) := by
  have hn0 : (0 : ℝ) < n := by
    have := (Nat.two_pow_pos m).trans_le hn
    exact_mod_cast this
  have hx : (0 : ℝ) < (n : ℝ) / 2 ^ m := by positivity
  have hm : m ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow _ _ (by norm_num)] at this
  have hc : Int.clog 2 ((n : ℝ) / 2 ^ m) = ((Nat.clog 2 n - m : ℕ) : ℤ) := by
    refine eq_of_forall_ge_iff fun y => ?_
    rw [← Int.le_zpow_iff_clog_le (by norm_num) hx, div_le_iff₀ (by positivity), Nat.cast_sub hm,
      sub_le_iff_le_add, ← Int.clog_natCast (R := ℝ), ← Int.le_zpow_iff_clog_le (by norm_num) hn0]
    push_cast
    rw [zpow_add₀ (by norm_num), zpow_natCast]
  rw [up, ite_eq_right (not_le.2 hx), hc, zpow_natCast]

theorem posPart_div (h : ℕ) (σ : ℤ) :
    ((σ : ℝ) / 2 ^ (22 * h))⁺ = ((max σ 0 : ℤ) : ℝ) / 2 ^ (22 * h) := by
  rw [posPart_def, Int.cast_max, Int.cast_zero, ← max_div_div_right (by positivity), zero_div]

theorem negPart_div (h : ℕ) (σ : ℤ) :
    ((σ : ℝ) / 2 ^ (22 * h))⁻ = ((max (-σ) 0 : ℤ) : ℝ) / 2 ^ (22 * h) := by
  rw [negPart_def, Int.cast_max, Int.cast_zero, Int.cast_neg, ← max_div_div_right (by positivity),
    zero_div, neg_div]

/-- The edge scale is a power of two, and its exponent is a number of digits. -/
theorem edgeScale_eq (h : ℕ) (σ : ℤ) :
    edgeScale ((σ : ℝ) / 2 ^ (22 * h)) = 1 / 2 ^ aExp h σ := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_max_right σ 0)
  have h1 : 1 + ((σ : ℝ) / 2 ^ (22 * h))⁺ = ((2 ^ (22 * h) + m : ℕ) : ℝ) / 2 ^ (22 * h) := by
    rw [posPart_div, hm]
    push_cast
    field_simp
  have h2 : ((2 : ℤ) ^ (22 * h) + max σ 0 - 1).natAbs = 2 ^ (22 * h) + m - 1 := by
    have := Nat.two_pow_pos (22 * h)
    have e : ((2 : ℤ) ^ (22 * h)) = ((2 ^ (22 * h) : ℕ) : ℤ) := by push_cast; rfl
    rw [hm, e]
    omega
  rw [edgeScale, h1, up_div (Nat.le_add_right _ _), aExp, h2, size_pred]

/-! ### The fraction -/

/-- The exponent of `1 / p`. -/
def pExp (h : ℕ) (σ : ℤ) : ℕ := aExp h σ + qExp h

/-- The number `t` of the edge rule, multiplied by `2 ^ tExp`. -/
def tNum (h' h : ℕ) (σ ζ : ℤ) : ℤ :=
  max (-σ) 0 * 2 ^ (1100 * h' + aExp h σ + 2 * pExp h σ) + ζ * 2 ^ (22 * h + 2 * pExp h σ) -
    σ * 2 ^ (1100 * h' + aExp h σ)

/-- The exponent of the denominator of `t`. -/
def tExp (h' h : ℕ) (σ : ℤ) : ℕ := 1100 * h' + aExp h σ + 22 * h + 2 * pExp h σ

/-- The number `p + |t|`, multiplied by `2 ^ tExp`. -/
def rNum (h' h : ℕ) (σ ζ : ℤ) : ℤ :=
  2 ^ (1100 * h' + aExp h σ + 22 * h + pExp h σ) + max (tNum h' h σ ζ) (-tNum h' h σ ζ)

/-- The numerator of `2 ^ (8 h') u`. -/
def uNum (h' h : ℕ) (σ ζ : ℤ) : ℤ :=
  (max (tNum h' h σ ζ) 0 * rNum h' h σ ζ * 2 ^ (2 * pExp h σ) + 2 ^ (2 * tExp h' h σ) -
    max (-σ) 0 * 2 ^ (1100 * h' + aExp h σ + 2 * pExp h σ) * rNum h' h σ ζ *
      (2 ^ (2 * pExp h σ) + 1)) * 2 ^ (aExp h σ + 8 * h')

/-- The denominator of `2 ^ (8 h') u`. -/
def uDen (h' h : ℕ) (σ ζ : ℤ) : ℤ :=
  rNum h' h σ ζ * (2 ^ (2 * pExp h σ) + 1) * 2 ^ tExp h' h σ

/-- The result of the program: one long division. -/
def approx (x : ℕ × ℕ × ℤ × ℤ) : ℤ :=
  uNum x.1 x.2.1 x.2.2.1 x.2.2.2 / uDen x.1 x.2.1 x.2.2.1 x.2.2.2

theorem rNum_pos (h' h : ℕ) (σ ζ : ℤ) : 0 < rNum h' h σ ζ := by
  have h1 : 0 ≤ max (tNum h' h σ ζ) (-tNum h' h σ ζ) := by omega
  exact add_pos_of_pos_of_nonneg (by positivity) h1

theorem uDen_pos (h' h : ℕ) (σ ζ : ℤ) : 0 < uDen h' h σ ζ := by
  have := rNum_pos h' h σ ζ
  unfold uDen
  positivity

/-- The computation behind `u_eq`. Here `α = 1 / a`, `β = 1 / p`, `S` and `L` are the denominators of `s`
and `z`, `m = S [-s]₊`, and `T = F t` with `F = L α S β²`. -/
theorem fraction {α β S L m T T' R u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hS : 0 < S) (hL : 0 < L)
    (hR : 0 < R) (hR' : R = L * α * S * β + |T|)
    (hu : u = ((T' / (L * α * S * β ^ 2) + (1 / β) ^ 2 / (1 / β + |T| / (L * α * S * β ^ 2))) /
      (1 + (1 / β) ^ 2) - m / S) / (1 / α)) :
    u = (T' * R * β ^ 2 + (L * α * S * β ^ 2) ^ 2 - m * (L * α * β ^ 2) * R * (β ^ 2 + 1)) * α /
      (R * (β ^ 2 + 1) * (L * α * S * β ^ 2)) := by
  have h1 : 1 / β + |T| / (L * α * S * β ^ 2) = R / (L * α * S * β ^ 2) := by
    rw [hR']
    field_simp
  have h2 : 1 + (1 / β) ^ 2 = (β ^ 2 + 1) / β ^ 2 := by
    field_simp
  rw [hu, h1, h2]
  have h3 : 0 < β ^ 2 + 1 := by positivity
  field_simp

/-- The proposed change of flow is the fraction. -/
theorem u_eq (h' h : ℕ) (σ ζ : ℤ) :
    (edgeRule (bigQ h) (σ / 2 ^ (22 * h)) (ζ / 2 ^ (1100 * h'))).u =
      (uNum h' h σ ζ : ℝ) / uDen h' h σ ζ / 2 ^ (8 * h') := by
  set α : ℝ := 2 ^ aExp h σ with hα
  set β : ℝ := 2 ^ pExp h σ with hβ
  set S : ℝ := 2 ^ (22 * h) with hS
  set L : ℝ := 2 ^ (1100 * h') with hL
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  have hS0 : 0 < S := by positivity
  have hL0 : 0 < L := by positivity
  have hF0 : 0 < L * α * S * β ^ 2 := by positivity
  have hp : 1 / α / √(bigQ h : ℝ) = 1 / β := by
    rw [sqrt_bigQ, hβ, hα, pExp, pow_add, div_div]
  have ha : edgeScale (σ / S) = 1 / α := by rw [hS, edgeScale_eq]
  have hm : ((σ : ℝ) / S)⁻ = ((max (-σ) 0 : ℤ) : ℝ) / S := negPart_div h σ
  set m : ℝ := ((max (-σ) 0 : ℤ) : ℝ) with hmdef
  set T : ℝ := (tNum h' h σ ζ : ℝ) with hT
  have hTe : T = m * (L * α * β ^ 2) + ζ * (S * β ^ 2) - σ * (L * α) := by
    rw [hT, tNum, hmdef, hα, hβ, hS, hL]
    push_cast
    ring
  have ht : m / S + 1 / α * (ζ / L) - (1 / β) ^ 2 * (σ / S) = T / (L * α * S * β ^ 2) := by
    rw [hTe]
    field_simp
  have hFe : (2 : ℝ) ^ tExp h' h σ = L * α * S * β ^ 2 := by
    rw [tExp, hα, hβ, hS, hL]
    ring
  have hRe : (rNum h' h σ ζ : ℝ) = L * α * S * β + |T| := by
    rw [rNum, Int.cast_add, Int.cast_max, Int.cast_neg, ← hT, abs_eq_max_neg, hα, hβ, hS, hL]
    push_cast
    ring
  have hR0 : (0 : ℝ) < rNum h' h σ ζ := by exact_mod_cast rNum_pos h' h σ ζ
  have hpos : (T / (L * α * S * β ^ 2))⁺ = ((max (tNum h' h σ ζ) 0 : ℤ) : ℝ) /
      (L * α * S * β ^ 2) := by
    rw [posPart_def, Int.cast_max, Int.cast_zero, ← hT, ← max_div_div_right hF0.le, zero_div]
  have habs : |T / (L * α * S * β ^ 2)| = |T| / (L * α * S * β ^ 2) := by
    rw [abs_div, abs_of_pos hF0]
  have key := fraction (m := m) (T := T) (T' := ((max (tNum h' h σ ζ) 0 : ℤ) : ℝ))
    (u := (edgeRule (bigQ h) (σ / S) (ζ / L)).u) hα0 hβ0 hS0 hL0 hR0 hRe (by
      simp only [edgeRule, ha, hp, hm, ht, hpos, habs])
  have hN : (uNum h' h σ ζ : ℝ) = (((max (tNum h' h σ ζ) 0 : ℤ) : ℝ) * rNum h' h σ ζ * β ^ 2 +
      (L * α * S * β ^ 2) ^ 2 - m * (L * α * β ^ 2) * rNum h' h σ ζ * (β ^ 2 + 1)) * α *
        2 ^ (8 * h') := by
    rw [uNum, ← hFe, hmdef, hα, hβ, hL]
    push_cast
    ring
  have hD : (uDen h' h σ ζ : ℝ) = rNum h' h σ ζ * (β ^ 2 + 1) * (L * α * S * β ^ 2) := by
    rw [uDen, ← hFe, hβ]
    push_cast
    ring
  rw [key, hN, hD, div_right_comm, mul_div_cancel_right₀ _ (by positivity)]

/-! ### The error -/

/-- Division of integers, rounded down, is off by at most one. -/
theorem abs_ediv_sub_le (n : ℤ) {d : ℤ} (hd : 0 < d) : |((n / d : ℤ) : ℝ) - (n : ℝ) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (d : ℝ) * ((n / d : ℤ) : ℝ) + ((n % d : ℤ) : ℝ) = n := by
    exact_mod_cast Int.mul_ediv_add_emod n d
  have h2 : (0 : ℝ) ≤ ((n % d : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg n hd.ne'
  have h3 : ((n % d : ℤ) : ℝ) ≤ d := by exact_mod_cast (Int.emod_lt_of_pos n hd).le
  have h4 : ((n / d : ℤ) : ℝ) - (n : ℝ) / d = -(((n % d : ℤ) : ℝ) / d) := by
    rw [← h1]
    field_simp
    ring
  rw [h4, abs_neg, abs_of_nonneg (by positivity), div_le_one hd']
  exact h3

/-- The result is off by at most one step of its grid. -/
theorem abs_approx_sub_le (h' h : ℕ) (σ ζ : ℤ) :
    |(approx (h', h, σ, ζ) : ℝ) / 2 ^ (8 * h') -
      (edgeRule (bigQ h) (σ / 2 ^ (22 * h)) (ζ / 2 ^ (1100 * h'))).u| ≤ 1 / 2 ^ (8 * h') := by
  rw [u_eq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (8 * h'))]
  exact div_le_div_of_nonneg_right (abs_ediv_sub_le _ (uDen_pos h' h σ ζ)) (by positivity)

theorem kExp_le (h : ℕ) : kExp h ≤ h + 8 := by
  refine Nat.size_le.2 ?_
  have : h < 2 ^ h := Nat.lt_two_pow_self
  rw [pow_add]
  omega

/-- The grid is finer than the error that Lemma 5.6 allows. -/
theorem grid_le {h : ℕ} (hh : 1 ≤ h) :
    (1 : ℝ) / 2 ^ (8 * (256 * h)) ≤ calcError h / (1024 * √(2 * kappa h : ℕ)) := by
  have h1 : √((2 * kappa h : ℕ) : ℝ) ≤ 2 ^ (kExp h + 1) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : ((2 * kappa h : ℕ) : ℝ) = 2 ^ (kExp h + 1) := by
      rw [kappa_eq]
      push_cast
      ring
    rw [h2]
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
  have h3 : (0 : ℝ) < √((2 * kappa h : ℕ) : ℝ) := by
    rw [kappa_eq]
    exact Real.sqrt_pos.2 (by positivity)
  have h4 : calcError h / (1024 * √((2 * kappa h : ℕ) : ℝ)) =
      1 / (2 ^ 28 * (2 ^ qExp h) ^ 2 * (1024 * √((2 * kappa h : ℕ) : ℝ))) := by
    rw [calcError, bigQ_eq]
    push_cast
    field_simp
  rw [h4]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (2 : ℝ) ^ 28 * (2 ^ qExp h) ^ 2 * (1024 * √((2 * kappa h : ℕ) : ℝ))
      ≤ 2 ^ 28 * (2 ^ qExp h) ^ 2 * (1024 * 2 ^ (kExp h + 1)) := by gcongr
    _ = 2 ^ (39 + 2 * qExp h + kExp h) := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num]
        ring
    _ ≤ 2 ^ (8 * (256 * h)) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have := kExp_le h
        unfold qExp
        omega

end EdgeRuleProgram

end MinCostFlowRandomizedNearLinear
