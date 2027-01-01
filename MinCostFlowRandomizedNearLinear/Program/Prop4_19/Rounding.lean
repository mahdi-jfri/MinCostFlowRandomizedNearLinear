module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_17
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_18
public import MinCostFlowRandomizedNearLinear.Program.Check.Data

/-!
# Proposition 4.19: the numbers that the program computes

The amounts of Lemma 4.16 and the prices of Lemma 4.18, computed with integers. Amounts are stored in
multiples of `N^-3` and prices in multiples of `N^-12`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace RoundProgram

open Matrix BoxProgram CheckProgram

/-! ### The amounts of Lemma 4.16 -/

/-- The number `s_{i,+} / γ = N^5 c_i - P_w + P_{p_i}`, in multiples of `N^-12`. -/
def plusCost (A : StoredInstance) (p : List ℤ) (i : ℕ) : ℤ :=
  (arcAt A i).2.2.2 * 2 ^ (17 * A.h) - p.getD (arcAt A i).2.1 0 + p.getD (A.n + 1 + i) 0

/-- The number `min(u_i, [-s_{i,+}]₊ / γ)`, in multiples of `N^-12`. -/
def target (A : StoredInstance) (p : List ℤ) (i : ℕ) : ℤ :=
  min (((arcAt A i).2.2.1 : ℤ) * 2 ^ (12 * A.h)) (max 0 (-plusCost A p i))

/-- The nearest multiple of `N^-3`, in multiples of `N^-3`. -/
def trial (A : StoredInstance) (p : List ℤ) (i : ℕ) : ℤ :=
  (target A p i + 2 ^ (9 * A.h - 1)) / 2 ^ (9 * A.h)

/-- Rounding to the nearest multiple of `2 H`. -/
theorem round_near {m H : ℤ} (hH : 0 < H) (a : ℤ) :
    |(m + H) / (2 * H) * (2 * H) - m| ≤ |a * (2 * H) - m| := by
  have h1 := Int.ediv_mul_le (m + H) (b := 2 * H) (by omega)
  have h2 := Int.lt_ediv_add_one_mul_self (m + H) (b := 2 * H) (by omega)
  set z := (m + H) / (2 * H)
  rw [add_mul, one_mul] at h2
  rcases lt_trichotomy a z with h | rfl | h
  · have h3 : (a + 1) * (2 * H) ≤ z * (2 * H) := mul_le_mul_of_nonneg_right h (by omega)
    rw [add_mul, one_mul] at h3
    have h4 := neg_abs_le (a * (2 * H) - m)
    rw [abs_le]
    constructor <;> omega
  · exact le_rfl
  · have h3 : (z + 1) * (2 * H) ≤ a * (2 * H) := mul_le_mul_of_nonneg_right h (by omega)
    rw [add_mul, one_mul] at h3
    have h4 := le_abs_self (a * (2 * H) - m)
    rw [abs_le]
    constructor <;> omega

theorem two_pow_pred {e : ℕ} (he : 1 ≤ e) : (2 : ℤ) ^ e = 2 * 2 ^ (e - 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [Nat.add_sub_cancel, pow_succ, mul_comm]

theorem target_nonneg (A : StoredInstance) (p : List ℤ) (i : ℕ) : 0 ≤ target A p i :=
  le_min (by positivity) (le_max_left _ _)

theorem trial_nonneg (A : StoredInstance) (p : List ℤ) (i : ℕ) : 0 ≤ trial A p i :=
  Int.ediv_nonneg (add_nonneg (target_nonneg A p i) (by positivity)) (by positivity)

/-- The amounts are at most the capacities, since these are multiples of `N^-3`. -/
theorem trial_le {A : StoredInstance} (hh : 1 ≤ A.h) (p : List ℤ) (i : ℕ) :
    trial A p i ≤ (arcAt A i).2.2.1 * 2 ^ (3 * A.h) := by
  have h1 : target A p i ≤ (arcAt A i).2.2.1 * 2 ^ (3 * A.h) * 2 ^ (9 * A.h) := by
    rw [mul_assoc, ← pow_add, show 3 * A.h + 9 * A.h = 12 * A.h by ring]
    exact min_le_left _ _
  have h2 := two_pow_pred (e := 9 * A.h) (by omega)
  have h3 : (0 : ℤ) < 2 ^ (9 * A.h - 1) := by positivity
  refine Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul (by positivity) ?_)
  rw [add_mul, one_mul]
  omega

section Stores

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} (hS : A.Stores J num)

include hS

theorem bigN_eq : (J.bigN : ℝ) = 2 ^ A.h := by
  rw [FlowInstance.bigN, hS.h_eq]; push_cast; rfl

theorem priceVector_eq (p : List ℤ) (x : SplitVertex J) :
    priceVector num p x = (p.getD (splitNumber num x) 0 : ℝ) / 2 ^ (12 * A.h) := by
  rw [priceVector, dyadic, hS.h_eq]

theorem scaledCost_plus (p : List ℤ) (i : J.groups ⊕ Fin n × Bool) :
    J.scaledCost ((J.bigN : ℝ) ^ 8) (priceVector num p) (i, true) =
      (J.bigN : ℝ) ^ 8 * ((plusCost A p (num i) : ℝ) / 2 ^ (12 * A.h)) := by
  have e : (2 : ℝ) ^ (17 * A.h) = (2 ^ A.h) ^ 5 * 2 ^ (12 * A.h) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  simp only [FlowInstance.scaledCost, FlowInstance.splitIncidence, Pi.smul_apply, Pi.sub_apply,
    Lemma4_17.transpose_incidence_mulVec, FlowInstance.offset, FlowInstance.splitGraph, smul_eq_mul,
    ite_true, priceVector_eq hS, plusCost, arcAt_num hS, splitNumber, Sum.elim_inl, Sum.elim_inr,
    bigN_eq hS, hS.n_eq]
  push_cast
  rw [e]
  field_simp
  ring

/-- The program computes the amounts of Lemma 4.16. -/
theorem isTrialAmount (hh : 1 ≤ A.h) (p : List ℤ) : J.IsTrialAmount (priceVector num p)
    fun i => (trial A p (num i) : ℝ) / 2 ^ (3 * A.h) := by
  intro i
  have hN := bigN_eq hS
  have hN8 : (0 : ℝ) < (J.bigN : ℝ) ^ 8 := by rw [hN]; positivity
  have hx : min (J.augmented.capacity i : ℝ)
      ((J.scaledCost ((J.bigN : ℝ) ^ 8) (priceVector num p) (i, true))⁻ / (J.bigN : ℝ) ^ 8) =
      (target A p (num i) : ℝ) / 2 ^ (12 * A.h) := by
    have h12 : (0 : ℝ) < 2 ^ (12 * A.h) := by positivity
    have h1 : (J.scaledCost ((J.bigN : ℝ) ^ 8) (priceVector num p) (i, true))⁻ /
        (J.bigN : ℝ) ^ 8 = max 0 (-(plusCost A p (num i) : ℝ)) / 2 ^ (12 * A.h) := by
      rw [scaledCost_plus hS, negPart_def, div_eq_iff hN8.ne', ← max_div_div_right h12.le,
        max_mul_of_nonneg _ _ hN8.le, sup_comm]
      simp only [zero_div, zero_mul]
      congr 1
      ring
    rw [h1, target, arcAt_num hS]
    push_cast
    rw [← min_div_div_right h12.le, mul_div_cancel_right₀ _ h12.ne']
  have hΔ : ((J.bigN : ℝ) ^ 3)⁻¹ = 1 / 2 ^ (3 * A.h) := by
    rw [hN, ← pow_mul, mul_comm A.h, one_div]
  have e : (2 : ℝ) ^ (12 * A.h) = 2 ^ (3 * A.h) * 2 ^ (9 * A.h) := by
    rw [← pow_add]; congr 1; ring
  -- distances to `x`, as integers
  have hd : ∀ z : ℤ, |(z : ℝ) / 2 ^ (3 * A.h) - (target A p (num i) : ℝ) / 2 ^ (12 * A.h)| =
      ((|z * 2 ^ (9 * A.h) - target A p (num i)| : ℤ) : ℝ) / 2 ^ (12 * A.h) := fun z => by
    have h1 : (z : ℝ) / 2 ^ (3 * A.h) - (target A p (num i) : ℝ) / 2 ^ (12 * A.h) =
        (z * 2 ^ (9 * A.h) - target A p (num i)) / 2 ^ (12 * A.h) := by
      rw [e]; field_simp
    rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (12 * A.h))]
    push_cast
    rfl
  rw [hx, hΔ]
  refine ⟨⟨trial A p (num i), by ring⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  rw [mul_one_div, hd, hd]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := round_near (m := target A p (num i)) (H := 2 ^ (9 * A.h - 1)) (by positivity) a
  rw [← two_pow_pred (by omega)] at this
  exact_mod_cast this

end Stores

/-! ### The prices of Lemma 4.18 -/

/-- The number `⌊q_v⌋`, for `q_v = P_v / N^5`. -/
def floorAt (A : StoredInstance) (p : List ℤ) (v : ℕ) : ℤ := p.getD v 0 / 2 ^ (17 * A.h)

/-- The number `⌊(n + 2) φ⌋` for the fractional part `φ` of `q_v`. -/
def bucket (A : StoredInstance) (p : List ℤ) (v : ℕ) : ℤ :=
  ((A.n + 2 : ℕ) : ℤ) * (p.getD v 0 - floorAt A p v * 2 ^ (17 * A.h)) / 2 ^ (17 * A.h)

/-- The rounded price for the shift `θ = j / (n + 2)`. -/
def shifted (A : StoredInstance) (p : List ℤ) (j v : ℕ) : ℤ :=
  if decide (bucket A p v < j) then floorAt A p v - 1 else floorAt A p v

theorem rem_bounds (A : StoredInstance) (p : List ℤ) (v : ℕ) :
    0 ≤ p.getD v 0 - floorAt A p v * 2 ^ (17 * A.h) ∧
      p.getD v 0 - floorAt A p v * 2 ^ (17 * A.h) < 2 ^ (17 * A.h) := by
  have h0 : (0 : ℤ) < 2 ^ (17 * A.h) := by positivity
  have h1 := Int.ediv_mul_le (p.getD v 0) h0.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (p.getD v 0) h0
  rw [add_mul, one_mul] at h2
  unfold floorAt
  constructor <;> omega

theorem bucket_nonneg (A : StoredInstance) (p : List ℤ) (v : ℕ) : 0 ≤ bucket A p v :=
  Int.ediv_nonneg (mul_nonneg (by positivity) (rem_bounds A p v).1) (by positivity)

theorem bucket_lt (A : StoredInstance) (p : List ℤ) (v : ℕ) : bucket A p v < (A.n + 2 : ℕ) :=
  Int.ediv_lt_of_lt_mul (by positivity)
    (mul_lt_mul_of_pos_left (rem_bounds A p v).2 (by positivity))

/-- The real price `q_v`. -/
noncomputable def realPrice (A : StoredInstance) (p : List ℤ) (v : ℕ) : ℝ :=
  (p.getD v 0 : ℝ) / 2 ^ (17 * A.h)

theorem floor_realPrice (A : StoredInstance) (p : List ℤ) (v : ℕ) :
    ⌊realPrice A p v⌋ = floorAt A p v := by
  have h := Int.floor_div_natCast ((p.getD v 0 : ℤ) : ℝ) (2 ^ (17 * A.h))
  rw [Int.floor_intCast] at h
  push_cast at h
  exact h

theorem fract_realPrice (A : StoredInstance) (p : List ℤ) (v : ℕ) : Int.fract (realPrice A p v) =
    ((p.getD v 0 - floorAt A p v * 2 ^ (17 * A.h) : ℤ) : ℝ) / 2 ^ (17 * A.h) := by
  rw [Int.fract, floor_realPrice, realPrice]
  push_cast
  field_simp

/-- The fractional part is at least `j / (n + 2)` when the number of its interval is at least `j`. -/
theorem le_bucket_iff (A : StoredInstance) (p : List ℤ) (v j : ℕ) :
    (j : ℤ) ≤ bucket A p v ↔ (j : ℝ) / ((A.n : ℝ) + 2) ≤ Int.fract (realPrice A p v) := by
  rw [bucket, Int.le_ediv_iff_mul_le (by positivity), fract_realPrice,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  rw [mul_comm ((A.n : ℝ) + 2)]

/-- The program rounds the prices as Lemma 4.18 does. -/
theorem floor_shift (A : StoredInstance) (p : List ℤ) (v j : ℕ) (hj : j ≤ A.n + 1) :
    ⌊realPrice A p v - (j / ((A.n : ℝ) + 2) : ℝ)⌋ = shifted A p j v := by
  have hn : (0 : ℝ) < (A.n : ℝ) + 2 := by positivity
  have h0 : (0 : ℝ) ≤ j / ((A.n : ℝ) + 2) := by positivity
  have h1 : (j : ℝ) / ((A.n : ℝ) + 2) < 1 := by
    rw [div_lt_one hn]
    have : (j : ℝ) ≤ A.n + 1 := by exact_mod_cast hj
    linarith
  have h2 := Int.floor_add_fract (realPrice A p v)
  have h3 := Int.fract_nonneg (realPrice A p v)
  have h4 := Int.fract_lt_one (realPrice A p v)
  rw [floor_realPrice] at h2
  unfold shifted
  simp only [decide_eq_true_eq]
  split_ifs with h
  · have h5 := (le_bucket_iff A p v j).not.1 (not_le.2 h)
    rw [not_le] at h5
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have h5 := (le_bucket_iff A p v j).1 (not_lt.1 h)
    rw [Int.floor_eq_iff]
    constructor <;> linarith

/-- An interval that is not marked contains no fractional part. -/
theorem fract_notMem (A : StoredInstance) (p : List ℤ) (v j : ℕ) (h : bucket A p v ≠ j) :
    Int.fract (realPrice A p v) ∉
      Set.Ico (j / ((A.n : ℝ) + 2) : ℝ) (j / ((A.n : ℝ) + 2) + 1 / ((A.n : ℝ) + 2)) := by
  rintro ⟨h1, h2⟩
  have h3 := (le_bucket_iff A p v j).2 h1
  have h4 := (le_bucket_iff A p v (j + 1)).not.2 (by
    push_cast
    rw [add_div]
    exact not_le.2 h2)
  push_cast at h4
  omega

end RoundProgram

end MinCostFlowRandomizedNearLinear
