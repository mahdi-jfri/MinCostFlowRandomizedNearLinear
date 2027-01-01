module

public import Mathlib.Analysis.Normed.Group.Constructions
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

namespace Estimates

/-- The function `ψ(x) = 2^⌊x⌋ (1 + x - ⌊x⌋)` of the proof. -/
noncomputable def psi (x : ℝ) : ℝ :=
  2 ^ ⌊x⌋₊ * (1 + x - ⌊x⌋₊)

/-- `1 + k ≤ 2^k`. -/
theorem one_add_le_two_pow (k : ℕ) : (1 : ℝ) + k ≤ 2 ^ k := by
  have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h
  linarith

/-- `ψ` lies above the line of each of its pieces. -/
theorem line_le_psi (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 2 ^ n * (1 + x - n) ≤ psi x := by
  unfold psi
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  generalize ⌊x⌋₊ = m at h1 h2
  obtain ⟨f, rfl⟩ : ∃ f, x = m + f := ⟨x - m, by ring⟩
  have hf0 : 0 ≤ f := by linarith
  have hf1 : f < 1 := by linarith
  rcases le_total n m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk := one_add_le_two_pow k
    have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h3 : 1 + (k : ℝ) + f ≤ 2 ^ k * (1 + f) := by
      have := mul_le_mul_of_nonneg_right hk1 hf0
      linarith
    have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ n by positivity)
    push_cast
    rw [pow_add]
    linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h3 : 2 ^ k * (1 + f - k) ≤ 1 + f := by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases k
        · simp
        · norm_num
          linarith
      · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have : (2 : ℝ) ^ k * (1 + f - k) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        linarith
    have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ m by positivity)
    push_cast
    rw [pow_add]
    linarith

/-- The slope of `ψ` at `y` is at most `ψ(y)`. -/
theorem slope_le_psi {y : ℝ} (hy : 0 ≤ y) : (2 : ℝ) ^ ⌊y⌋₊ ≤ psi y := by
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem psi_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : psi x ≤ psi y := by
  refine le_trans ?_ (line_le_psi ⌊x⌋₊ (hx.trans hxy))
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem psi_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : psi y - psi x ≤ psi y * (y - x) := by
  have h1 := line_le_psi ⌊y⌋₊ hx
  have h2 := mul_le_mul_of_nonneg_right (slope_le_psi (hx.trans hxy)) (sub_nonneg.2 hxy)
  have h3 : psi y = 2 ^ ⌊y⌋₊ * (1 + y - ⌊y⌋₊) := rfl
  linarith

theorem psi_add_one {x : ℝ} (hx : 0 ≤ x) : psi (x + 1) = 2 * psi x := by
  unfold psi
  rw [Nat.floor_add_one hx, pow_succ]
  push_cast
  ring

theorem psi_natCast (n : ℕ) : psi n = 2 ^ n := by
  simp [psi]

theorem one_le_psi {x : ℝ} (hx : 0 ≤ x) : 1 ≤ psi x := by
  have := psi_mono le_rfl hx
  have h0 := psi_natCast 0
  simp only [Nat.cast_zero, pow_zero] at h0
  linarith

theorem one_le_bigR {R C : Type*} (X : CalcData R C) : 1 ≤ X.bigR :=
  one_le_pow₀ (by norm_num)

/-- `β` on nonnegative numbers. -/
noncomputable def cap {R C : Type*} (X : CalcData R C) (x : ℝ) : ℝ :=
  min X.bigR (psi x - 1)

theorem beta_eq {R C : Type*} (X : CalcData R C) (x : ℝ) : X.β x = SignType.sign x * cap X |x| := rfl

theorem cap_nonneg {R C : Type*} (X : CalcData R C) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cap X x :=
  le_min (by linarith [one_le_bigR X]) (by linarith [one_le_psi hx])

theorem cap_zero {R C : Type*} (X : CalcData R C) : cap X 0 = 0 := by
  have h0 := psi_natCast 0
  simp only [Nat.cast_zero, pow_zero] at h0
  rw [cap, h0, sub_self]
  exact min_eq_right (by linarith [one_le_bigR X])

theorem beta_of_nonneg {R C : Type*} (X : CalcData R C) {x : ℝ} (hx : 0 ≤ x) : X.β x = cap X x := by
  rw [beta_eq, abs_of_nonneg hx]
  rcases hx.eq_or_lt with rfl | h
  · simp [cap_zero]
  · simp [sign_pos h]

theorem beta_of_nonpos {R C : Type*} (X : CalcData R C) {x : ℝ} (hx : x ≤ 0) : X.β x = -cap X (-x) := by
  rw [beta_eq, abs_of_nonpos hx]
  rcases hx.eq_or_lt with rfl | h
  · simp [cap_zero]
  · simp [sign_neg h]

theorem abs_beta {R C : Type*} (X : CalcData R C) (x : ℝ) : |X.β x| = cap X |x| := by
  rcases le_total 0 x with h | h
  · rw [beta_of_nonneg X h, abs_of_nonneg (cap_nonneg X h), abs_of_nonneg h]
  · rw [beta_of_nonpos X h, abs_neg, abs_of_nonneg (cap_nonneg X (neg_nonneg.2 h)), abs_of_nonpos h]

theorem beta_zero {R C : Type*} (X : CalcData R C) : X.β 0 = 0 := by
  rw [beta_of_nonneg X le_rfl, cap_zero]

/-- `1 + |β(x)| = min(R + 1, ψ(|x|))`. -/
theorem one_add_abs_beta {R C : Type*} (X : CalcData R C)
    (x : ℝ) : 1 + |X.β x| = min (X.bigR + 1) (psi |x|) := by
  rw [abs_beta, cap, ← min_add_add_left]
  congr 1 <;> ring

theorem cap_mono {R C : Type*} (X : CalcData R C)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cap X x ≤ cap X y :=
  min_le_min le_rfl (by linarith [psi_mono hx hxy])

/-- The slopes of `β` on `[x, y]` are at most `1 + β(y)`, for `0 ≤ x ≤ y`. The cap is reached at the
point `ℓ + 1/R`. -/
theorem cap_sub_le {R C : Type*} (X : CalcData R C) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cap X y - cap X x ≤ (1 + cap X y) * (y - x) := by
  have hR := one_le_bigR X
  have hy := hx.trans hxy
  have hyx : 0 ≤ y - x := sub_nonneg.2 hxy
  rcases le_total (psi y - 1) X.bigR with h | h
  · have hx' : psi x - 1 ≤ X.bigR := by linarith [psi_mono hx hxy]
    have e1 : cap X y = psi y - 1 := min_eq_right h
    have e2 : cap X x = psi x - 1 := min_eq_right hx'
    rw [e1, e2]
    have := psi_sub_le hx hxy
    linarith
  · have e1 : cap X y = X.bigR := min_eq_left h
    have h0 : 0 ≤ (1 + X.bigR) * (y - x) := mul_nonneg (by linarith) hyx
    rw [e1]
    rcases le_total X.bigR (psi x - 1) with h' | h'
    · have e2 : cap X x = X.bigR := min_eq_left h'
      rw [e2]
      linarith
    · have e2 : cap X x = psi x - 1 := min_eq_right h'
      have l1 : X.bigR * (1 + x - X.ell) ≤ psi x := line_le_psi X.ell hx
      rw [e2]
      have key : X.bigR * X.ell + 1 ≤ X.bigR * y := by
        by_contra hc
        have hlt : X.bigR * (y - X.ell) < 1 := by linarith
        have hyl : y - X.ell < 1 := by
          by_contra h1
          have := mul_le_mul hR (not_lt.1 h1) zero_le_one (by linarith)
          linarith
        have : psi y < X.bigR + 1 := by
          rcases lt_or_ge y X.ell with h2 | h2
          · have := psi_mono hy h2.le
            rw [psi_natCast] at this
            have : psi y ≤ X.bigR := this
            linarith
          · have hf : ⌊y⌋₊ = X.ell := by
              rw [Nat.floor_eq_iff hy]
              exact ⟨h2, by linarith⟩
            have : psi y = X.bigR * (1 + y - X.ell) := by rw [psi, hf]; rfl
            linarith
        linarith
      linarith

/-- For `a ≤ b` the difference `β(b) - β(a)` is between `0` and `K (b - a)`, if `K` is at least
`1 + |β|` at both ends. -/
theorem beta_sub_bounds {R C : Type*} (X : CalcData R C)
    {a b K : ℝ} (hab : a ≤ b) (ha : 1 + |X.β a| ≤ K) (hb : 1 + |X.β b| ≤ K) :
    0 ≤ X.β b - X.β a ∧ X.β b - X.β a ≤ K * (b - a) := by
  rw [abs_beta] at ha hb
  rcases le_total 0 a with h0 | h0
  · have h1 := h0.trans hab
    rw [abs_of_nonneg h1] at hb
    rw [beta_of_nonneg X h0, beta_of_nonneg X h1]
    refine ⟨sub_nonneg.2 (cap_mono X h0 hab), (cap_sub_le X h0 hab).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hb (sub_nonneg.2 hab)
  rw [abs_of_nonpos h0] at ha
  have ha' : (0 : ℝ) ≤ -a := neg_nonneg.2 h0
  rcases le_total b 0 with h1 | h1
  · have hb' : (0 : ℝ) ≤ -b := neg_nonneg.2 h1
    rw [beta_of_nonpos X h0, beta_of_nonpos X h1]
    have h2 := cap_mono X hb' (neg_le_neg hab)
    have h3 := cap_sub_le X hb' (neg_le_neg hab)
    have h4 := mul_le_mul_of_nonneg_right ha (sub_nonneg.2 hab)
    constructor
    · linarith
    · have e : -a - -b = b - a := by ring
      rw [e] at h3
      linarith
  · rw [abs_of_nonneg h1] at hb
    rw [beta_of_nonpos X h0, beta_of_nonneg X h1]
    have h2 := cap_nonneg X ha'
    have h3 := cap_nonneg X h1
    have h4 := cap_sub_le X le_rfl h1
    have h5 := cap_sub_le X le_rfl ha'
    rw [cap_zero, sub_zero, sub_zero] at h4 h5
    have h6 := mul_le_mul_of_nonneg_right hb h1
    have h7 := mul_le_mul_of_nonneg_right ha ha'
    constructor
    · linarith
    · linarith

/-- The same bound with absolute values, for two points in any order. -/
theorem abs_beta_sub_le {R C : Type*} (X : CalcData R C)
    {a b K : ℝ} (ha : 1 + |X.β a| ≤ K) (hb : 1 + |X.β b| ≤ K) :
    |X.β a - X.β b| ≤ K * |a - b| := by
  rcases le_total a b with h | h
  · obtain ⟨h1, h2⟩ := beta_sub_bounds X h ha hb
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact h2
  · obtain ⟨h1, h2⟩ := beta_sub_bounds X h hb ha
    rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h)]
    exact h2

theorem abs_beta_le {R C : Type*} (X : CalcData R C) (x : ℝ) : |X.β x| ≤ X.bigR := by
  rw [abs_beta]
  exact min_le_left _ _

theorem beta_monotone {R C : Type*} (X : CalcData R C) : Monotone X.β := fun a b h =>
  sub_nonneg.1 (beta_sub_bounds X h (add_le_add_right (abs_beta_le X a) 1)
    (add_le_add_right (abs_beta_le X b) 1)).1

theorem beta_continuous {R C : Type*} (X : CalcData R C) : Continuous X.β := by
  have hR := one_le_bigR X
  have : LipschitzWith (Real.toNNReal (1 + X.bigR)) X.β := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq]
    exact abs_beta_sub_le X (add_le_add_right (abs_beta_le X a) 1)
      (add_le_add_right (abs_beta_le X b) 1)
  exact this.continuous

theorem le_abs_beta {R C : Type*} (X : CalcData R C)
    {x : ℝ} (hx : (X.ell : ℝ) ≤ |x|) : X.bigR - 1 ≤ |X.β x| := by
  have h := psi_mono (Nat.cast_nonneg _) hx
  rw [psi_natCast] at h
  have h' : X.bigR ≤ psi |x| := h
  rw [abs_beta]
  exact le_min (by linarith) (by linarith)

theorem one_add_abs_beta_le {R C : Type*} (X : CalcData R C)
    {x ω : ℝ} (h : |x - ω| ≤ 1) : 1 + |X.β x| ≤ 2 * (1 + |X.β ω|) := by
  have h1 : |x| ≤ |ω| + 1 := by
    have := abs_sub_abs_le_abs_sub x ω
    linarith
  have h2 := psi_mono (abs_nonneg x) h1
  rw [psi_add_one (abs_nonneg ω)] at h2
  have hR := one_le_bigR X
  rw [one_add_abs_beta, one_add_abs_beta]
  rcases min_choice (X.bigR + 1) (psi |ω|) with h3 | h3 <;> rw [h3]
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans h2

end Estimates

open Estimates

variable {X : CalcData R C} (hX : X.IsValid)

include hX

set_option linter.unusedSectionVars false in
/-- **Lemma 6.11.** `β` is continuous and nondecreasing, `|β| ≤ R`, and `|β(x)| ≥ R - 1` for `|x| ≥ ℓ`.
If `|x - ω| ≤ 1`, then `1 + |β(x)| ≤ 2 (1 + |β(ω)|)`, and every slope of `β` between `ω` and `x` is at most
`2 (1 + |β(ω)|)`. -/
theorem lemma_6_11 :
    (Continuous X.β ∧ Monotone X.β ∧ (∀ x, |X.β x| ≤ X.bigR) ∧
      ∀ x : ℝ, (X.ell : ℝ) ≤ |x| → X.bigR - 1 ≤ |X.β x|) ∧
    ∀ x ω, |x - ω| ≤ 1 → 1 + |X.β x| ≤ 2 * (1 + |X.β ω|) ∧
      ∀ a ∈ Set.uIcc ω x, ∀ b ∈ Set.uIcc ω x,
        |X.β a - X.β b| ≤ 2 * (1 + |X.β ω|) * |a - b| := by
  refine ⟨⟨beta_continuous X, beta_monotone X, abs_beta_le X, fun x => le_abs_beta X⟩, ?_⟩
  intro x ω h
  refine ⟨one_add_abs_beta_le X h, fun a ha b hb => ?_⟩
  have near : ∀ c ∈ Set.uIcc ω x, |c - ω| ≤ 1 := fun c hc => (Set.abs_sub_left_of_mem_uIcc hc).trans h
  exact abs_beta_sub_le X (one_add_abs_beta_le X (near a ha)) (one_add_abs_beta_le X (near b hb))

end CalcData

end MinCostFlowRandomizedNearLinear
