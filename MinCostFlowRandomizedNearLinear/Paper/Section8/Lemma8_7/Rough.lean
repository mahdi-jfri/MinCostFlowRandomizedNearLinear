module

public import MinCostFlowRandomizedNearLinear.Paper.Section7.Lemma7_1

/-!
# The box problem and the rough flow (for Lemma 8.7)

The network is given by its rows `ρ` (edges, links and spokes), its tests `γ`, the entries `χ r C` of the
incidence matrix summed over the test `C`, and the integral capacities `u`. We build the box problem of the
paper's proof, check the hypotheses of Lemma 7.1, and translate its conclusion.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

/-! ### Rounding up to a power of two -/

theorem up_zero' : up 0 = 0 := by simp [up]

theorem up_of_pos {x : ℝ} (hx : 0 < x) : up x = 2 ^ Int.clog 2 x := by
  simp [up, hx.not_ge]

theorem le_up {x : ℝ} (hx : 0 ≤ x) : x ≤ up x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [up_zero']
  · rw [up_of_pos hx]; exact_mod_cast Int.self_le_zpow_clog one_lt_two x

theorem up_le {x : ℝ} (hx : 0 ≤ x) : up x ≤ 2 * x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [up_zero', mul_zero]
  · have h := Int.zpow_pred_clog_lt_self (R := ℝ) one_lt_two hx
    rw [zpow_sub_one₀ (by norm_num)] at h
    rw [up_of_pos hx]
    push_cast at h
    linarith

theorem up_pos {x : ℝ} (hx : 0 < x) : 0 < up x := hx.trans_le (le_up hx.le)

/-- For a positive integer `n`, `up n` is a natural power of two. -/
theorem up_natCast {n : ℕ} (hn : 0 < n) : up (n : ℝ) = 2 ^ Nat.clog 2 n := by
  rw [up_of_pos (by exact_mod_cast hn), Int.clog_natCast, zpow_natCast]

namespace Rough

variable {ρ γ : Type*} (χ : ρ → γ → ℝ) (u : ρ → ℕ)

/-- `a_e = up (2 u_e)`. -/
noncomputable def a (r : ρ) : ℝ := up ((2 * u r : ℕ) : ℝ)

variable [Fintype ρ]

/-- The normalizer `V_C = 2^16 up (a(∂C))` of a test. -/
noncomputable def norm (C : γ) : ℝ := 2 ^ 16 * up (∑ r, |χ r C| * a u r)

variable {u}

omit [Fintype ρ] in
theorem a_of_zero {r : ρ} (h : u r = 0) : a u r = 0 := by
  unfold a; rw [h, mul_zero, Nat.cast_zero, up_zero']

omit [Fintype ρ] in
theorem a_eq {r : ρ} (h : 0 < u r) : a u r = 2 ^ Nat.clog 2 (2 * u r) := up_natCast (by omega)

omit [Fintype ρ] in
theorem a_nonneg (r : ρ) : 0 ≤ a u r := (Nat.cast_nonneg _).trans (le_up (Nat.cast_nonneg _))

omit [Fintype ρ] in
theorem a_pos {r : ρ} (h : 0 < u r) : 0 < a u r := by rw [a_eq h]; positivity

omit [Fintype ρ] in
theorem two_mul_le_a (r : ρ) : 2 * (u r : ℝ) ≤ a u r := by
  have := le_up (Nat.cast_nonneg (2 * u r) : (0 : ℝ) ≤ _)
  push_cast at this
  exact_mod_cast this

omit [Fintype ρ] in
theorem a_le (r : ρ) : a u r ≤ 4 * u r := by
  have := up_le (Nat.cast_nonneg (2 * u r) : (0 : ℝ) ≤ _)
  unfold a
  refine this.trans (le_of_eq ?_)
  push_cast; ring

variable (u)

theorem test_nonneg (C : γ) : 0 ≤ ∑ r, |χ r C| * a u r :=
  Finset.sum_nonneg fun r _ => mul_nonneg (abs_nonneg _) (a_nonneg r)

theorem norm_nonneg (C : γ) : 0 ≤ norm χ u C :=
  mul_nonneg (by positivity) ((test_nonneg χ u C).trans (le_up (test_nonneg χ u C)))

/-- `V_C ≤ 2^19 u(∂C)`. -/
theorem norm_le (C : γ) : norm χ u C ≤ 2 ^ 19 * ∑ r, |χ r C| * u r := by
  have h1 := up_le (test_nonneg χ u C)
  have h2 : ∑ r, |χ r C| * a u r ≤ 4 * ∑ r, |χ r C| * u r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have := mul_le_mul_of_nonneg_left (a_le (u := u) r) (abs_nonneg (χ r C))
    linarith
  unfold norm
  linarith

open scoped Classical in
/-- The box problem. Right spokes have cost `a_e`, everything else has cost zero. -/
noncomputable def box (right : ρ → Prop) (ℓ : ℕ) (θ : ℝ) : BoxData ρ γ where
  M := fun r C => χ r C * a u r / norm χ u C
  lo r := -(u r / a u r)
  hi r := u r / a u r
  c r := if right r then a u r else 0
  ell := ℓ
  θ := θ

variable {χ u}

/-- If a test is crossed by a row of positive capacity, then its normalizer is a power of two. -/
theorem norm_of_ne {r : ρ} {C : γ} (hχ : χ r C ≠ 0) (hu : 0 < u r) :
    0 < norm χ u C ∧ ∃ j : ℤ, norm χ u C = 2 ^ j := by
  have h : 0 < ∑ r, |χ r C| * a u r :=
    lt_of_lt_of_le (mul_pos (abs_pos.2 hχ) (a_pos hu)) (Finset.single_le_sum
      (f := fun r => |χ r C| * a u r)
      (fun r _ => mul_nonneg (abs_nonneg _) (a_nonneg r)) (Finset.mem_univ r))
  refine ⟨mul_pos (by positivity) (up_pos h), 16 + Int.clog 2 (∑ r, |χ r C| * a u r), ?_⟩
  unfold norm
  rw [up_of_pos h, zpow_add₀ two_ne_zero]
  norm_cast

omit [Fintype ρ] in
/-- The ends of the box are multiples of `2^(-64 ℓ)`. -/
theorem onGrid_ratio {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hu : ∀ r, u r ≤ 2 ^ (10 * ℓ)) (r : ρ) :
    OnGrid ((2 ^ (64 * ℓ))⁻¹) ((u r : ℝ) / a u r) := by
  rcases Nat.eq_zero_or_pos (u r) with h | h
  · exact ⟨0, by simp [h]⟩
  · have h1 : Nat.clog 2 (2 * u r) ≤ 64 * ℓ := by
      refine (Nat.clog_le_iff_le_pow one_lt_two).2 ?_
      calc 2 * u r ≤ 2 * 2 ^ (10 * ℓ) := Nat.mul_le_mul_left _ (hu r)
        _ = 2 ^ (10 * ℓ + 1) := (pow_succ' _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
    refine ⟨u r * 2 ^ m, ?_⟩
    rw [a_eq h, hm, pow_add]
    push_cast
    field_simp

open scoped Classical in
/-- The hypotheses of Lemma 7.1. -/
theorem box_isValid [Fintype γ] {right : ρ → Prop} {ℓ : ℕ} {θ : ℝ} (hχ : ∀ r C, χ r C = 0 ∨ |χ r C| = 1)
    (hℓ : 32 ≤ ℓ) (h1 : 1 ≤ Fintype.card ρ) (h2 : Fintype.card ρ ≤ 2 ^ ℓ)
    (h3 : Fintype.card γ ≤ Fintype.card ρ) (hθ : IsPowTwo θ) (hθ1 : (2 ^ (6 * ℓ))⁻¹ ≤ θ)
    (hθ2 : θ ≤ 1 / 16) (hrow : ∀ r, (Finset.univ.filter fun C => χ r C ≠ 0).card ≤ 2 * ℓ)
    (hu : ∀ r, u r ≤ 2 ^ (10 * ℓ)) (hright : ∀ r, right r → 4 * u r ≤ 2 ^ (8 * ℓ)) :
    (box χ u right ℓ θ).IsValid where
  ell_ge := hℓ
  one_le_rows := h1
  rows_le := h2
  cols_le := h3
  θ_powTwo := hθ
  le_θ := hθ1
  θ_le := hθ2
  row_entries r := by
    refine (Finset.card_le_card fun C hC => ?_).trans (hrow r)
    rw [Finset.mem_filter] at *
    refine ⟨hC.1, fun h => hC.2 ?_⟩
    change χ r C * a u r / norm χ u C = 0
    rw [h, zero_mul, zero_div]
  entry r C h := by
    change χ r C * a u r / norm χ u C ≠ 0 at h
    change IsPowTwo |χ r C * a u r / norm χ u C|
    have hχ0 : χ r C ≠ 0 := fun h0 => h (by rw [h0, zero_mul, zero_div])
    have hu0 : 0 < u r := Nat.pos_of_ne_zero fun h0 => h (by rw [a_of_zero h0, mul_zero, zero_div])
    obtain ⟨hn, j, hj⟩ := norm_of_ne hχ0 hu0
    rw [abs_div, abs_mul, (hχ r C).resolve_left hχ0, one_mul, abs_of_pos (a_pos hu0),
      abs_of_pos hn, hj, a_eq hu0, ← zpow_natCast, ← zpow_sub₀ two_ne_zero]
    exact ⟨_, rfl⟩
  col_sum C := by
    change ∑ r, |χ r C * a u r / norm χ u C| ≤ _
    have e : ∀ r, |χ r C * a u r / norm χ u C| = |χ r C| * a u r / norm χ u C := fun r => by
      rw [abs_div, abs_mul, abs_of_nonneg (a_nonneg r), abs_of_nonneg (norm_nonneg χ u C)]
    simp only [e]
    rw [← Finset.sum_div]
    have h := le_up (test_nonneg χ u C)
    refine div_le_of_le_mul₀ (norm_nonneg χ u C) (by positivity) ?_
    unfold norm
    rw [inv_mul_cancel_left₀ (by positivity)]
    exact h
  box r := by
    have h : (u r : ℝ) / a u r ≤ 1 / 2 := by
      refine div_le_of_le_mul₀ (a_nonneg r) (by norm_num) ?_
      linarith [two_mul_le_a (u := u) r]
    have h0 : 0 ≤ (u r : ℝ) / a u r := div_nonneg (Nat.cast_nonneg _) (a_nonneg r)
    exact ⟨neg_le_neg h, neg_nonpos.2 h0, h0, h⟩
  box_grid r := by
    have h := onGrid_ratio (by omega) hu r
    obtain ⟨n, hn⟩ := h
    refine ⟨⟨-n, ?_⟩, n, hn⟩
    change -((u r : ℝ) / a u r) = _
    rw [hn, Int.cast_neg, neg_mul]; rfl
  cost_le r := by
    change |if right r then a u r else 0| ≤ _
    split_ifs with h
    · rw [abs_of_nonneg (a_nonneg r)]
      refine (a_le r).trans ?_
      exact_mod_cast hright r h
    · rw [abs_zero]; positivity

open scoped Classical in
/-- **The rough flow.** The result of Lemma 7.1 for the box problem, as amounts `g_e = a_e ȳ_e`. The
excess of every test is small, and no closed vector `ξ` of open directions uses a right spoke against its
orientation in total. -/
theorem exists_rough [Fintype γ] {right : ρ → Prop} {ℓ : ℕ} {θ : ℝ} (hχ : ∀ r C, χ r C = 0 ∨ |χ r C| = 1)
    (hℓ : 32 ≤ ℓ) (h1 : 1 ≤ Fintype.card ρ) (h2 : Fintype.card ρ ≤ 2 ^ ℓ)
    (h3 : Fintype.card γ ≤ Fintype.card ρ) (hθ : IsPowTwo θ) (hθ1 : (2 ^ (6 * ℓ))⁻¹ ≤ θ)
    (hθ2 : θ ≤ 1 / 16) (hrow : ∀ r, (Finset.univ.filter fun C => χ r C ≠ 0).card ≤ 2 * ℓ)
    (hu : ∀ r, u r ≤ 2 ^ (10 * ℓ)) (hright : ∀ r, right r → 4 * u r ≤ 2 ^ (8 * ℓ)) :
    ∃ g : ρ → ℝ, (∀ r, |g r| ≤ u r) ∧ (∀ r, OnGrid ((2 ^ (64 * ℓ))⁻¹) (g r)) ∧
      (∀ C, |∑ r, χ r C * g r| ≤ 2 * ℓ * θ * (2 ^ 19 * ∑ r, |χ r C| * u r)) ∧
      ∀ ξ : ρ → ℝ, (∀ r, ξ r = 0 ∨ ((ξ r = 1 ∨ ξ r = -1) ∧ ξ r * g r + 1 / 8 ≤ u r)) →
        (∀ C, ∑ r, χ r C * ξ r = 0) → -(1 / 2) < ∑ r, if right r then ξ r else 0 := by
  have hX := box_isValid (right := right) hχ hℓ h1 h2 h3 hθ hθ1 hθ2 hrow hu hright
  obtain ⟨hb, hgrid, herr, hcost⟩ := BoxData.lemma_7_1 _ hX
  set X := box χ u right ℓ θ with hXdef
  set y := X.output
  have hy : ∀ r, |y r| ≤ u r / a u r := fun r => abs_le.2 (hb r)
  have hMT : ∀ (w : ρ → ℝ) C, (X.Mᵀ *ᵥ w) C = (∑ r, χ r C * (a u r * w r)) / norm χ u C := by
    intro w C
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by
      change χ r C * a u r / norm χ u C * w r = _
      ring
  have hg : ∀ r, |a u r * y r| ≤ u r := fun r => by
    rcases Nat.eq_zero_or_pos (u r) with h | h
    · rw [a_of_zero h, zero_mul, abs_zero]; exact Nat.cast_nonneg _
    · rw [abs_mul, abs_of_pos (a_pos h), ← le_div_iff₀' (a_pos h)]; exact hy r
  refine ⟨fun r => a u r * y r, hg, fun r => ?_, fun C => ?_, fun ξ hξ hξ0 => ?_⟩
  · rcases Nat.eq_zero_or_pos (u r) with h | h
    · exact ⟨0, by simp [a_of_zero h]⟩
    · obtain ⟨n, hn⟩ := hgrid r
      refine ⟨2 ^ Nat.clog 2 (2 * u r) * n, ?_⟩
      change a u r * y r = _
      rw [hn, a_eq h]
      push_cast
      exact (mul_assoc _ _ _).symm
  · -- the error at a test
    have h := herr C
    rw [hMT] at h
    have hV := norm_nonneg χ u C
    have hθ0 : 0 ≤ 2 * ℓ * θ :=
      mul_nonneg (by positivity) (le_trans (by positivity) hθ1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le χ u C) hθ0)
    rcases hV.eq_or_lt with h0 | h0
    · -- the boundary of the test is empty
      have h4 : ∀ r, χ r C * (a u r * y r) = 0 := fun r => by
        by_contra hne
        have hχ0 : χ r C ≠ 0 := fun h => hne (by rw [h, zero_mul])
        have hu0 : 0 < u r := Nat.pos_of_ne_zero fun h => hne (by
          rw [a_of_zero h, zero_mul, mul_zero])
        exact (norm_of_ne hχ0 hu0).1.ne h0
      simp only [h4, Finset.sum_const_zero, abs_zero]
      positivity
    · rw [abs_div, abs_of_pos h0, div_le_iff₀ h0] at h
      exact h
  · -- the point `z = ȳ + ξ / (8 a)`
    have hpos : ∀ r, ξ r ≠ 0 → 0 < u r := fun r h => by
      rcases hξ r with h0 | ⟨h4, h5⟩
      · exact absurd h0 h
      · change ξ r * (a u r * y r) + 1 / 8 ≤ u r at h5
        refine Nat.pos_of_ne_zero fun h6 => ?_
        have h7 := hg r
        rw [h6, Nat.cast_zero] at h5 h7
        rw [abs_nonpos_iff.1 h7, mul_zero] at h5
        norm_num at h5
    have hz : ∀ r, a u r * (y r + ξ r / (8 * a u r)) = a u r * y r + ξ r / 8 := fun r => by
      by_cases h : ξ r = 0
      · rw [h, zero_div, zero_div, add_zero, add_zero]
      · have := (a_pos (hpos r h)).ne'
        field_simp
    have h4 := hcost (fun r => y r + ξ r / (8 * a u r)) (fun r => ?_) ?_
    · -- compare the costs
      have h5 : X.c ⬝ᵥ (y - fun r => y r + ξ r / (8 * a u r)) =
          -((∑ r, if right r then ξ r else 0) / 8) := by
        rw [Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        change (if right r then a u r else 0) * (y r - (y r + ξ r / (8 * a u r))) = _
        split_ifs with h
        · linear_combination -hz r
        · simp
      rw [h5] at h4
      linarith
    · -- it lies in the box
      rcases hξ r with h | ⟨h4, h5⟩
      · simp only [h, zero_div, add_zero]; exact hb r
      · change ξ r * (a u r * y r) + 1 / 8 ≤ u r at h5
        have hu0 : 0 < u r := hpos r (by rcases h4 with h | h <;> rw [h] <;> norm_num)
        have ha := a_pos hu0
        have h6 := abs_le.1 (hg r)
        have h7 : |a u r * y r + ξ r / 8| ≤ u r := by
          rw [abs_le]
          rcases h4 with h | h <;> rw [h] at h5 ⊢ <;> constructor <;> linarith
        rw [← hz, abs_mul, abs_of_pos ha, ← le_div_iff₀' ha] at h7
        exact abs_le.1 h7
    · -- it has the same excesses
      funext C
      rw [hMT, hMT]
      simp only [hz, mul_add, Finset.sum_add_distrib]
      have h5 : ∑ r, χ r C * (ξ r / 8) = 0 := by
        simp only [← mul_div_assoc]
        rw [← Finset.sum_div, hξ0, zero_div]
      rw [h5, add_zero]

end Rough

end MinCostFlowRandomizedNearLinear
