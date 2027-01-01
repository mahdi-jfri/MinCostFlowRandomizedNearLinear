module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Bounds on the parameters (for Lemma 8.7)
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace CutGraph

variable {H : CutGraph V E}

theorem le_two_pow_sub {n : ℕ} (hn : 32 ≤ n) : n ≤ 2 ^ (n - 27) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : n + 1 - 27 = n - 27 + 1 := by omega
    rw [e, pow_succ]; omega

/-- `2^16 (σ + W) ≤ 2^κ`. -/
theorem size_add_W_le (hH : H.IsValid) : 2 ^ 16 * (H.size + H.W) ≤ 2 ^ H.κ :=
  (Nat.clog_le_iff_le_pow one_lt_two).1 hH.κ₀_le

theorem κ_le (hH : H.IsValid) : H.κ ≤ 2 ^ (H.κ - 27) := le_two_pow_sub hH.κ_ge

/-- `m ≤ K² = 2^12 κ²`, and `m` is a power of two. -/
theorem m_le (hH : H.IsValid) : H.m ≤ 2 ^ 12 * H.κ ^ 2 := by
  have h := hH.κ_ge
  rcases hH.m_eq with h1 | h1 <;> rw [h1]
  · unfold K
    calc 64 * H.κ ≤ 2 ^ 12 * H.κ := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2 ^ 12 * H.κ ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)
  · exact le_of_eq (by unfold K; ring)

theorem m_powTwo (hH : H.IsValid) : ∃ j, H.m = 2 ^ j := by
  obtain ⟨j, hj⟩ := hH.κ_powTwo
  rcases hH.m_eq with h1 | h1
  · exact ⟨6 + j, by rw [h1, K, hj, pow_add]; norm_num⟩
  · exact ⟨(6 + j) * 2, by rw [h1, K, hj, pow_mul, pow_add]; norm_num⟩

theorem m_pos (hH : H.IsValid) : 0 < H.m := by
  obtain ⟨j, hj⟩ := m_powTwo hH
  rw [hj]; positivity

omit [Fintype V] [Fintype E] in
theorem Q₀_eq : H.Q₀ = 2 ^ 32 * H.κ ^ 3 * H.m := by
  unfold Q₀ A Γ K Λ; ring

theorem Q₀_pos (hH : H.IsValid) : 0 < H.Q₀ := by
  have := m_pos hH
  have := hH.κ_ge
  rw [Q₀_eq]; positivity

/-- `κ Q₀ ≤ 2^(6 κ - 59)`. -/
theorem κ_mul_Q₀_le (hH : H.IsValid) : 2 ^ 59 * H.κ * H.Q₀ ≤ 2 ^ (6 * H.κ) := by
  have h := hH.κ_ge
  calc 2 ^ 59 * H.κ * H.Q₀ ≤ 2 ^ 59 * H.κ * (2 ^ 32 * H.κ ^ 3 * (2 ^ 12 * H.κ ^ 2)) := by
        rw [Q₀_eq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (m_le hH))
    _ = 2 ^ 103 * H.κ ^ 6 := by ring
    _ ≤ 2 ^ 103 * (2 ^ (H.κ - 27)) ^ 6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (κ_le hH) 6)
    _ = 2 ^ (103 + (H.κ - 27) * 6) := by rw [← pow_mul, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

/-- `R ≤ 2^(5 κ + 1)`. -/
theorem R_le (hH : H.IsValid) : H.R ≤ 2 ^ (5 * H.κ + 1) := by
  have h := hH.κ_ge
  calc H.R = 2 * (2 ^ 32 * H.κ ^ 3 * H.m) := by rw [R, Q₀_eq]
    _ ≤ 2 * (2 ^ 32 * H.κ ^ 3 * (2 ^ 12 * H.κ ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (m_le hH))
    _ = 2 ^ 45 * H.κ ^ 5 := by ring
    _ ≤ 2 ^ 45 * (2 ^ (H.κ - 27)) ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (κ_le hH) 5)
    _ = 2 ^ (45 + (H.κ - 27) * 5) := by rw [← pow_mul, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

theorem R_pos (hH : H.IsValid) : 0 < H.R := Nat.mul_pos two_pos (Q₀_pos hH)

/-- `Λ ≤ 2^(3 κ)`. -/
theorem Λ_le (hH : H.IsValid) : H.Λ ≤ 2 ^ (3 * H.κ) := by
  have h := hH.κ_ge
  calc H.Λ ≤ 512 * (2 ^ 12 * H.κ ^ 2) := Nat.mul_le_mul_left _ (m_le hH)
    _ = 2 ^ 21 * H.κ ^ 2 := by ring
    _ ≤ 2 ^ 21 * (2 ^ (H.κ - 27)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (κ_le hH) 2)
    _ = 2 ^ (21 + (H.κ - 27) * 2) := by rw [← pow_mul, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

/-- `Λ + 16 + 1 ≤ R`. -/
theorem Λ_add_le (hH : H.IsValid) : H.Λ + 17 ≤ H.R := by
  have h1 := m_pos hH
  have h2 : 1 ≤ H.κ ^ 3 := Nat.one_le_pow _ _ (by have := hH.κ_ge; omega)
  have h3 : H.m ≤ H.κ ^ 3 * H.m := Nat.le_mul_of_pos_left _ h2
  have e : H.R = 2 ^ 33 * (H.κ ^ 3 * H.m) := by rw [R, Q₀_eq]; ring
  rw [e]
  unfold Λ
  omega

/-- The parameter `θ = 1 / (2^59 κ Q₀)` of the box problem. -/
noncomputable def θ (H : CutGraph V E) : ℝ := ((2 ^ 59 * H.κ * H.Q₀ : ℕ) : ℝ)⁻¹

theorem θ_powTwo (hH : H.IsValid) : IsPowTwo H.θ := by
  obtain ⟨j, hj⟩ := hH.κ_powTwo
  obtain ⟨k, hk⟩ := m_powTwo hH
  refine ⟨-((59 + j + (32 + j * 3 + k) : ℕ) : ℤ), ?_⟩
  have e : 2 ^ 59 * H.κ * H.Q₀ = 2 ^ (59 + j + (32 + j * 3 + k)) := by
    rw [Q₀_eq, hj, hk]; ring
  rw [θ, e, zpow_neg, zpow_natCast]
  push_cast
  rfl

theorem le_θ (hH : H.IsValid) : (2 ^ (6 * H.κ))⁻¹ ≤ H.θ := by
  have h := κ_mul_Q₀_le hH
  have h0 : 0 < 2 ^ 59 * H.κ * H.Q₀ :=
    Nat.mul_pos (Nat.mul_pos (by positivity) (by have := hH.κ_ge; omega)) (Q₀_pos hH)
  exact inv_anti₀ (by exact_mod_cast h0) (by exact_mod_cast h)

theorem θ_le (hH : H.IsValid) : H.θ ≤ 1 / 16 := by
  have h1 : 16 ≤ 2 ^ 59 * H.κ * H.Q₀ := by
    have h2 : 1 ≤ H.κ * H.Q₀ := Nat.mul_pos (by have := hH.κ_ge; omega) (Q₀_pos hH)
    rw [mul_assoc]; omega
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast h1)

/-- The error at a test: `2 κ θ 2^19 (R + 1) ≤ 1/128`. -/
theorem error_le (hH : H.IsValid) : 2 * H.κ * H.θ * (2 ^ 19 * (H.R + 1)) ≤ 1 / 128 := by
  have h1 : (1 : ℝ) ≤ H.Q₀ := by exact_mod_cast Q₀_pos hH
  have h2 : (0 : ℝ) < H.κ := by exact_mod_cast (by have := hH.κ_ge; omega : 0 < H.κ)
  have e : 2 * H.κ * H.θ * (2 ^ 19 * (H.R + 1)) = (2 * H.Q₀ + 1) / (2 ^ 39 * H.Q₀) := by
    unfold θ R
    push_cast
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end CutGraph

end MinCostFlowRandomizedNearLinear
