module

public import Mathlib.Analysis.Normed.Group.Constructions
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_8
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Cor6_17

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

namespace Estimates

/-! ### Averages over the time -/

/-- `T` is a multiple of `R^-4`. -/
theorem tick_mul_ticks {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : X.tick * X.ticks = X.T := by
  have hε := eps_pos hX
  have h0 := T_arg_pos hX
  have h1 : 1 ≤ 1024 * (X.ell : ℝ) / X.ε := by
    rw [le_div_iff₀ hε]
    have h2 : (1 : ℝ) ≤ X.ell := by
      have h3 : 1 ≤ X.ell := by
        have := hX.h_ge
        unfold ell
        omega
      exact_mod_cast h3
    linarith [hX.ε_range.2]
  have h4 : X.T = ((2 ^ Nat.clog 2 ⌈1024 * (X.ell : ℝ) / X.ε⌉₊ : ℕ) : ℝ) := by
    unfold T up
    rw [ite_eq_right (not_le.2 h0), Int.clog_of_one_le_right 2 h1, zpow_natCast]
    push_cast
    rfl
  generalize Nat.clog 2 ⌈1024 * (X.ell : ℝ) / X.ε⌉₊ = k at h4
  have hR := one_le_bigR X
  have h5 : X.T / X.tick = ((2 ^ k * (2 ^ X.ell) ^ 4 : ℕ) : ℝ) := by
    rw [h4]
    unfold tick bigR
    push_cast
    rw [div_inv_eq_mul]
  have h6 : (X.ticks : ℝ) = X.T / X.tick := by
    unfold ticks
    rw [h5, Nat.floor_natCast]
  rw [h6, mul_div_cancel₀ _ (tick_pos X).ne']

/-- The average over `[0, T]`. -/
noncomputable def mean {R C : Type*} (X : CalcData R C) (f : ℕ → ℝ) : ℝ :=
  X.integral X.ticks f / X.T

theorem mean_add {R C : Type*} (X : CalcData R C) (f g : ℕ → ℝ) :
    mean X (fun n => f n + g n) = mean X f + mean X g := by
  unfold mean integral
  rw [Finset.sum_add_distrib]
  ring

theorem mean_const_mul {R C : Type*} (X : CalcData R C) (c : ℝ) (f : ℕ → ℝ) :
    mean X (fun n => c * f n) = c * mean X f := by
  unfold mean integral
  rw [← Finset.mul_sum]
  ring

theorem mean_sub {R C : Type*} (X : CalcData R C) (f g : ℕ → ℝ) :
    mean X (fun n => f n - g n) = mean X f - mean X g := by
  unfold mean integral
  rw [Finset.sum_sub_distrib]
  ring

theorem mean_sum {R C ι : Type*} (X : CalcData R C) (s : Finset ι) (f : ι → ℕ → ℝ) :
    mean X (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, mean X (f i) := by
  unfold mean integral
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div]

theorem mean_const {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) (c : ℝ) : mean X (fun _ => c) = c := by
  unfold mean integral
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, tick_mul_ticks hX,
    mul_div_cancel_left₀ _ (T_pos hX).ne']

theorem mean_mono {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    mean X f ≤ mean X g :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => h n)
    (tick_pos X).le) (T_pos hX).le

theorem abs_mean_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) (f : ℕ → ℝ) : |mean X f| ≤ mean X fun n => |f n| := by
  unfold mean integral
  rw [abs_div, abs_of_pos (T_pos hX), abs_mul, abs_of_pos (tick_pos X)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (tick_pos X).le) (T_pos hX).le

/-- The row average of Definition 6.18: row `i` gets the values that `z_i` takes, each with its fraction
of the time. -/
theorem exists_rowAverage {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) (z : ℕ → R → ℝ) :
    ∃ A : RowAverage R, ∀ (φ : R → ℝ → ℝ) i, A.avg φ i = mean X fun n => φ i (z n i) := by
  classical
  have key : ∀ (φ : ℝ → ℝ) (i : R),
      ∑ y ∈ (Finset.range X.ticks).image (fun n => z n i),
        X.tick * ((Finset.range X.ticks).filter fun n => z n i = y).card / X.T * φ y =
          mean X fun n => φ (z n i) := fun φ i => by
    unfold mean integral
    rw [Finset.sum_comp φ (fun n => z n i), Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [nsmul_eq_mul]
    ring
  refine ⟨{ args := fun i => (Finset.range X.ticks).image fun n => z n i
            weight := fun i y =>
              X.tick * ((Finset.range X.ticks).filter fun n => z n i = y).card / X.T
            weight_nonneg := fun i y _ =>
              div_nonneg (mul_nonneg (tick_pos X).le (Nat.cast_nonneg _)) (T_pos hX).le
            weight_sum := fun i => ?_ }, fun φ i => key (φ i) i⟩
  have h := key (fun _ => 1) i
  rw [mean_const hX] at h
  simpa using h

/-! ### The mean rates and the mean displays -/

/-- The average of the ideal rates is at most `(17/16) ε`, because the average of the memory rates is
`m(T) / T`. -/
theorem abs_mean_F_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) (x : X.Pos) :
    |mean X fun n => X.F (X.ν Y n) x| ≤ 17 / 16 * X.ε := by
  have hε := eps_pos hX
  have hT := T_pos hX
  have h1 : (mean X fun n => X.rate Y (X.ν Y n) x) = (X.traj Y X.ticks).mem x / X.T := by
    have h2 := mem_eq_add_sum X Y x (Nat.zero_le X.ticks)
    have h3 : (X.traj Y 0).mem x = 0 := rfl
    rw [h2, h3, zero_add, ← Finset.range_eq_Ico]
    rfl
  have h4 : |mean X fun n => X.rate Y (X.ν Y n) x| ≤ X.ε / 32 := by
    rw [h1, abs_div, abs_of_pos hT, div_le_iff₀ hT]
    have h5 := (norm_le_pi_norm (X.traj Y X.ticks).mem x).trans
      ((cor_6_17 hX Y hw).1 X.ticks le_rfl)
    rw [Real.norm_eq_abs] at h5
    have h6 : (1 : ℝ) ≤ X.ell := by
      have h7 : 1 ≤ X.ell := by
        have := hX.h_ge
        unfold ell
        omega
      exact_mod_cast h7
    linarith [ell_le hX]
  have h8 : |mean X fun n => X.rate Y (X.ν Y n) x - X.F (X.ν Y n) x| ≤ 33 / 32 * X.ε := by
    refine (abs_mean_le hX _).trans ?_
    exact (mean_mono hX fun n => (lemma_6_13 hX Y (X.ν Y n)).2.1 x).trans (mean_const hX _).le
  rw [mean_sub] at h8
  have h9 := abs_sub_abs_le_abs_sub (mean X fun n => X.F (X.ν Y n) x)
    (mean X fun n => X.rate Y (X.ν Y n) x)
  rw [abs_sub_comm] at h9
  linarith

/-- The average of `𝒮 ν` is `𝒮 ν̄`. -/
theorem mean_skew (X : CalcData R C) (Y : Rounding X) (x : X.Pos) :
    (mean X fun n => (X.skew *ᵥ X.ν Y n) x) = (X.skew *ᵥ X.avgDisplay Y) x := by
  simp only [mulVec, dotProduct]
  rw [mean_sum]
  exact Finset.sum_congr rfl fun y _ => mean_const_mul X _ _

/-- The average of `U_j` at an output, which is `H² v*_j`. -/
theorem mean_U {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) (j : C) :
    (mean X fun n => X.U (X.ν Y n) (.inr (.inl j))) =
      X.avgDisplay Y (.inr (.inl j)) + (X.skew *ᵥ X.avgDisplay Y) (.inr (.inl j)) + X.r j := by
  have h : ∀ n, X.U (X.ν Y n) (.inr (.inl j)) =
      X.ν Y n (.inr (.inl j)) + (X.skew *ᵥ X.ν Y n) (.inr (.inl j)) + X.r j := fun _ => rfl
  simp only [h]
  rw [mean_add, mean_add, mean_const hX, mean_skew]
  rfl

/-- The value that is rounded in the output, and the output, are within `2 ρ` of the average of
`H² v*`. -/
theorem abs_output_sub_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) (j : C) :
    |X.H ^ 2 * X.output Y j - mean X fun n => X.U (X.ν Y n) (.inr (.inl j))| ≤ 2 * X.ρ := by
  have hH := one_le_H hX
  have h1 : X.H ^ 2 * X.output Y j = X.nearest ((X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y +
      X.rtilde Y) (.inr (.inl j))) := mul_div_cancel₀ _ (by positivity)
  have h2 := abs_nearest_sub_le hX ((X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y +
      X.rtilde Y) (.inr (.inl j)))
  have h3 := Y.r_near j
  have h4 : (X.avgDisplay Y + X.skew *ᵥ X.avgDisplay Y + X.rtilde Y) (.inr (.inl j)) =
      X.avgDisplay Y (.inr (.inl j)) + (X.skew *ᵥ X.avgDisplay Y) (.inr (.inl j)) + Y.r j := rfl
  rw [h1, mean_U hX]
  rw [h4] at h2 ⊢
  rw [abs_le] at h2 h3 ⊢
  have hρ := rho_pos hX
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- A row of `M` has absolute sum at most `L μ`. -/
theorem sum_abs_M_row_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) (i : R) : ∑ j, |X.M i j| ≤ X.L * (2 ^ 16)⁻¹ := by
  classical
  refine sum_abs_le_card _ (fun j => X.M i j ≠ 0) (fun j h => h) (by norm_num)
    (abs_M_le hX i) ?_
  convert hX.row_entries i

/-! ### The three bounds -/

/-- The first bound. -/
theorem first_bound {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) {A : RowAverage R}
    (hA : ∀ (φ : R → ℝ → ℝ) i, A.avg φ i = mean X fun n => φ i (X.arg (X.ν Y n) i)) (j : C) :
    |(X.Mᵀ *ᵥ A.avg fun e z => (X.rule e z).1) j - X.r j| ≤ 4 * X.ε / 3 := by
  have hε := eps_pos hX
  have hH := one_le_H hX
  have h1 : ∀ n, ∑ c, X.extCol (Pi.single j 1) c * X.F (X.ν Y n) (.inr c) =
      X.H ^ 2 * (X.r j - ∑ i, X.M i j * (X.rule i (X.arg (X.ν Y n) i)).1) := fun n => by
    have h2 := (lemma_6_8 hX (X.ν Y n) 0 (Pi.single j 1)).1
    rw [single_one_dotProduct] at h2
    exact h2
  have h3 : ∑ c, X.extCol (Pi.single j 1) c * (mean X fun n => X.F (X.ν Y n) (.inr c)) =
      X.H ^ 2 * (X.r j - (X.Mᵀ *ᵥ A.avg fun e z => (X.rule e z).1) j) := by
    have h4 : (X.Mᵀ *ᵥ A.avg fun e z => (X.rule e z).1) j =
        ∑ i, X.M i j * mean X fun n => (X.rule i (X.arg (X.ν Y n) i)).1 :=
      Finset.sum_congr rfl fun i _ => congrArg (X.M i j * ·) (hA _ i)
    rw [h4]
    simp only [← mean_const_mul]
    rw [← mean_sum, ← mean_sum]
    simp only [h1]
    rw [mean_const_mul, mean_sub, mean_const hX]
  have h5 := ((lemma_6_6 hX).2.2.2 0 (Pi.single j 1)).2
  have h6 : ∑ k, |(Pi.single j 1 : C → ℝ) k| = 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  rw [h6, mul_one] at h5
  have h7 := abs_sum_mul_le _ (fun c => mean X fun n => X.F (X.ν Y n) (.inr c))
    (by linarith : 0 ≤ 17 / 16 * X.ε) h5 fun c => abs_mean_F_le hX Y hw _
  rw [h3, abs_mul, abs_of_nonneg (sq_nonneg X.H)] at h7
  have h8 : X.H ^ 2 * |X.r j - (X.Mᵀ *ᵥ A.avg fun e z => (X.rule e z).1) j| ≤
      X.H ^ 2 * (17 / 16 * (17 / 16 * X.ε)) := by linarith
  have h9 := le_of_mul_le_mul_left h8 (by positivity)
  rw [abs_sub_comm]
  linarith

/-- The second bound. -/
theorem second_bound {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) {A : RowAverage R}
    (hA : ∀ (φ : R → ℝ → ℝ) i, A.avg φ i = mean X fun n => φ i (X.arg (X.ν Y n) i)) (i : R) :
    |A.avg (fun e z => (X.rule e z).2) i - (X.M *ᵥ X.output Y) i| ≤ 64 * X.ε := by
  have hε := eps_pos hX
  have hρ := rho_pos hX
  have hH := one_le_H hX
  have hH2 : 0 < X.H ^ 2 := by positivity
  have h1 : ∀ n, ∑ x, X.extRow (Pi.single i 1) x * X.F (X.ν Y n) (.inl x) =
      ∑ j, X.M i j * X.U (X.ν Y n) (.inr (.inl j)) -
        X.H ^ 2 * (X.rule i (X.arg (X.ν Y n) i)).2 := fun n => by
    have h2 := (lemma_6_8 hX (X.ν Y n) (Pi.single i 1) 0).2
    rw [single_one_dotProduct] at h2
    refine h2.trans ?_
    simp only [Pi.sub_apply, mulVec, dotProduct]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h3 : ∑ x, X.extRow (Pi.single i 1) x * (mean X fun n => X.F (X.ν Y n) (.inl x)) =
      ∑ j, X.M i j * (mean X fun n => X.U (X.ν Y n) (.inr (.inl j))) -
        X.H ^ 2 * A.avg (fun e z => (X.rule e z).2) i := by
    rw [hA]
    simp only [← mean_const_mul]
    rw [← mean_sum, ← mean_sum, ← mean_sub]
    simp only [h1]
  have h5 := ((lemma_6_6 hX).2.2.2 (Pi.single i 1) 0).1
  have h6 : ∑ k, |(Pi.single i 1 : R → ℝ) k| = 1 := by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp
  rw [h6, mul_one] at h5
  have h7 := abs_sum_mul_le _ (fun x => mean X fun n => X.F (X.ν Y n) (.inl x))
    (by linarith : 0 ≤ 17 / 16 * X.ε) h5 fun x => abs_mean_F_le hX Y hw _
  rw [h3] at h7
  -- replace the average of `v*` by the output
  have h8 := abs_sum_mul_le (X.M i) (fun j => X.H ^ 2 * X.output Y j -
    mean X fun n => X.U (X.ν Y n) (.inr (.inl j))) (by linarith : 0 ≤ 2 * X.ρ)
    (sum_abs_M_row_le hX i) (abs_output_sub_le hX Y)
  have h9 : ∑ j, X.M i j * (X.H ^ 2 * X.output Y j -
      mean X fun n => X.U (X.ν Y n) (.inr (.inl j))) = X.H ^ 2 * (X.M *ᵥ X.output Y) i -
        ∑ j, X.M i j * (mean X fun n => X.U (X.ν Y n) (.inr (.inl j))) := by
    simp only [mulVec, dotProduct, mul_sub]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h9] at h8
  have h10 : X.L * (2 ^ 16)⁻¹ * (2 * X.ρ) ≤ X.H ^ 2 * X.ε := by
    have a1 := mul_le_mul_of_nonneg_right (L_le_H_sq hX) hε.le
    have a2 : X.ρ = X.ε / 256 := rfl
    have a3 : 0 ≤ X.L * X.ε := by positivity
    rw [a2]
    linarith
  have h11 := abs_add_le (X.H ^ 2 * (X.M *ᵥ X.output Y) i -
      ∑ j, X.M i j * (mean X fun n => X.U (X.ν Y n) (.inr (.inl j))))
    (∑ j, X.M i j * (mean X fun n => X.U (X.ν Y n) (.inr (.inl j))) -
        X.H ^ 2 * A.avg (fun e z => (X.rule e z).2) i)
  rw [sub_add_sub_cancel, ← mul_sub, abs_mul, abs_of_pos hH2] at h11
  have h12 : 0 ≤ X.H ^ 2 * X.ε := by positivity
  have h13 : X.H ^ 2 * |(X.M *ᵥ X.output Y) i - A.avg (fun e z => (X.rule e z).2) i| ≤
      X.H ^ 2 * (64 * X.ε) := by linarith
  rw [abs_sub_comm]
  exact le_of_mul_le_mul_left h13 hH2

/-- `‖r‖₁ ≤ 2 D L μ`. -/
theorem sum_abs_r_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) :
    ∑ j, |X.r j| ≤ 2 * X.D * (X.L * (2 ^ 16)⁻¹) := by
  have h1 : ∀ j, |X.r j| ≤ ∑ i, |ustar i| * |X.M i j| := fun j => by
    rw [← hw.transpose_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (abs_mul _ _).trans (mul_comm _ _)
  calc ∑ j, |X.r j| ≤ ∑ j, ∑ i, |ustar i| * |X.M i j| := Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ i, |ustar i| * ∑ j, |X.M i j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, |ustar i| * (X.L * (2 ^ 16)⁻¹) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (sum_abs_M_row_le hX i) (abs_nonneg _)
    _ ≤ 2 * X.D * (X.L * (2 ^ 16)⁻¹) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hw.sum_ustar (by positivity)

/-- At the outputs, `𝒮 v` has absolute sum at most that of `v` on the rows, because different outputs
use different roots. -/
theorem sum_abs_skew_output_le {X : CalcData R C} (hX : X.IsValid) (v : X.Pos → ℝ) :
    ∑ j, |(X.skew *ᵥ v) (.inr (.inl j))| ≤ ∑ x, |v (.inl x)| := by
  have h1 : ∀ x : X.Rows, ∑ j, |X.A x (.inl j)| ≤ 1 := fun x => by
    rcases x with i | x
    · have : ∀ j, X.A (.inl i) (.inl j) = 0 := fun _ => rfl
      simp [this]
    · rw [Finset.sum_eq_single x.1.1 (fun j _ hj => ?_) (by simp)]
      · exact (abs_A_le hX _ _).trans (by norm_num)
      · have : X.A (.inr x) (.inl j) = 0 := ite_eq_right fun h : X.IsRoot x j => hj h.1.symm
        rw [this, abs_zero]
  calc ∑ j, |(X.skew *ᵥ v) (.inr (.inl j))| ≤ ∑ j, ∑ x, |X.A x (.inl j)| * |v (.inl x)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [skew_col, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ = ∑ x, (∑ j, |X.A x (.inl j)|) * |v (.inl x)| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ x, |v (.inl x)| := Finset.sum_le_sum fun x _ =>
        mul_le_of_le_one_left (abs_nonneg _) (h1 x)

/-- `H² ‖v̄‖₁` is at most the average of `‖ν‖₁` plus `H² D`. -/
theorem sum_abs_output_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) {ustar : R → ℝ}
    {π : C → ℝ} (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) :
    X.H ^ 2 * ∑ j, |X.output Y j| ≤ (mean X fun n => ∑ x, |X.ν Y n x|) + X.H ^ 2 * X.D := by
  have hρ := rho_pos hX
  have h1 : ∀ j, X.H ^ 2 * |X.output Y j| ≤ |X.avgDisplay Y (.inr (.inl j))| +
      |(X.skew *ᵥ X.avgDisplay Y) (.inr (.inl j))| + |X.r j| + 2 * X.ρ := fun j => by
    have h2 := abs_output_sub_le hX Y j
    rw [mean_U hX] at h2
    have h3 := abs_sub_abs_le_abs_sub (X.H ^ 2 * X.output Y j)
      (X.avgDisplay Y (.inr (.inl j)) + (X.skew *ᵥ X.avgDisplay Y) (.inr (.inl j)) + X.r j)
    have h4 := abs_add_three (X.avgDisplay Y (.inr (.inl j)))
      ((X.skew *ᵥ X.avgDisplay Y) (.inr (.inl j))) (X.r j)
    have h5 : |X.H ^ 2 * X.output Y j| = X.H ^ 2 * |X.output Y j| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg X.H)]
    rw [h5] at h3
    linarith
  have h6 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h6
  have h7 := sum_abs_skew_output_le hX (X.avgDisplay Y)
  have h8 : ∑ x, |X.avgDisplay Y x| ≤ mean X fun n => ∑ x, |X.ν Y n x| := by
    rw [mean_sum]
    exact Finset.sum_le_sum fun x _ => abs_mean_le hX _
  have h9 : ∑ x, |X.avgDisplay Y x| = ∑ x, |X.avgDisplay Y (.inl x)| +
      (∑ j, |X.avgDisplay Y (.inr (.inl j))| + ∑ x, |X.avgDisplay Y (.inr (.inr x))|) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun c : X.Cols => |X.avgDisplay Y (.inr c)|)]
  have h10 : 0 ≤ ∑ x, |X.avgDisplay Y (.inr (.inr x))| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have h11 := sum_abs_r_le hX hw
  have h12 : (Fintype.card C : ℝ) ≤ X.L * X.D := by exact_mod_cast hX.cols_le
  have h13 := mul_le_mul_of_nonneg_right h12 (by linarith : 0 ≤ 2 * X.ρ)
  have h14 := mul_le_mul_of_nonneg_right (L_le_H_sq hX) (Nat.cast_nonneg X.D : (0 : ℝ) ≤ X.D)
  have h15 : X.ρ ≤ 1 / 256 := by
    have : X.ρ = X.ε / 256 := rfl
    linarith [hX.ε_range.2]
  have h16 : (0 : ℝ) ≤ X.L * X.D := by positivity
  have h17 := mul_le_mul_of_nonneg_left h15 h16
  linarith

/-- The third bound. -/
theorem third_bound {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) {A : RowAverage R}
    (hA : ∀ (φ : R → ℝ → ℝ) i, A.avg φ i = mean X fun n => φ i (X.arg (X.ν Y n) i)) :
    ∑ i, A.avg (rowProduct X.M X.rule ustar π) i + X.ε * ∑ j, |X.output Y j| ≤ 128 * X.ε * X.D := by
  have hε := eps_pos hX
  have hT := T_pos hX
  have hH := one_le_H hX
  have hH2 : 0 < X.H ^ 2 := by positivity
  have h1 : ∑ i, A.avg (rowProduct X.M X.rule ustar π) i =
      mean X fun n => ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) := by
    rw [mean_sum]
    exact Finset.sum_congr rfl fun i _ => hA _ i
  have h2 : (mean X fun n => X.H ^ 2 * ∑ i, rowProduct X.M X.rule ustar π i (X.arg (X.ν Y n) i) +
      X.ε * ∑ x, |X.ν Y n x|) ≤ 21 * X.ε * X.H ^ 2 * X.D := by
    unfold mean
    rw [div_le_iff₀ hT]
    exact (cor_6_17 hX Y hw).2.1
  rw [mean_add, mean_const_mul, mean_const_mul, ← h1] at h2
  have h3 := mul_le_mul_of_nonneg_left (sum_abs_output_le hX Y hw) hε.le
  have h4 : 0 ≤ X.H ^ 2 * (X.ε * X.D) := by positivity
  refine le_of_mul_le_mul_left ?_ hH2
  linarith

end Estimates

open Estimates

variable {X : CalcData R C} (hX : X.IsValid)

include hX

variable (Y : Rounding X)

section Potential

variable {ustar : R → ℝ} {π : C → ℝ} (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π)

include hw

set_option linter.unusedSectionVars false in
/-- **Lemma 5.6(a)** (Deterministic price calculation). If a witness exists, then the output `v̄` of
Definition 6.18 and the row average of the trajectory satisfy the three bounds, for every witness. The
row average gives to row `i` the values of `z_i` during `[0, T]`, each with its fraction of the time. -/
theorem lemma_5_6_a :
    ∃ A : RowAverage R,
      (∀ (φ : R → ℝ → ℝ) i, A.avg φ i = X.integral X.ticks (fun n => φ i (X.arg (X.ν Y n) i)) / X.T) ∧
      IsPriceCalculation X.M X.rule X.r X.D X.ε (X.output Y) A := by
  obtain ⟨A, hA⟩ := exists_rowAverage hX fun n i => X.arg (X.ν Y n) i
  exact ⟨A, hA, fun _ _ hw' =>
    ⟨first_bound hX Y hw' hA, second_bound hX Y hw' hA, third_bound hX Y hw' hA⟩⟩

end Potential

end CalcData

end MinCostFlowRandomizedNearLinear
