module

public import Mathlib.Analysis.Normed.Group.Constructions
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_3
public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_6

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

namespace CalcData

namespace Estimates

/-! ### The parameters -/

theorem up_nonneg (x : ℝ) : 0 ≤ up x := by
  unfold up
  split_ifs
  · exact le_rfl
  · positivity

theorem le_up (x : ℝ) : x ≤ up x := by
  unfold up
  split_ifs with h
  · exact h
  · exact_mod_cast Int.self_le_zpow_clog (R := ℝ) (b := 2) one_lt_two x

theorem up_lt {x : ℝ} (hx : 0 < x) : up x < 2 * x := by
  unfold up
  rw [ite_eq_right (not_le.2 hx)]
  have h := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) one_lt_two hx
  rw [zpow_sub_one₀ (by norm_num)] at h
  push_cast at h
  linarith

theorem up_mono {x y : ℝ} (h : x ≤ y) : up x ≤ up y := by
  rcases le_or_gt x 0 with hx | hx
  · have : up x = 0 := ite_eq_left hx
    rw [this]
    exact up_nonneg y
  · unfold up
    rw [ite_eq_right (not_le.2 hx), ite_eq_right (not_le.2 (hx.trans_le h))]
    exact zpow_le_zpow_right₀ one_le_two (Int.clog_mono_right hx h)

theorem eps_pos {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : 0 < X.ε := by
  obtain ⟨j, hj⟩ := hX.ε_powTwo
  rw [hj]
  positivity

theorem rho_pos {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : 0 < X.ρ :=
  div_pos (eps_pos hX) (by norm_num)

theorem one_le_L {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : (1 : ℝ) ≤ X.L := by
  exact_mod_cast hX.L_range.1

theorem one_le_D {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : (1 : ℝ) ≤ X.D := by
  exact_mod_cast hX.D_range.1

theorem D_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : (X.D : ℝ) ≤ 2 ^ X.h := by
  exact_mod_cast hX.D_range.2

theorem one_le_H {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : 1 ≤ X.H :=
  (Real.one_le_sqrt.2 (one_le_L hX)).trans (le_up _)

/-- `L ≤ H²` (Definition 6.1). -/
theorem L_le_H_sq {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (_hX : X.IsValid) : (X.L : ℝ) ≤ X.H ^ 2 := by
  have h : √(X.L : ℝ) ≤ X.H := le_up _
  calc (X.L : ℝ) = √(X.L : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    _ ≤ X.H ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- `H² < 4 L ≤ 4 N` (Definition 6.1). -/
theorem H_sq_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) : X.H ^ 2 ≤ 4 * 2 ^ X.h := by
  have h0 : 0 < √(X.L : ℝ) := Real.sqrt_pos.2 (by linarith [one_le_L hX])
  have h : X.H ≤ 2 * √(X.L : ℝ) := (up_lt h0).le
  have hL : (X.L : ℝ) ≤ 2 ^ X.h := by exact_mod_cast hX.L_range.2
  calc X.H ^ 2 ≤ (2 * √(X.L : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [one_le_H hX]) h 2
    _ = 4 * X.L := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
    _ ≤ 4 * 2 ^ X.h := by linarith

/-- `R` is much larger than `N³`: a form of `R = N^256`. -/
theorem pow_le_bigR {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) :
    2 ^ 64 * (2 ^ X.h * (2 ^ X.h * 2 ^ X.h)) ≤ X.bigR := by
  unfold bigR ell
  rw [← pow_add, ← pow_add, ← pow_add]
  have := hX.h_ge
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem p_mono {R C : Type*} [DecidableEq R] [Fintype C] [DecidableEq C] {X : CalcData R C}
    {x x' : X.Node} (h : X.IsParent x' x) : X.p x ≤ X.p x' := by
  obtain ⟨h1, a, b, h2, h3⟩ := h
  unfold p
  refine up_mono (Real.sqrt_le_sqrt ?_)
  rw [h1]
  unfold RowTree.mass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => sq_nonneg _
  rw [h2]
  rcases h3 with h3 | h3 <;> rw [h3]
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem abs_rhat_le {R C : Type*} [DecidableEq R] [Fintype C] [DecidableEq C]
    {X : CalcData R C} {b : ℝ} (hb : 0 ≤ b) (hr : ∀ j, |X.r j| ≤ b) (x : X.Pos) :
    |X.rhat x| ≤ b := by
  rcases x with x | (j | x)
  · simpa [rhat] using hb
  · exact hr j
  · simpa [rhat] using hb

end Estimates

end CalcData

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

namespace CalcData

namespace Estimates

/-! ### The entries of the enlarged matrix -/

theorem abs_sign_le_one (x : ℝ) : |((SignType.sign x : SignType) : ℝ)| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sign_neg h]
  · simp [h]
  · simp [sign_pos h]

theorem abs_A_input_le {X : CalcData R C} (hX : X.IsValid) (i : R) (c : X.Cols) :
    |X.A (.inl i) c| ≤ 1 / (16 * X.H) := by
  have hH := one_le_H hX
  have h0 : 0 ≤ 1 / (16 * X.H) := by positivity
  rcases c with j | x
  · simpa [A] using h0
  · unfold A
    dsimp only
    split_ifs
    · rw [abs_div, abs_of_pos (show 0 < 16 * X.H by positivity)]
      exact div_le_div_of_nonneg_right (abs_sign_le_one _) (by positivity)
    · simpa using h0

/-- Every entry of `A` is at most `1/16` in magnitude. -/
theorem abs_A_le {X : CalcData R C} (hX : X.IsValid) (x : X.Rows) (c : X.Cols) :
    |X.A x c| ≤ 1 / 16 := by
  rcases x with i | x
  · refine (abs_A_input_le hX i c).trans ?_
    have hH := one_le_H hX
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rcases c with j | x'
  · unfold A
    dsimp only
    split_ifs with h
    · have h1 := (lemma_6_3 hX j).1.2 x h
      have h0 : 0 ≤ X.p x := up_nonneg _
      rw [abs_of_nonneg h0]
      exact h1.trans (by norm_num)
    · norm_num
  · unfold A
    dsimp only
    split_ifs with h1 h2
    · norm_num
    · have h3 := p_mono h2
      have h4 : 0 ≤ X.p x := up_nonneg _
      rw [abs_of_nonneg (div_nonneg h4 (by linarith)), mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right (div_le_one_of_le₀ h3 (h4.trans h3)) (by norm_num)
    · norm_num

/-- A sum with at most `n` nonzero terms of magnitude at most `b`. -/
theorem sum_abs_le_card {ι : Type*} [Fintype ι] (f : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ i, f i ≠ 0 → P i) {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i, |f i| ≤ b)
    (hn : (Finset.univ.filter P).card ≤ n) : ∑ i, |f i| ≤ n * b := by
  have h1 : ∑ i, |f i| = ∑ i with P i, |f i| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    by_contra h
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP i fun h0 => h (by rw [h0, abs_zero])⟩)
  rw [h1]
  calc ∑ i with P i, |f i| ≤ (Finset.univ.filter P).card • b :=
        Finset.sum_le_card_nsmul _ _ _ fun i _ => hf i
    _ ≤ n * b := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb

/-- A row of `A` has absolute sum at most `H`. -/
theorem sum_abs_A_row_le {X : CalcData R C} (hX : X.IsValid) (x : X.Rows) :
    ∑ c, |X.A x c| ≤ X.H := by
  classical
  have hH := one_le_H hX
  obtain ⟨-, -, h1, h2⟩ := (lemma_6_6 hX).1
  rcases x with i | x
  · refine (sum_abs_le_card _ _ (fun c h => h) (by positivity) (abs_A_input_le hX i) (h1 i)).trans ?_
    have hL := L_le_H_sq hX
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have : X.H * (16 * X.H) = 16 * X.H ^ 2 := by ring
    rw [this]
    linarith [sq_nonneg X.H]
  · refine (sum_abs_le_card _ _ (fun c h => h) (by norm_num) (abs_A_le hX (.inr x)) (h2 x)).trans ?_
    norm_num
    linarith

/-- A column of `A` has absolute sum at most `H`. -/
theorem sum_abs_A_col_le {X : CalcData R C} (hX : X.IsValid) (c : X.Cols) :
    ∑ x, |X.A x c| ≤ X.H := by
  classical
  have hH := one_le_H hX
  obtain ⟨-, h1, -⟩ := (lemma_6_6 hX).1
  refine (sum_abs_le_card (fun x => X.A x c) _ (fun x h => h) (by norm_num)
    (fun x => abs_A_le hX x c) (h1 c)).trans ?_
  norm_num
  linarith

theorem skew_row (X : CalcData R C) (v : X.Pos → ℝ) (x : X.Rows) :
    (X.skew *ᵥ v) (.inl x) = ∑ c, X.A x c * v (.inr c) := by
  simp [skew, mulVec, dotProduct, Fintype.sum_sum_type]

theorem skew_col (X : CalcData R C) (v : X.Pos → ℝ) (c : X.Cols) :
    (X.skew *ᵥ v) (.inr c) = -∑ x, X.A x c * v (.inl x) := by
  simp [skew, mulVec, dotProduct, Fintype.sum_sum_type]

theorem abs_sum_mul_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) {a b : ℝ} (hb : 0 ≤ b)
    (hf : ∑ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ a * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf hb)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)

/-- A row of `𝒮` has absolute sum at most `H`. -/
theorem abs_skew_le {X : CalcData R C} (hX : X.IsValid) {v : X.Pos → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ x, |v x| ≤ b) (x : X.Pos) : |(X.skew *ᵥ v) x| ≤ X.H * b := by
  rcases x with x | c
  · rw [skew_row]
    exact abs_sum_mul_le _ _ hb (sum_abs_A_row_le hX x) fun c => hv _
  · rw [skew_col, abs_neg]
    exact abs_sum_mul_le _ _ hb (sum_abs_A_col_le hX c) fun x => hv _

/-! ### The error of the rounded rates -/

/-- `Hz` at an input is the first sum. -/
theorem H_mul_arg {X : CalcData R C} (hX : X.IsValid) (ν : X.Pos → ℝ) (i : R) :
    X.H * X.arg ν i = X.firstSum ν (.inl (.inl i)) :=
  mul_div_cancel₀ _ (by linarith [one_le_H hX])

/-- `U + W = ν + ℒ(ν)`. -/
theorem U_add_W {X : CalcData R C} (hX : X.IsValid) (ν : X.Pos → ℝ) (x : X.Pos) :
    X.U ν x + X.W ν x = X.firstSum ν x := by
  rcases x with (i | x) | c
  · rw [← H_mul_arg hX ν i, ← (hX.isRowRule i).add_eq (X.arg ν i), mul_add]
    simp only [U, W]
  · simp [U, W]
  · simp [U, W]

/-- `Ũ - U` at an input. -/
theorem dU_input {X : CalcData R C} (Y : Rounding X) (ν : X.Pos → ℝ) (i : R) :
    |X.Utilde Y ν (.inl (.inl i)) - X.U ν (.inl (.inl i))| ≤ X.ρ :=
  Y.u_near i _

/-- `Ũ = U` at the row of a node. -/
theorem dU_nodeRow {X : CalcData R C} (Y : Rounding X) (ν : X.Pos → ℝ) (x : X.Node) :
    X.Utilde Y ν (.inl (.inr x)) - X.U ν (.inl (.inr x)) = 0 := by
  simp [Utilde, U, firstSum, rtilde, rhat]

/-- `Ũ - U` at an output. -/
theorem dU_output {X : CalcData R C} (Y : Rounding X) (ν : X.Pos → ℝ) (j : C) :
    |X.Utilde Y ν (.inr (.inl j)) - X.U ν (.inr (.inl j))| ≤ X.ρ := by
  have : X.Utilde Y ν (.inr (.inl j)) - X.U ν (.inr (.inl j)) = Y.r j - X.r j := by
    simp [Utilde, U, firstSum, rtilde, rhat]
  rw [this]
  exact Y.r_near j

/-- `Ũ = U` at the column of a node. -/
theorem dU_nodeCol {X : CalcData R C} (Y : Rounding X) (ν : X.Pos → ℝ) (x : X.Node) :
    X.Utilde Y ν (.inr (.inr x)) - X.U ν (.inr (.inr x)) = 0 := by
  simp [Utilde, U, firstSum, rtilde, rhat]

/-- A sum with one term that can be nonzero. -/
theorem abs_sum_single_le {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (i₀ : ι)
    (h0 : ∀ i, i ≠ i₀ → f i = 0) {b : ℝ} (hf : |f i₀| ≤ 1 / 16) (hg : |g i₀| ≤ b) :
    |∑ i, f i * g i| ≤ b := by
  rw [Finset.sum_eq_single i₀ (fun i _ h => by rw [h0 i h, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), abs_mul]
  have := mul_le_mul hf hg (abs_nonneg _) (by norm_num)
  linarith [(abs_nonneg _).trans hg]

/-- Before the last rounding the error is at most `ρ`. At an input or an output the sum `𝒮 Ũ` is exact.
The sum at a node has at most one inexact term. -/
theorem abs_secondSum_sub_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) (ν : X.Pos → ℝ)
    (x : X.Pos) :
    |(X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x - X.F ν x| ≤ X.ρ := by
  have hρ := rho_pos hX
  have key : (X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x - X.F ν x =
      (X.skew *ᵥ (X.Utilde Y ν - X.U ν)) x + (X.rtilde Y x - X.rhat x) -
        (X.Wtilde Y ν x - X.W ν x) := by
    rw [mulVec_sub]
    simp only [F, Pi.add_apply, Pi.sub_apply]
    ring
  rw [key]
  rcases x with (i | x) | (j | x)
  · have h1 : (X.skew *ᵥ (X.Utilde Y ν - X.U ν)) (.inl (.inl i)) = 0 := by
      rw [skew_row, Fintype.sum_sum_type]
      simp only [Pi.sub_apply, dU_nodeCol, mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun j _ => by simp [A]
    have h2 : X.Wtilde Y ν (.inl (.inl i)) - X.W ν (.inl (.inl i)) =
        -(X.Utilde Y ν (.inl (.inl i)) - X.U ν (.inl (.inl i))) := by
      have h3 := U_add_W hX ν (.inl (.inl i))
      rw [← H_mul_arg hX] at h3
      have h4 : X.Wtilde Y ν (.inl (.inl i)) = X.H * X.arg ν i - X.Utilde Y ν (.inl (.inl i)) := rfl
      rw [h4]
      linarith
    rw [h1, h2]
    simpa [rtilde, rhat] using dU_input Y ν i
  · have h1 : |(X.skew *ᵥ (X.Utilde Y ν - X.U ν)) (.inl (.inr x))| ≤ X.ρ := by
      rw [skew_row, Fintype.sum_sum_type]
      simp only [Pi.sub_apply, dU_nodeCol, mul_zero, Finset.sum_const_zero, add_zero]
      refine abs_sum_single_le _ _ x.1.1 (fun j hj => ?_) (abs_A_le hX _ _) (dU_output Y ν _)
      exact ite_eq_right fun h : X.IsRoot x j => hj h.1.symm
    simpa [rtilde, rhat, Wtilde, W] using h1
  · have h1 : (X.skew *ᵥ (X.Utilde Y ν - X.U ν)) (.inr (.inl j)) = 0 := by
      rw [skew_col, Fintype.sum_sum_type]
      simp only [Pi.sub_apply, dU_nodeRow, mul_zero, Finset.sum_const_zero, add_zero]
      rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun i _ => by simp [A]
    rw [h1]
    simpa [rtilde, rhat, Wtilde, W] using Y.r_near j
  · have h1 : |(X.skew *ᵥ (X.Utilde Y ν - X.U ν)) (.inr (.inr x))| ≤ X.ρ := by
      rw [skew_col, Fintype.sum_sum_type]
      simp only [Pi.sub_apply, dU_nodeRow, mul_zero, Finset.sum_const_zero, add_zero]
      rw [abs_neg]
      by_cases hx : ∃ i, x.1.2 = .leaf i
      · obtain ⟨i₀, hi₀⟩ := hx
        refine abs_sum_single_le (fun i => X.A (.inl i) (.inr x)) _ i₀ (fun i hi => ?_)
          (abs_A_le hX _ _) (dU_input Y ν _)
        refine ite_eq_right fun h => hi ?_
        rw [hi₀] at h
        cases h
        rfl
      · rw [Finset.sum_eq_zero, abs_zero]
        · exact hρ.le
        · intro i _
          have : X.A (.inl i) (.inr x) = 0 := ite_eq_right fun h => hx ⟨i, h⟩
          rw [this, zero_mul]
    simpa [rtilde, rhat, Wtilde, W] using h1

theorem abs_nearest_sub_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    {X : CalcData R C} (hX : X.IsValid) (y : ℝ) :
    |X.nearest y - y| ≤ X.ρ / 2 := by
  have hρ := rho_pos hX
  have h1 : X.nearest y - y = -((y / X.ρ - round (y / X.ρ)) * X.ρ) := by
    unfold nearest
    rw [sub_mul, div_mul_cancel₀ _ hρ.ne']
    ring
  rw [h1, abs_neg, abs_mul, abs_of_pos hρ]
  have := mul_le_mul_of_nonneg_right (abs_sub_round (y / X.ρ)) hρ.le
  linarith

/-- The rate before the pull. -/
noncomputable def ratePre (X : CalcData R C) (Y : Rounding X) (ν : X.Pos → ℝ) (x : X.Pos) : ℝ :=
  X.nearest ((X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x)

theorem rate_eq (X : CalcData R C) (Y : Rounding X) (ν : X.Pos → ℝ) (x : X.Pos) :
    X.rate Y ν x = ratePre X Y ν x - 65 / 64 * X.ε * SignType.sign (ν x) := rfl

/-- Every rate before the pull differs from `F` by at most `4 ρ = ε / 64`. -/
theorem abs_ratePre_sub_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) (ν : X.Pos → ℝ)
    (x : X.Pos) : |ratePre X Y ν x - X.F ν x| ≤ X.ε / 64 := by
  have hρ := rho_pos hX
  have h1 := abs_nearest_sub_le hX ((X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x)
  have h2 := abs_secondSum_sub_le hX Y ν x
  have h3 := abs_sub_le (ratePre X Y ν x)
    ((X.skew *ᵥ X.Utilde Y ν + X.rtilde Y - X.Wtilde Y ν) x) (X.F ν x)
  have h4 : X.ρ = X.ε / 256 := rfl
  unfold ratePre at h3 ⊢
  linarith

theorem pull_dot {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) (ν : X.Pos → ℝ) :
    ν ⬝ᵥ (X.rate Y ν - X.F ν) ≤ -(X.ε * ∑ x, |ν x|) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := abs_ratePre_sub_le hX Y ν x
  have h2 : ν x * (ratePre X Y ν x - X.F ν x) ≤ |ν x| * (X.ε / 64) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h3 : ν x * SignType.sign (ν x) = |ν x| := self_mul_sign (ν x)
  rw [Pi.sub_apply, rate_eq]
  have h4 : ν x * (ratePre X Y ν x - 65 / 64 * X.ε * SignType.sign (ν x) - X.F ν x) =
      ν x * (ratePre X Y ν x - X.F ν x) - 65 / 64 * X.ε * (ν x * SignType.sign (ν x)) := by ring
  rw [h4, h3]
  linarith

theorem abs_rate_sub_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) (ν : X.Pos → ℝ)
    (x : X.Pos) : |X.rate Y ν x - X.F ν x| ≤ 33 / 32 * X.ε := by
  have hε := eps_pos hX
  have h1 := abs_ratePre_sub_le hX Y ν x
  have h2 : |65 / 64 * X.ε * ((SignType.sign (ν x) : SignType) : ℝ)| ≤ 65 / 64 * X.ε := by
    rw [abs_mul, abs_of_pos (show 0 < 65 / 64 * X.ε by linarith)]
    exact mul_le_of_le_one_right (by linarith) (abs_sign_le_one _)
  have h3 := abs_sub (ratePre X Y ν x - X.F ν x) (65 / 64 * X.ε * SignType.sign (ν x))
  rw [rate_eq, sub_right_comm]
  linarith

theorem sum_rate_sq_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) (ν : X.Pos → ℝ) :
    ∑ x, X.rate Y ν x ^ 2 ≤ 2 * ∑ x, X.F ν x ^ 2 + 32 * X.ε ^ 2 * X.H ^ 2 * X.D := by
  have h1 : ∀ x, X.rate Y ν x ^ 2 ≤ 2 * X.F ν x ^ 2 + 2 * (33 / 32 * X.ε) ^ 2 := fun x => by
    have h2 : (X.rate Y ν x - X.F ν x) ^ 2 ≤ (33 / 32 * X.ε) ^ 2 :=
      sq_le_sq' (neg_le_of_abs_le (abs_rate_sub_le hX Y ν x)) (le_of_abs_le (abs_rate_sub_le hX Y ν x))
    linarith [sq_nonneg (X.rate Y ν x - 2 * X.F ν x)]
  have h3 := (lemma_6_6 hX).1.1
  calc ∑ x, X.rate Y ν x ^ 2 ≤ ∑ x, (2 * X.F ν x ^ 2 + 2 * (33 / 32 * X.ε) ^ 2) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = 2 * ∑ x, X.F ν x ^ 2 + Fintype.card X.Pos * (2 * (33 / 32 * X.ε) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * ∑ x, X.F ν x ^ 2 + 6 * X.H ^ 2 * X.D * (2 * (33 / 32 * X.ε) ^ 2) := by
        gcongr
    _ ≤ _ := by
        have h4 : 0 ≤ X.ε ^ 2 * X.H ^ 2 * X.D := by positivity
        linarith

theorem abs_rate_lt {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) (ν : X.Pos → ℝ)
    (hν : ∀ x, |ν x| ≤ X.bigR) (hr : ∀ j, |X.r j| ≤ 2 * X.D) (x : X.Pos) :
    |X.rate Y ν x| < X.bigR ^ 2 := by
  have hH := one_le_H hX
  have hD := one_le_D hX
  have hDN := D_le hX
  have hR := pow_le_bigR hX
  have hHN := H_sq_le hX
  have hN : (1 : ℝ) ≤ 2 ^ X.h := one_le_pow₀ one_le_two
  have hNN : (2 : ℝ) ^ X.h ≤ 2 ^ X.h * (2 ^ X.h * 2 ^ X.h) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hN hN)
  have hDR : 2 * (X.D : ℝ) ≤ X.bigR := by linarith
  have hR0 : 0 < X.bigR := by linarith
  have hHR : X.bigR ≤ X.H * X.bigR := le_mul_of_one_le_left hR0.le hH
  have hHR2 : X.H * X.bigR ≤ X.H ^ 2 * X.bigR := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by linarith) hH
  have hHR1 : X.H ≤ X.H * X.bigR := le_mul_of_one_le_right (by linarith) (by linarith)
  -- the first sum
  have h1 : ∀ x, |X.firstSum ν x| ≤ 3 * (X.H * X.bigR) := fun x => by
    have a1 := abs_skew_le hX hR0.le hν x
    have a2 := abs_rhat_le (by linarith) hr x
    have a3 := abs_add_three (ν x) ((X.skew *ᵥ ν) x) (X.rhat x)
    have a4 : X.firstSum ν x = ν x + (X.skew *ᵥ ν) x + X.rhat x := rfl
    rw [a4]
    linarith [hν x]
  -- the proposals
  have h2 : ∀ x, |X.U ν x| ≤ 4 * (X.H * X.bigR) := fun x => by
    rcases x with (i | x) | c
    · have b1 := (hX.isRowRule i).abs_le (X.arg ν i)
      have b2 : X.H * |X.arg ν i| = |X.firstSum ν (.inl (.inl i))| := by
        rw [← H_mul_arg hX, abs_mul, abs_of_pos (by linarith : 0 < X.H)]
      have b3 : |X.U ν (.inl (.inl i))| = X.H * |(X.rule i (X.arg ν i)).1| := by
        have b5 : X.U ν (.inl (.inl i)) = X.H * (X.rule i (X.arg ν i)).1 := rfl
        rw [b5, abs_mul, abs_of_pos (by linarith : 0 < X.H)]
      have b4 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ X.H)
      rw [b3]
      linarith [h1 (.inl (.inl i))]
    · have := h1 (.inl (.inr x))
      have e : X.U ν (.inl (.inr x)) = X.firstSum ν (.inl (.inr x)) := rfl
      rw [e]
      linarith
    · have := h1 (.inr c)
      have e : X.U ν (.inr c) = X.firstSum ν (.inr c) := rfl
      rw [e]
      linarith
  have h3 : |X.W ν x| ≤ 7 * (X.H * X.bigR) := by
    have e : X.W ν x = X.firstSum ν x - X.U ν x := by linarith [U_add_W hX ν x]
    rw [e]
    linarith [abs_sub (X.firstSum ν x) (X.U ν x), h1 x, h2 x]
  -- the ideal rates
  have h4 : |X.F ν x| ≤ 12 * (X.H ^ 2 * X.bigR) := by
    have a1 := abs_skew_le hX (by linarith) h2 x
    have a2 := abs_rhat_le (by linarith) hr x
    have a3 := abs_sub ((X.skew *ᵥ X.U ν) x + X.rhat x) (X.W ν x)
    have a5 := abs_add_le ((X.skew *ᵥ X.U ν) x) (X.rhat x)
    have a4 : X.F ν x = (X.skew *ᵥ X.U ν) x + X.rhat x - X.W ν x := rfl
    have a6 : X.H * (4 * (X.H * X.bigR)) = 4 * (X.H ^ 2 * X.bigR) := by ring
    rw [a4]
    linarith
  have h5 := abs_rate_sub_le hX Y ν x
  have h6 := abs_sub_abs_le_abs_sub (X.rate Y ν x) (X.F ν x)
  have h7 := hX.ε_range.2
  have h8 : X.H ^ 2 * X.bigR ≤ 4 * 2 ^ X.h * X.bigR := mul_le_mul_of_nonneg_right hHN hR0.le
  have h9 : 2 ^ 64 * 2 ^ X.h * X.bigR ≤ X.bigR * X.bigR :=
    mul_le_mul_of_nonneg_right (by linarith) hR0.le
  have h10 : X.bigR ≤ 2 ^ X.h * X.bigR := le_mul_of_one_le_left hR0.le hN
  rw [sq]
  linarith

end Estimates

open Estimates

variable {X : CalcData R C} (hX : X.IsValid)

include hX

variable (Y : Rounding X)

/-- **Lemma 6.13.** For every `ν`: `νᵀ (ϱ - F) ≤ -ε ‖ν‖₁` and `‖ϱ - F‖_∞ ≤ (33/32) ε`, and
`‖ϱ‖₂² ≤ 2 ‖F‖₂² + 32 ε² H² D`. If `‖ν‖_∞ ≤ R` and `‖r‖_∞ ≤ 2 D`, then `‖ϱ‖_∞ < R²`. -/
theorem lemma_6_13 (ν : X.Pos → ℝ) :
    ν ⬝ᵥ (X.rate Y ν - X.F ν) ≤ -(X.ε * ∑ x, |ν x|) ∧
    (∀ x, |X.rate Y ν x - X.F ν x| ≤ 33 / 32 * X.ε) ∧
    ∑ x, X.rate Y ν x ^ 2 ≤ 2 * ∑ x, X.F ν x ^ 2 + 32 * X.ε ^ 2 * X.H ^ 2 * X.D ∧
    ((∀ x, |ν x| ≤ X.bigR) → (∀ j, |X.r j| ≤ 2 * X.D) → ∀ x, |X.rate Y ν x| < X.bigR ^ 2) :=
  ⟨pull_dot hX Y ν, abs_rate_sub_le hX Y ν, sum_rate_sq_le hX Y ν, abs_rate_lt hX Y ν⟩

end CalcData

end MinCostFlowRandomizedNearLinear
