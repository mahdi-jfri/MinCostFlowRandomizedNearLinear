module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Rows
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7

/-!
# The box problem of the program (for Lemma 8.7)

The program solves the box problem of the paper. `rough_output` is `Rough.exists_rough` with the amounts
written out as `a_e` times the output of Algorithm 5. Its proof is the same.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

section Output

open Matrix Rough

variable {ρ γ : Type*} {χ : ρ → γ → ℝ} {u : ρ → ℕ} [Fintype ρ]

open scoped Classical in
/-- The rough flow is `a_e` times the output of Algorithm 5. -/
theorem rough_output [Fintype γ] {right : ρ → Prop} {ℓ : ℕ} {θ : ℝ} (hχ : ∀ r C, χ r C = 0 ∨ |χ r C| = 1)
    (hℓ : 32 ≤ ℓ) (h1 : 1 ≤ Fintype.card ρ) (h2 : Fintype.card ρ ≤ 2 ^ ℓ)
    (h3 : Fintype.card γ ≤ Fintype.card ρ) (hθ : IsPowTwo θ) (hθ1 : (2 ^ (6 * ℓ))⁻¹ ≤ θ)
    (hθ2 : θ ≤ 1 / 16) (hrow : ∀ r, (Finset.univ.filter fun C => χ r C ≠ 0).card ≤ 2 * ℓ)
    (hu : ∀ r, u r ≤ 2 ^ (10 * ℓ)) (hright : ∀ r, right r → 4 * u r ≤ 2 ^ (8 * ℓ)) :
    (∀ r, |a u r * (box χ u right ℓ θ).output r| ≤ u r) ∧
      (∀ r, OnGrid ((2 ^ (64 * ℓ))⁻¹) (a u r * (box χ u right ℓ θ).output r)) ∧
      (∀ C, |∑ r, χ r C * (a u r * (box χ u right ℓ θ).output r)| ≤
        2 * ℓ * θ * (2 ^ 19 * ∑ r, |χ r C| * u r)) ∧
      ∀ ξ : ρ → ℝ, (∀ r, ξ r = 0 ∨ ((ξ r = 1 ∨ ξ r = -1) ∧
          ξ r * (a u r * (box χ u right ℓ θ).output r) + 1 / 8 ≤ u r)) →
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
  refine ⟨hg, fun r => ?_, fun C => ?_, fun ξ hξ hξ0 => ?_⟩
  · rcases Nat.eq_zero_or_pos (u r) with h | h
    · exact ⟨0, by simp [a_of_zero h]⟩
    · obtain ⟨n, hn⟩ := hgrid r
      refine ⟨2 ^ Nat.clog 2 (2 * u r) * n, ?_⟩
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

end Output

theorem clog_eq_size {n : ℕ} (hn : 0 < n) : Nat.clog 2 n = Nat.size (n - 1) := by
  refine le_antisymm ?_ ?_
  · rw [Nat.clog_le_iff_le_pow one_lt_two]
    have := Nat.lt_size_self (n - 1)
    omega
  · rw [Nat.size_le]
    have := (Nat.clog_le_iff_le_pow one_lt_two (x := n)).1 le_rfl
    omega

variable {X : Raw} {H : CutGraph (Fin X.n) (Fin X.m)} {S : SplitData (Fin X.n)}

/-- The entries of a row of the test matrix in one column. -/
theorem sum_value (l : List (ℕ × Bool)) (f : ℕ → ℕ) (c : ℕ) :
    (((l.map fun a => (a.1, a.2, f a.1)).filter fun a => decide (a.1 = c)).map SparseRows.value).sum =
      ent l c * (2 ^ f c)⁻¹ := by
  induction l with
  | nil => simp [ent]
  | cons a l ih =>
    have h1 : ent (a :: l) c = (if a.1 = c then (if a.2 then (-1 : ℝ) else 1) else 0) + ent l c := by
      unfold ent
      by_cases h : a.1 = c <;> simp [h]
    rw [h1, add_mul, ← ih, List.map_cons, List.filter_cons]
    by_cases h : a.1 = c
    · subst h
      simp only [decide_true, ite_true, List.map_cons, List.sum_cons]
      congr 1
    · simp [h]

namespace Agrees

theorem κ_ge (hA : Agrees X H S) : 32 ≤ X.κ := by rw [hA.κ_eq]; exact hA.hH.κ_ge

theorem D_le (hA : Agrees X H S) : X.D ≤ 2 ^ X.κ := by
  have h := CutGraph.size_add_W_le hA.hH
  unfold CutGraph.size at h
  rw [Fintype.card_fin, Fintype.card_fin] at h
  rw [hA.κ_eq]
  unfold Raw.D
  omega

theorem lga_eq {r : ℕ} (h : 0 < X.u r) : X.lga r = Nat.clog 2 (2 * X.u r) := (clog_eq_size (by omega)).symm

theorem lga_le (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) : X.lga r ≤ 10 * X.κ + 1 := by
  unfold Raw.lga
  rw [Nat.size_le]
  have h1 := hA.u_le hr
  have h2 : 2 ^ (10 * X.κ + 1) = 2 ^ (10 * X.κ) * 2 := pow_succ _ _
  have h3 : 0 < 2 ^ (10 * X.κ) := by positivity
  omega

theorem aa_le (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) : X.aa r ≤ 2 ^ (10 * X.κ + 1) := by
  unfold Raw.aa
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right two_pos (hA.lga_le hr)

/-- `aa` is the number `a_e`. -/
theorem aa_eq (r : ℕ) : (X.aa r : ℝ) = up ((2 * X.u r : ℕ) : ℝ) := by
  unfold Raw.aa
  split_ifs with h
  · rw [h, mul_zero, Nat.cast_zero, up_zero']
  · rw [up_natCast (by omega), lga_eq (by omega)]; push_cast; rfl

/-- The number of which the normalizer is the next power of two. -/
theorem cast_testSum (hA : Agrees X H S) (c : ℕ) :
    (((csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs : ℕ) : ℝ) =
      ∑ r ∈ Finset.range X.D, |ent (X.row r) c| * (X.aa r : ℝ) := by
  have h1 : ((csum X.D X.absRow (fun r => (X.aa r : ℤ)) c : ℤ) : ℝ) =
      ∑ r ∈ Finset.range X.D, |ent (X.row r) c| * (X.aa r : ℝ) := by
    rw [cast_csum]
    exact Finset.sum_congr rfl fun r hr => by rw [hA.ent_absRow (Finset.mem_range.1 hr)]; norm_num
  have h2 : 0 ≤ ∑ r ∈ Finset.range X.D, |ent (X.row r) c| * (X.aa r : ℝ) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← h1, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (h1 ▸ h2)]

theorem testSum_le (hA : Agrees X H S) (c : ℕ) :
    (csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs ≤ 2 ^ (11 * X.κ + 1) := by
  have h1 : (((csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs : ℕ) : ℝ) ≤ ((2 ^ (11 * X.κ + 1) : ℕ) : ℝ) := by
    rw [hA.cast_testSum]
    calc ∑ r ∈ Finset.range X.D, |ent (X.row r) c| * (X.aa r : ℝ)
        ≤ ∑ r ∈ Finset.range X.D, ((2 ^ (10 * X.κ + 1) : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have h2 : (X.aa r : ℝ) ≤ ((2 ^ (10 * X.κ + 1) : ℕ) : ℝ) :=
            Nat.cast_le.2 (hA.aa_le (Finset.mem_range.1 hr))
          rcases ent_values (hA.nodup_row (Finset.mem_range.1 hr)) c with h | h
          · rw [h, abs_zero, zero_mul]; positivity
          · rw [h, one_mul]; exact h2
      _ = ((X.D * 2 ^ (10 * X.κ + 1) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := Nat.cast_le.2 (by
          calc X.D * 2 ^ (10 * X.κ + 1) ≤ 2 ^ X.κ * 2 ^ (10 * X.κ + 1) := Nat.mul_le_mul_right _ hA.D_le
            _ = 2 ^ (11 * X.κ + 1) := by rw [← pow_add]; congr 1; ring)
  exact_mod_cast h1

theorem lgV_le (hA : Agrees X H S) (c : ℕ) : X.lgV c ≤ 11 * X.κ + 17 := by
  unfold Raw.lgV
  have h1 := hA.testSum_le c
  have h2 : Nat.size ((csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs - 1) ≤ 11 * X.κ + 1 := by
    rw [Nat.size_le]
    have : 0 < 2 ^ (11 * X.κ + 1) := by positivity
    omega
  omega

/-- For an entry of a row with positive capacity: `a_e` is at most the sum of its test. -/
theorem aa_le_testSum (hA : Agrees X H S) {r c : ℕ} (hr : r < X.D) (h : ent (X.row r) c ≠ 0) :
    X.aa r ≤ (csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs := by
  have h1 : (X.aa r : ℝ) ≤ (((csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs : ℕ) : ℝ) := by
    rw [hA.cast_testSum]
    have h2 := (ent_values (hA.nodup_row hr) c).resolve_left h
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun r => |ent (X.row r) c| * (X.aa r : ℝ))
      (fun r _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_range.2 hr))
    rw [h2, one_mul]
  exact_mod_cast h1

theorem lga_le_lgV (hA : Agrees X H S) {r c : ℕ} (hr : r < X.D) (hu : 0 < X.u r) (h : ent (X.row r) c ≠ 0) :
    X.lga r ≤ X.lgV c := by
  have h1 := hA.aa_le_testSum hr h
  have h0 : X.aa r = 2 ^ X.lga r := ite_eq_right hu.ne'
  rw [h0] at h1
  unfold Raw.lgV
  have h2 := Nat.lt_size_self ((csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs - 1)
  have h3 : 2 ^ X.lga r ≤ 2 ^ Nat.size ((csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs - 1) := by omega
  have := (Nat.pow_le_pow_iff_right one_lt_two).1 h3
  omega

theorem q_spec (hA : Agrees X H S) : ((2 : ℝ) ^ X.box.q)⁻¹ = H.θ ∧ 2 ^ X.box.q = 2 ^ 59 * X.κ * X.Q := by
  obtain ⟨j, hj⟩ := hA.hH.κ_powTwo
  obtain ⟨k, hk⟩ := CutGraph.m_powTwo hA.hH
  have e : 2 ^ 59 * X.κ * X.Q = 2 ^ (59 + j + (32 + j * 3 + k)) := by
    unfold Raw.Q; rw [hA.κ_eq, hA.rounds_eq, hj, hk]; ring
  have h1 : X.box.q = 59 + j + (32 + j * 3 + k) := by
    change Nat.size (2 ^ 59 * X.κ * X.Q) - 1 = _
    rw [e, Nat.size_pow]; rfl
  have h2 : 2 ^ X.box.q = 2 ^ 59 * X.κ * X.Q := by rw [h1, e]
  refine ⟨?_, h2⟩
  unfold CutGraph.θ
  have h3 : X.Q = H.Q₀ := by have := hA.Q_eq; unfold CutGraph.R at this; omega
  rw [← hA.κ_eq, ← h3, ← h2]
  push_cast; rfl

theorem box_rows_length : X.box.rows.length = X.D := length_tab _ _

theorem sum_box (f : ℕ → ℝ) : ∑ r : Fin X.box.rows.length, f (r : ℕ) = ∑ r ∈ Finset.range X.D, f r := by
  rw [← box_rows_length, Finset.sum_range]

open scoped Classical in
/-- The box problem of the program is the box problem of the paper. -/
theorem toBox_eq (hA : Agrees X H S) : X.box.toBox =
    Rough.box (fun (r : Fin X.box.rows.length) (c : Fin X.box.cols) => ent (X.row r) c)
      (fun r : Fin X.box.rows.length => X.u r) (fun r => X.m + 3 * X.n ≤ (r : ℕ)) X.κ H.θ := by
  have hlt : ∀ r : Fin X.box.rows.length, (r : ℕ) < X.D := fun r => r.2.trans_eq box_rows_length
  have ha : ∀ r : Fin X.box.rows.length, Rough.a (fun r : Fin X.box.rows.length => X.u r) r = X.aa r := fun r =>
    (aa_eq _).symm
  have hhi : ∀ r : Fin X.box.rows.length, (X.hi r : ℝ) / 2 ^ (64 * X.κ) = X.u r / X.aa r := fun r => by
    unfold Raw.hi Raw.aa
    rcases Nat.eq_zero_or_pos (X.u r) with h | h
    · simp [h]
    · rw [ite_eq_right h.ne']
      have h1 : X.lga r ≤ 64 * X.κ := by have := hA.lga_le (hlt r); have := hA.κ_ge; omega
      have h2 : (2 : ℝ) ^ (64 * X.κ) = 2 ^ (64 * X.κ - X.lga r) * 2 ^ X.lga r := by
        rw [← pow_add, Nat.sub_add_cancel h1]
      rw [h2]
      push_cast
      field_simp
  unfold BoxInput.toBox Rough.box
  congr 1
  · -- the matrix
    funext r c
    change (((X.box.rows.getD r []).filter fun a => decide (a.1 = (c : ℕ))).map SparseRows.value).sum = _
    have h1 : X.box.rows.getD r [] = X.mrow r := getD_tab _ _ (hlt r)
    rw [h1, ha]
    unfold Raw.mrow
    rcases Nat.eq_zero_or_pos (X.u r) with h | h
    · rw [ite_eq_left h]
      unfold Raw.aa
      rw [ite_eq_left h]; simp
    · rw [ite_eq_right h.ne', sum_value _ fun c => X.lgV c - X.lga r]
      by_cases h2 : ent (X.row r) c = 0
      · change _ = ent (X.row r) c * (X.aa r : ℝ) / _
        rw [h2]; simp
      · rw [mul_div_assoc]
        congr 1
        have h3 := hA.aa_le_testSum (hlt r) h2
        have h4 : X.aa r = 2 ^ X.lga r := ite_eq_right h.ne'
        have h5 : 0 < 2 ^ X.lga r := by positivity
        have h6 : Rough.norm (fun (r : Fin X.box.rows.length) (c : Fin X.box.cols) => ent (X.row r) c)
            (fun r => X.u r) c = 2 ^ X.lgV c := by
          unfold Rough.norm
          simp only [ha]
          rw [sum_box fun r => |ent (X.row r) c| * (X.aa r : ℝ), ← hA.cast_testSum, up_natCast (by omega),
            clog_eq_size (by omega)]
          unfold Raw.lgV
          rw [pow_add]
        rw [h6, h4]
        have h7 : (2 : ℝ) ^ X.lgV c = 2 ^ (X.lgV c - X.lga r) * 2 ^ X.lga r := by
          rw [← pow_add, Nat.sub_add_cancel (hA.lga_le_lgV (hlt r) h h2)]
        rw [h7]
        push_cast
        field_simp
  · funext r
    change dyadic (64 * X.κ) (tab X.D fun r => -X.hi r) r = -((X.u r : ℝ) / _)
    unfold dyadic
    rw [getD_tab _ _ (hlt r), ha, ← hhi]
    push_cast; ring
  · funext r
    change dyadic (64 * X.κ) (tab X.D X.hi) r = (X.u r : ℝ) / _
    unfold dyadic
    rw [getD_tab _ _ (hlt r), ha, ← hhi]
  · funext r
    change dyadic (64 * X.κ) (tab X.D X.cost) r = _
    unfold dyadic
    rw [getD_tab _ _ (hlt r), ha]
    unfold Raw.cost
    by_cases h : (r : ℕ) < X.m + 3 * X.n
    · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]; simp
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]
      push_cast
      field_simp
  · exact hA.q_spec.1

/-- The costs are at most `2^(8 κ)`. -/
theorem cost_bound (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) (h : X.m + 3 * X.n ≤ r) :
    4 * X.u r ≤ 2 ^ (8 * X.κ) := by
  obtain ⟨v, hv, rfl⟩ : ∃ v < X.n, r = X.m + 3 * X.n + v := ⟨r - (X.m + 3 * X.n), by unfold Raw.D at hr; omega, by omega⟩
  have h1 := hA.u_eq (.inr (.inr (.inr ⟨v, hv⟩)))
  change X.u (X.m + 3 * X.n + v) = _ at h1
  rw [h1, hA.κ_eq]
  exact SplitData.cost_le hA.hH hA.hS _ trivial

theorem card_rows_eq : Fintype.card (Fin X.box.rows.length) = X.D := by
  rw [Fintype.card_fin, box_rows_length]

/-- A column has an entry in a row only if it is listed there. -/
theorem card_ent_le (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) {p : Fin X.box.cols → Prop} [DecidablePred p]
    (hp : ∀ c, p c → ent (X.row r) c ≠ 0) : (Finset.univ.filter p).card ≤ 2 * X.κ := by
  classical
  refine le_trans ?_ (hA.length_row_le hr)
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup (hA.nodup_row hr)]
  refine Finset.card_le_card_of_injOn (fun c => (c : ℕ)) (fun c hc => ?_) (Fin.val_injective.injOn)
  have h1 := hp c (Finset.mem_filter.1 hc).2
  rw [Finset.mem_coe, List.mem_toFinset]
  by_contra h2
  exact h1 (ent_eq_zero fun a ha e => h2 (List.mem_map.2 ⟨a, ha, e⟩))

/-- The hypotheses of the lemmas on the box problem. -/
theorem box_isValid (hA : Agrees X H S) : X.box.IsValid where
  box := by
    classical
    rw [hA.toBox_eq]
    have hlt : ∀ r : Fin X.box.rows.length, (r : ℕ) < X.D := fun r => r.2.trans_eq box_rows_length
    have hn := hA.n_pos
    refine Rough.box_isValid (fun r c => ent_values (hA.nodup_row (hlt r)) c) hA.κ_ge ?_ ?_ ?_
      (CutGraph.θ_powTwo hA.hH) (by rw [hA.κ_eq]; exact CutGraph.le_θ hA.hH) (CutGraph.θ_le hA.hH)
      (fun r => hA.card_ent_le (hlt r) fun c h => h) (fun r => hA.u_le (hlt r)) fun r hr => ?_
    · rw [card_rows_eq]; unfold Raw.D; omega
    · rw [card_rows_eq]; exact hA.D_le
    · rw [card_rows_eq, Fintype.card_fin]; change 2 * X.n ≤ X.D; unfold Raw.D; omega
    · exact hA.cost_bound (hlt r) hr
  rows := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    all_goals
      intro row hrow
      obtain ⟨r, hr, rfl⟩ := mem_tab.1 hrow
      unfold Raw.mrow
      by_cases h : X.u r = 0
      · rw [ite_eq_left h]; simp
      rw [ite_eq_right h]
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hA.col_lt hr b hb
    · rw [List.map_map]; exact hA.nodup_row hr
    · rw [List.length_map]; exact hA.length_row_le hr
    · intro a ha
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      have h1 := hA.lgV_le b.1
      have h2 := hA.κ_ge
      change X.lgV b.1 - X.lga r ≤ 64 * X.κ
      omega
  lo_length := (length_tab _ _).trans (length_tab _ _).symm
  hi_length := (length_tab _ _).trans (length_tab _ _).symm
  c_length := (length_tab _ _).trans (length_tab _ _).symm

/-! ### The rough flow -/

variable {F : BoxInput → List ℤ}

/-- The rough flow on the rows of the network, as real numbers. -/
noncomputable def _root_.MinCostFlowRandomizedNearLinear.SplitProgram.Raw.g (X : Raw) (F : BoxInput → List ℤ)
    (S : SplitData (Fin X.n)) (r : S.Row (Fin X.m)) : ℝ := (X.G F (X.idx S r) : ℝ) / 2 ^ (64 * X.κ)

/-- `F` solves box problems as Algorithm 5 does. -/
def _root_.MinCostFlowRandomizedNearLinear.SplitProgram.Solves (F : BoxInput → List ℤ) : Prop :=
  ∀ X, X.IsValid → (F X).length = X.rows.length ∧
    ∀ i : Fin X.rows.length, dyadic (64 * X.ell) (F X) i = X.toBox.output i

/-- What Lemma 7.1 gives for the rough flow, for all rows of the program. -/
theorem rough_rows (hA : Agrees X H S) (hF : Solves F) :
    (∀ r : Fin X.box.rows.length, |(X.G F r : ℝ) / 2 ^ (64 * X.κ)| ≤ (X.u r : ℝ)) ∧
      (∀ C : Fin X.box.cols, |∑ r : Fin X.box.rows.length, ent (X.row r) C * ((X.G F r : ℝ) / 2 ^ (64 * X.κ))| ≤
        2 * X.κ * H.θ * (2 ^ 19 * ∑ r : Fin X.box.rows.length, |ent (X.row r) C| * (X.u r : ℝ))) ∧
      ∀ ξ : Fin X.box.rows.length → ℝ, (∀ r, ξ r = 0 ∨ ((ξ r = 1 ∨ ξ r = -1) ∧
          ξ r * ((X.G F r : ℝ) / 2 ^ (64 * X.κ)) + 1 / 8 ≤ (X.u r : ℝ))) →
        (∀ C : Fin X.box.cols, ∑ r : Fin X.box.rows.length, ent (X.row r) C * ξ r = 0) →
        -(1 / 2) < ∑ r : Fin X.box.rows.length, if X.m + 3 * X.n ≤ (r : ℕ) then ξ r else 0 := by
  classical
  have hlt : ∀ r : Fin X.box.rows.length, (r : ℕ) < X.D := fun r => r.2.trans_eq box_rows_length
  have hn := hA.n_pos
  let χ := fun (r : Fin X.box.rows.length) (c : Fin X.box.cols) => ent (X.row r) c
  let u := fun r : Fin X.box.rows.length => X.u r
  let right := fun r : Fin X.box.rows.length => X.m + 3 * X.n ≤ (r : ℕ)
  have hout : ∀ r : Fin X.box.rows.length, Rough.a u r * (Rough.box χ u right X.κ H.θ).output r =
      (X.G F r : ℝ) / 2 ^ (64 * X.κ) := fun r => by
    have h1 := (hF X.box hA.box_isValid).2 r
    rw [hA.toBox_eq] at h1
    change Rough.a u r * BoxData.output _ r = _
    refine (congrArg (Rough.a u r * ·) h1.symm).trans ?_
    unfold dyadic Raw.G
    have h2 : Rough.a u r = X.aa r := (aa_eq _).symm
    change Rough.a u r * (((F X.box).getD r 0 : ℝ) / 2 ^ (64 * X.κ)) = _
    rw [h2]; push_cast; ring
  obtain ⟨h1, -, h3, h4⟩ := rough_output (χ := χ) (u := u) (right := right) (ℓ := X.κ) (θ := H.θ)
    (fun r c => ent_values (hA.nodup_row (hlt r)) c) hA.κ_ge
    (by rw [card_rows_eq]; unfold Raw.D; omega) (by rw [card_rows_eq]; exact hA.D_le)
    (by rw [card_rows_eq, Fintype.card_fin]; change 2 * X.n ≤ X.D; unfold Raw.D; omega)
    (CutGraph.θ_powTwo hA.hH) (by rw [hA.κ_eq]; exact CutGraph.le_θ hA.hH) (CutGraph.θ_le hA.hH)
    (fun r => hA.card_ent_le (hlt r) fun c h => h) (fun r => hA.u_le (hlt r))
    fun r hr => hA.cost_bound (hlt r) hr
  simp only [hout] at h1 h3 h4
  refine ⟨h1, h3, fun ξ h h' => (h4 ξ h h').trans_eq (Finset.sum_congr rfl fun r _ => ?_)⟩
  by_cases h : X.m + 3 * X.n ≤ (r : ℕ)
  · rw [ite_eq_left (show right r from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬right r from h), ite_eq_right h]

/-- The rough flow is within the capacities. -/
theorem G_le (hA : Agrees X H S) (hF : Solves F) {r : ℕ} (hr : r < X.D) :
    (X.G F r).natAbs ≤ X.u r * 2 ^ (64 * X.κ) := by
  have h := (hA.rough_rows hF).1 ⟨r, hr.trans_eq box_rows_length.symm⟩
  have hW : (0 : ℝ) < 2 ^ (64 * X.κ) := by positivity
  rw [abs_div, abs_of_pos hW, div_le_iff₀ hW] at h
  have h1 : (((X.G F r).natAbs : ℕ) : ℝ) ≤ ((X.u r * 2 ^ (64 * X.κ) : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs]; push_cast; exact h
  exact_mod_cast h1

/-- **The rough flow** of the program has the properties that the proof of Lemma 8.7 uses. -/
theorem rough_spec (hA : Agrees X H S) (hF : Solves F) :
    (∀ r, |X.g F S r| ≤ S.capR H r) ∧ (∀ r, OnGrid ((2 ^ (64 * H.κ))⁻¹) (X.g F S r)) ∧
      (∀ C : S.nodes, |∑ r, S.chi H r C * X.g F S r| ≤ S.L H C.1 / 128) ∧
      ∀ ξ : S.Row (Fin X.m) → ℝ,
        (∀ r, ξ r = 0 ∨ ((ξ r = 1 ∨ ξ r = -1) ∧ ξ r * X.g F S r + 1 / 8 ≤ S.capR H r)) →
        (∀ C, ∑ r, S.chi H r C * ξ r = 0) → -(1 / 2) < ∑ v, ξ (.inr (.inr (.inr v))) := by
  classical
  have hn := hA.n_pos
  let χ := fun (r : Fin X.box.rows.length) (c : Fin X.box.cols) => ent (X.row r) c
  let u := fun r : Fin X.box.rows.length => X.u r
  obtain ⟨h1, h3, h4⟩ := hA.rough_rows hF
  have hbound : ∀ r < X.D, |(X.G F r : ℝ) / 2 ^ (64 * X.κ)| ≤ X.u r := fun r hr =>
    h1 ⟨r, hr.trans_eq box_rows_length.symm⟩
  refine ⟨fun r => ?_, fun r => ?_, fun C => ?_, fun ξ hξ hξ0 => ?_⟩
  · rw [← hA.u_eq]; exact hbound _ (hA.idx_lt r)
  · exact ⟨X.G F (X.idx S r), by unfold Raw.g; rw [hA.κ_eq]; rfl⟩
  · -- the bound `eq:testerror` of the paper
    have h5 := h3 ⟨X.num C.1, hA.num_lt C.2⟩
    have e1 : ∑ r : Fin X.box.rows.length, χ r ⟨X.num C.1, hA.num_lt C.2⟩ * ((X.G F r : ℝ) / 2 ^ (64 * X.κ)) =
        ∑ r, S.chi H r C * X.g F S r :=
      (sum_box fun r => ent (X.row r) (X.num C.1) * ((X.G F r : ℝ) / 2 ^ (64 * X.κ))).trans
        (hA.sum_col C (fun x => x) rfl fun r => (X.G F r : ℝ) / 2 ^ (64 * X.κ))
    have e2 : ∑ r : Fin X.box.rows.length, |χ r ⟨X.num C.1, hA.num_lt C.2⟩| * (u r : ℝ) =
        ∑ r, |S.chi H r C| * (S.capR H r : ℝ) := by
      refine (sum_box fun r => |ent (X.row r) (X.num C.1)| * (X.u r : ℝ)).trans
        ((hA.sum_col C (fun x => |x|) abs_zero fun r => (X.u r : ℝ)).trans ?_)
      exact Finset.sum_congr rfl fun r _ => by rw [hA.u_eq]
    rw [e1, e2, hA.κ_eq] at h5
    refine h5.trans ?_
    have hθ : 0 ≤ 2 * H.κ * H.θ :=
      mul_nonneg (by positivity) (le_trans (by positivity) (CutGraph.le_θ hA.hH))
    have h6 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (SplitData.boundary_le (H := H) C) (by norm_num : (0 : ℝ) ≤ 2 ^ 19)) hθ
    have h7 := mul_le_mul_of_nonneg_right (CutGraph.error_le hA.hH)
      (Nat.cast_nonneg (S.L H C.1) : (0 : ℝ) ≤ _)
    linarith
  · -- a vector on the rows of the network, with zeros on the other rows
    let ζ : ℕ → ℝ := Function.extend (X.idx S) ξ 0
    have hζ : ∀ r, ζ (X.idx S r) = ξ r := fun r => hA.idx_injective.extend_apply ξ 0 r
    have hζ0 : ∀ i, (¬∃ r, X.idx S r = i) → ζ i = 0 := fun i h => Function.extend_apply' _ _ _ h
    have hdead : ∀ c < 2 * X.n, (∀ v : Fin X.n, c ∉ X.path v) → ζ (X.m + c) = 0 := fun c hc h => by
      refine hζ0 _ fun ⟨r, hr⟩ => ?_
      have h5 := hA.ent_dead h r
      rw [hr, row_link hc] at h5
      simp [ent] at h5
    have h5 := h4 (fun r => ζ r) (fun r => ?_) fun c => ?_
    · refine h5.trans_eq ?_
      refine (sum_box fun r => if X.m + 3 * X.n ≤ r then ζ r else 0).trans ?_
      rw [hA.sum_rows]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have z1 : ∀ e : Fin X.m, (if X.m + 3 * X.n ≤ X.idx S (.inl e) then ζ (X.idx S (.inl e)) else 0) = 0 :=
          fun e => ite_eq_right (by have := e.2; change ¬_ ≤ (e : ℕ); omega)
        have z2 : ∀ C : S.nodes, (if X.m + 3 * X.n ≤ X.idx S (.inr (.inl C)) then ζ (X.idx S (.inr (.inl C)))
            else 0) = 0 := fun C => ite_eq_right (by
          have := hA.num_lt C.2; change ¬_ ≤ X.m + X.num C.1; omega)
        have z3 : ∀ v : Fin X.n, (if X.m + 3 * X.n ≤ X.idx S (.inr (.inr (.inl v))) then
            ζ (X.idx S (.inr (.inr (.inl v)))) else 0) = 0 := fun v => ite_eq_right (by
          have := v.2; change ¬_ ≤ X.m + 2 * X.n + (v : ℕ); omega)
        have z4 : ∀ v : Fin X.n, (if X.m + 3 * X.n ≤ X.idx S (.inr (.inr (.inr v))) then
            ζ (X.idx S (.inr (.inr (.inr v)))) else 0) = ξ (.inr (.inr (.inr v))) := fun v => by
          rw [ite_eq_left (show X.m + 3 * X.n ≤ X.idx S (.inr (.inr (.inr v))) from Nat.le_add_right _ _), hζ]
        simp only [z1, z2, z3, z4, Finset.sum_const_zero, zero_add]
      · intro c hc h
        exact ite_eq_right (by omega)
    · by_cases hr : ∃ r', X.idx S r' = (r : ℕ)
      · obtain ⟨r', hr'⟩ := hr
        have h6 := hξ r'
        rw [← hζ, ← hA.u_eq] at h6
        unfold Raw.g at h6
        rw [hr'] at h6
        exact h6
      · exact .inl (hζ0 _ hr)
    · refine (sum_box fun r => ent (X.row r) c * ζ r).trans ?_
      rw [hA.sum_rows _ fun c' hc' h => by rw [hdead c' hc' h, mul_zero]]
      by_cases hc : ∃ v : Fin X.n, (c : ℕ) ∈ X.path v
      · obtain ⟨v, hv⟩ := hc
        refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (hξ0 ⟨X.node c, hA.node_mem hv⟩)
        rw [hζ, ← hA.ent_idx, hA.num_node hv]
      · exact Finset.sum_eq_zero fun r _ => by rw [hA.ent_dead (not_exists.1 hc), zero_mul]

end Agrees

end SplitProgram

end MinCostFlowRandomizedNearLinear
