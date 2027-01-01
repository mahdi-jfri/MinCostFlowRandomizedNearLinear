module

public import MinCostFlowRandomizedNearLinear.Paper.Section7.Lemma7_1
public import MinCostFlowRandomizedNearLinear.Program.Section7.Correct

/-!
# All numbers have `O(ℓ)` bits

The bounds in the paragraph "Running time" of Section 7. The entries of `p` are at most `8 D`, those of
`x` and `ȳ` at most one, and those of `d` stay below `(1 + θ)^T 2 D`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace BoxProgram

open Matrix

section Real

variable {R C : Type*} [Fintype R] [Fintype C] {X : BoxData R C}

/-- `|ϱ| ≤ 2 p`. -/
theorem abs_rho_le (hX : X.IsValid) (t : ℕ) (j : C ⊕ C) :
    |X.passRho (X.stateAt t) j| ≤ 2 * (X.stateAt t).p j := by
  obtain ⟨hp, hx, hb⟩ := X.stateAt_ranges hX t
  have h1 := X.φ_range hX hx j
  have h2 := X.abs_A_transpose_mulVec_le_of_le hX (u := (X.stateAt t).x - (X.stateAt t).ybar)
    zero_le_two (fun i => by
      have h3 := abs_le.1 (hx i)
      have h4 := abs_le.1 (BoxData.InBox.abs_le hX.box hb i)
      rw [Pi.sub_apply, abs_le]; constructor <;> linarith) j
  have h3 := abs_le.1 h2
  norm_num at h3
  rw [BoxData.passRho, abs_mul, abs_of_pos (hp j), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hp j).le
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- `|v| ≤ D`. -/
theorem abs_v_le (hX : X.IsValid) {t : ℕ} (ht : t ≤ X.passes) (i : R) :
    |X.passV (X.stateAt t) i| ≤ X.D := by
  classical
  have hθ := X.θ_pos hX
  have hθ' := hX.θ_le
  obtain ⟨hp, -, -⟩ := X.stateAt_ranges hX t
  have hB : ∀ j, X.B i j ≤ (2 ^ 16)⁻¹ := fun j =>
    (Finset.single_le_sum (f := fun i => X.B i j) (fun i _ => X.B_nonneg i j)
      (Finset.mem_univ i)).trans (X.B_col_sum hX j)
  have h1 : |(X.A *ᵥ X.passRho (X.stateAt t)) i| ≤ (2 ^ 16)⁻¹ * (2 * (8 * X.D)) :=
    calc |(X.A *ᵥ X.passRho (X.stateAt t)) i|
        ≤ ∑ j, |X.A i j * X.passRho (X.stateAt t) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (2 ^ 16)⁻¹ * (2 * (X.stateAt t).p j) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hB j) (abs_rho_le hX t j) (abs_nonneg _) (by positivity)
      _ = (2 ^ 16)⁻¹ * (2 * ∑ j, (X.stateAt t).p j) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
          have := X.sum_p_stateAt_le hX ht
          gcongr
  have hD := X.one_le_D hX
  rw [BoxData.passV, abs_mul, abs_of_pos (by linarith)]
  calc (1 + X.θ) * |(X.A *ᵥ X.passRho (X.stateAt t)) i|
      ≤ 2 * ((2 ^ 16)⁻¹ * (2 * (8 * X.D))) := mul_le_mul (by linarith) h1 (abs_nonneg _) zero_le_two
    _ ≤ X.D := by norm_num; linarith

/-- The entries of `d` after `t` passes. -/
theorem abs_d_le (hX : X.IsValid) {t : ℕ} (ht : t ≤ X.passes) (i : R) :
    |(X.stateAt t).d i| + X.D ≤ (1 + X.θ) ^ t * (2 * X.D) := by
  have hθ := X.θ_pos hX
  have hD := X.one_le_D hX
  induction t with
  | zero =>
    have h1 : |(X.stateAt 0).d i| ≤ 1 := by
      change |X.θ * (2 ^ (8 * X.ell))⁻¹ * X.c i| ≤ 1
      have h4 : (2 ^ (8 * X.ell))⁻¹ * |X.c i| ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hX.cost_le i
      rw [mul_assoc, abs_mul, abs_mul, abs_of_pos hθ,
        abs_of_pos (by positivity : (0 : ℝ) < (2 ^ (8 * X.ell))⁻¹)]
      exact (mul_le_mul (hX.θ_le.trans (by norm_num)) h4 (by positivity) zero_le_one).trans
        (one_mul 1).le
    rw [pow_zero, one_mul]
    linarith
  | succ t ih =>
    have ih := ih (by omega)
    have hv := abs_v_le hX (by omega : t ≤ X.passes) i
    rw [X.stateAt_succ]
    have h1 : |(X.pass (X.stateAt t)).d i| ≤
        (1 + X.θ) * |(X.stateAt t).d i| + X.θ * |X.passV (X.stateAt t) i| := by
      refine (X.abs_toZero_le _).trans ((abs_sub _ _).trans (le_of_eq ?_))
      rw [abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos (by linarith)]
    calc |(X.pass (X.stateAt t)).d i| + X.D
        ≤ (1 + X.θ) * |(X.stateAt t).d i| + X.θ * X.D + X.D := by
          have := mul_le_mul_of_nonneg_left hv hθ.le
          linarith
      _ = (1 + X.θ) * (|(X.stateAt t).d i| + X.D) := by ring
      _ ≤ (1 + X.θ) * ((1 + X.θ) ^ t * (2 * X.D)) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by rw [pow_succ']; ring

/-- `(1 + θ)^T ≤ e^(64 ℓ) ≤ 2^(128 ℓ)`. -/
theorem growth_le (hX : X.IsValid) {t : ℕ} (ht : t ≤ X.passes) :
    (1 + X.θ) ^ t ≤ 2 ^ (128 * X.ell) := by
  have hθ := X.θ_pos hX
  have h1 : (1 + X.θ) ^ t ≤ Real.exp (64 * X.ell) := by
    rw [← X.passes_mul_θ hX, Real.exp_nat_mul]
    exact (pow_le_pow_right₀ (by linarith) ht).trans
      (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp X.θ]) _)
  have h2 : Real.exp (64 * X.ell) = Real.exp 1 ^ (64 * X.ell) := by
    rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
  have h3 : (2 : ℝ) ^ (128 * X.ell) = 4 ^ (64 * X.ell) := by
    rw [show 128 * X.ell = 2 * (64 * X.ell) by ring, pow_mul]; norm_num
  rw [h3]
  refine h1.trans (h2.le.trans (pow_le_pow_left₀ (Real.exp_pos 1).le ?_ _))
  linarith [Real.exp_one_lt_d9]

end Real

/-! ### The stored numbers -/

/-- An entry that stores a number of magnitude at most `2^a` with the unit `2^-e`. -/
theorem size_entry {l : List ℤ} {i e a : ℕ} (h : |dyadic e l i| ≤ 2 ^ a) :
    Nat.size (l.getD i 0).natAbs ≤ a + e + 1 := by
  refine Nat.size_le.2 ?_
  have h1 : ((l.getD i 0).natAbs : ℝ) ≤ 2 ^ (a + e) := by
    rw [Nat.cast_natAbs, Int.cast_abs, getD_eq e, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e), pow_add]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have h2 : (l.getD i 0).natAbs ≤ 2 ^ (a + e) := by exact_mod_cast h1
  exact h2.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))

theorem size_list {l : List ℤ} {B : ℕ} (h : ∀ i < l.length, Nat.size (l.getD i 0).natAbs ≤ B) :
    ∀ z ∈ l, Nat.size z.natAbs ≤ B := fun z hz => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
  have := h i hi
  rwa [List.getD_eq_getElem _ _ hi] at this

variable {n c : ℕ} {X : BoxData (Fin n) (Fin c)} {C : Ctx}

/-- The state at the start of pass `t` has all that the program of a pass needs. -/
theorem goodSt (hX : X.IsValid) (hC : CtxRel X C) (hq : C.q ≤ 6 * C.ell) {t : ℕ}
    (ht : t ≤ X.passes) {s : St} (hs : Rel C s (X.stateAt t))
    (h1 : s.1.length = C.m) (h2 : s.2.1.length = C.n) (h3 : s.2.2.1.length = C.n)
    (h4 : s.2.2.2.length = C.n) : GoodSt 500 C s := by
  obtain ⟨hp, hx, hb⟩ := X.stateAt_ranges hX t
  have hp' : ∀ j, 0 < (X.pass (X.stateAt t)).p j := fun j => by
    rw [← X.stateAt_succ]; exact (X.stateAt_ranges hX (t + 1)).1 j
  have hD : (X.D : ℝ) ≤ 2 ^ X.ell := by exact_mod_cast hX.rows_le
  refine ⟨h1, h2, h3, h4, size_list fun i hi => ?_, size_list fun i hi => ?_,
    size_list fun i hi => ?_, size_list fun i hi => ?_, fun i hi => aVec_pos hC hs.p hp hi,
    fun i hi => aVec_pos hC (pVec_eq hX hC hs hp) hp' hi⟩
  · obtain ⟨j, rfl⟩ := exists_cix (c := c) (i := i) (by rw [← hC.m, ← h1]; exact hi)
    refine (size_entry (e := 64 * C.ell) (a := X.ell + 3) ?_).trans (by rw [hC.ell]; omega)
    rw [← hs.p, abs_of_pos (hp j)]
    have h5 : (X.stateAt t).p j ≤ ∑ j, (X.stateAt t).p j :=
      Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ j)
    have h6 := X.sum_p_stateAt_le hX ht
    rw [pow_add]
    linarith
  · have hi' : i < n := by rw [← hC.n, ← h2]; exact hi
    refine (size_entry (e := 64 * C.ell) (a := 0) ?_).trans (by omega)
    have := hx ⟨i, hi'⟩
    rw [hs.x] at this
    simpa using this
  · have hi' : i < n := by rw [← hC.n, ← h3]; exact hi
    refine (size_entry (e := 64 * C.ell) (a := 0) ?_).trans (by omega)
    have := BoxData.InBox.abs_le hX.box hb ⟨i, hi'⟩
    rw [hs.b] at this
    rw [pow_zero]
    exact this.trans (by norm_num)
  · have hi' : i < n := by rw [← hC.n, ← h4]; exact hi
    refine (size_entry (e := dUnit C) (a := 128 * X.ell + (X.ell + 1)) ?_).trans
      (by rw [dUnit, hC.ell] at *; omega)
    have h5 := abs_d_le hX ht ⟨i, hi'⟩
    rw [hs.d] at h5
    have h6 := X.one_le_D hX
    have h7 : (1 + X.θ) ^ t * (2 * X.D) ≤ 2 ^ (128 * X.ell) * (2 * 2 ^ X.ell) :=
      mul_le_mul (growth_le hX ht) (by linarith) (by positivity) (by positivity)
    have h8 : (2 : ℝ) ^ (128 * X.ell + (X.ell + 1)) = 2 ^ (128 * X.ell) * (2 * 2 ^ X.ell) := by
      rw [pow_add, pow_succ']
    rw [h8]
    linarith

end BoxProgram

end MinCostFlowRandomizedNearLinear
