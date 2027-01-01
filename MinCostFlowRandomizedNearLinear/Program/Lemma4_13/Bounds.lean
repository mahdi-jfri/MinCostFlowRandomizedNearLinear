module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9.Bounds
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Steps
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_8.EdgeScale

/-!
# Lemma 4.13: the sizes of the numbers

Part of the paragraph "Precision" of the proof in Section 5.5.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

/-! ## Powers of two -/

theorem up_eq {x : ℝ} {z : ℤ} (h : (2 : ℝ) ^ (z - 1) < x) (h' : x ≤ 2 ^ z) : up x = 2 ^ z := by
  have hx : 0 < x := lt_trans (zpow_pos (by norm_num) _) h
  rw [up, ite_eq_right (not_le.2 hx)]
  congr 1
  have h1 := (Int.le_zpow_iff_clog_le (b := 2) (by norm_num) hx).1 (by exact_mod_cast h')
  have h2 := (Int.zpow_lt_iff_lt_clog (b := 2) (by norm_num) hx).1 (by exact_mod_cast h)
  omega

theorem le_two_pow_size (a : ℕ) : a ≤ 2 ^ Nat.size (a - 1) := by
  have := Nat.lt_size_self (a - 1)
  omega

theorem two_pow_size_lt {a : ℕ} (ha : 1 ≤ a) : 2 ^ Nat.size (a - 1) < 2 * a := by
  rcases Nat.eq_zero_or_pos (Nat.size (a - 1)) with h | h
  · rw [h]
    omega
  · have h1 : 2 ^ (Nat.size (a - 1) - 1) ≤ a - 1 := Nat.lt_size.1 (by omega)
    have h2 : 2 ^ Nat.size (a - 1) = 2 * 2 ^ (Nat.size (a - 1) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h]
    omega

/-- `up (a / 2^m)` for an integer `a ≥ 1`. -/
theorem up_div {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    up ((a : ℝ) / 2 ^ m) = 2 ^ Nat.size (a - 1) / 2 ^ m := by
  have e : (2 : ℝ) ^ ((Nat.size (a - 1) : ℤ) - m) = 2 ^ Nat.size (a - 1) / 2 ^ m := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  rw [← e]
  apply up_eq
  · rw [show (Nat.size (a - 1) : ℤ) - m - 1 = Nat.size (a - 1) - m + -1 by ring,
      zpow_add₀ (by norm_num), e, lt_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ Nat.size (a - 1) < 2 * a := by exact_mod_cast two_pow_size_lt ha
    field_simp
    linarith
  · rw [e]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_two_pow_size a) (by positivity)

theorem clog_eq_size (a : ℕ) : Nat.clog 2 a = Nat.size (a - 1) := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
  have : 0 < 2 ^ k := by positivity
  omega

theorem kappa_eq (h : ℕ) : kappa h = 2 ^ kappaExp h := by rw [kappa, clog_eq_size, kappaExp]

theorem bigQ_eq (h : ℕ) : bigQ h = 2 ^ bigQExp h := by
  have e : 2 ^ 30 * kappa h * bigQ0 h = 2 ^ (68 + 5 * kappaExp h) := by
    rw [bigQ0, kappa_eq]
    ring
  have e' : ∀ i, 4 ^ i = 2 ^ (i * 2) := fun i => by rw [mul_comm, pow_mul]; norm_num
  rw [bigQ, e, bigQExp, e']
  congr 2
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.clog_le_iff_le_pow (by norm_num), e', Nat.pow_le_pow_iff_right (by norm_num)]
  omega

/-- `κ < 512 h`. -/
theorem kappa_lt {h : ℕ} (hh : 1 ≤ h) : 2 ^ kappaExp h < 512 * h := by
  have := two_pow_size_lt (a := 256 * h) (by omega)
  rw [kappaExp]
  omega

theorem le_kappa (h : ℕ) : 256 * h ≤ 2 ^ kappaExp h := le_two_pow_size _

/-- `log κ ≤ h / 4`. -/
theorem kappaExp_le {h : ℕ} (hh : 128 ≤ h) : kappaExp h ≤ h - 100 ∧ 15 ≤ kappaExp h := by
  constructor
  · rw [kappaExp, Nat.size_le]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hh
    have h1 : i < 2 ^ i := Nat.lt_two_pow_self
    have h2 : 128 + i - 100 = 28 + i := by omega
    rw [h2, pow_add]
    omega
  · by_contra h1
    have h2 := le_kappa h
    have h3 : 2 ^ kappaExp h ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-! ## The stored instance -/

/-- The bounds on the data of the augmented instance. -/
structure Bounds (A : StoredInstance) : Prop where
  h_ge : 128 ≤ A.h
  n_pos : 1 ≤ A.n
  n_lt : A.n + 1 ≤ A.k
  k_le : 2 ^ 126 * A.k ≤ 2 ^ A.h
  arc : ∀ e < 2 * A.k, (arcAt A e).1 ≤ A.n ∧ (arcAt A e).2.1 ≤ A.n ∧ (arcAt A e).2.2.1 ≤ 2 ^ A.h ∧
    |(arcAt A e).2.2.2| ≤ 2 ^ A.h

theorem k_eq {n m : ℕ} {A : StoredInstance} {J : FlowInstance (Fin n) (Fin m)}
    (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k) : A.k = J.numArcs := by
  have := Fintype.card_congr num
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe] at this
  rw [FlowInstance.numArcs, Fintype.card_fin]
  omega

theorem vertexNumber_le {n : ℕ} (v : Option (Fin n)) : vertexNumber v ≤ n := by
  cases v with
  | none => exact le_rfl
  | some v => exact v.2.le

theorem arcAt_eq {n m : ℕ} {A : StoredInstance} {J : FlowInstance (Fin n) (Fin m)}
    {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} (hA : A.Stores J num) (i : J.groups ⊕ Fin n × Bool)
    {e : ℕ} (he : e / 2 = num i) : arcAt A e = (vertexNumber (J.augmented.graph.src i),
      vertexNumber (J.augmented.graph.tgt i), J.augmented.capacity i, J.augmented.cost i) := by
  rw [arcAt, he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (num i).2]
  exact hA.arc i

theorem bounds {A : StoredInstance} (hA : A.IsStored) : Bounds A := by
  obtain ⟨n, m, J, num, hn, -, hA⟩ := hA
  have hk := k_eq num
  have h1 := Lemma4_9.le_bigN J
  have hN : J.bigN = 2 ^ A.h := by rw [hA.h_eq]; rfl
  have h2 : 2 ^ 128 ≤ 2 ^ A.h := by rw [← hN]; omega
  have hk2 : J.numArcs = J.groups.card + 2 * n := by rw [FlowInstance.numArcs, Fintype.card_fin]
  rw [Fintype.card_fin] at h1
  refine ⟨(Nat.pow_le_pow_iff_right (by norm_num)).1 h2, by rw [hA.n_eq]; exact hn,
    by rw [hk, hA.n_eq]; omega, by rw [hk, ← hN]; omega, fun e he => ?_⟩
  have he : e / 2 < A.k := by omega
  have hi : e / 2 = num (num.symm ⟨e / 2, he⟩) := by simp
  rw [arcAt_eq hA _ hi]
  have h3 := Lemma4_9.capacity_le_bigN J (num.symm ⟨e / 2, he⟩)
  have h4 := Lemma4_9.abs_cost_le_bigN J (num.symm ⟨e / 2, he⟩)
  rw [hN] at h3 h4
  refine ⟨?_, ?_, by exact_mod_cast h3, by exact_mod_cast h4⟩
  · rw [hA.n_eq]
    exact vertexNumber_le _
  · rw [hA.n_eq]
    exact vertexNumber_le _

section Prices

variable {A : StoredInstance} {j : ℕ} {p : List ℤ}

theorem abs_getD_le {p : List ℤ} {b : ℤ} (hb : 0 ≤ b) (h : ∀ a ∈ p, |a| ≤ b) (v : ℕ) :
    |p.getD v 0| ≤ b := by
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge v p.length with hv | hv
  · rw [List.getElem?_eq_getElem hv]
    exact h _ (List.getElem_mem hv)
  · rw [List.getElem?_eq_none hv]
    simpa using hb

theorem abs_costOf_le (hA : Bounds A) (hj : j ≤ 18 * A.h) (hp : A.IsPrices p) {e : ℕ}
    (he : e < 2 * A.k) : |costOf A j p e| ≤ 2 ^ (62 * A.h) := by
  have h0 := hA.h_ge
  have h1 : |if isPlus e then (arcAt A e).2.2.2 * 2 ^ (17 * A.h) else 0| ≤ 2 ^ (43 * A.h) := by
    split
    · rw [abs_mul, abs_of_nonneg (a := (2 : ℤ) ^ (17 * A.h)) (by positivity)]
      calc |(arcAt A e).2.2.2| * 2 ^ (17 * A.h) ≤ 2 ^ A.h * 2 ^ (17 * A.h) :=
            mul_le_mul_of_nonneg_right (hA.arc e he).2.2.2 (by positivity)
        _ = 2 ^ (18 * A.h) := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ (43 * A.h) := pow_le_pow_right₀ (by norm_num) (by omega)
    · simp
  have h2 := abs_getD_le (by positivity) hp.le (tgtOf A e)
  have h3 := abs_getD_le (by positivity) hp.le (srcOf A e)
  have h4 : |(if isPlus e then (arcAt A e).2.2.2 * 2 ^ (17 * A.h) else 0) -
      (p.getD (tgtOf A e) 0 - p.getD (srcOf A e) 0)| ≤ 4 * 2 ^ (43 * A.h) := by
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  rw [costOf, abs_mul, abs_of_nonneg (a := (2 : ℤ) ^ j) (by positivity)]
  calc _ ≤ 4 * 2 ^ (43 * A.h) * (2 : ℤ) ^ (18 * A.h) :=
        mul_le_mul h4 (pow_le_pow_right₀ (by norm_num) hj) (by positivity) (by positivity)
    _ = 2 ^ (2 + 43 * A.h + 18 * A.h) := by rw [pow_add, pow_add]; norm_num
    _ ≤ 2 ^ (62 * A.h) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem abs_flowOf_le (hA : Bounds A) (hj : j ≤ 18 * A.h) {s : ℤ} (hs : |s| ≤ 2 ^ (62 * A.h))
    {e : ℕ} (he : e < 2 * A.k) : |flowOf A j s e| ≤ 2 ^ (63 * A.h) := by
  have h0 := hA.h_ge
  have h1 : ((arcAt A e).2.2.1 : ℤ) * 2 ^ (j + (12 * A.h - 1)) ≤ 2 ^ (62 * A.h) := by
    calc ((arcAt A e).2.2.1 : ℤ) * 2 ^ (j + (12 * A.h - 1)) ≤ 2 ^ A.h * 2 ^ (j + (12 * A.h - 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (hA.arc e he).2.2.1) (by positivity)
      _ = 2 ^ (A.h + (j + (12 * A.h - 1))) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (0 : ℤ) ≤ ((arcAt A e).2.2.1 : ℤ) * 2 ^ (j + (12 * A.h - 1)) := by positivity
  have h3 : (((-s).toNat : ℕ) : ℤ) ≤ 2 ^ (62 * A.h) := by
    rw [abs_le] at hs
    rw [Int.toNat_eq_max]
    exact max_le (by linarith [hs.1]) (by positivity)
  have h4 : (2 : ℤ) ^ (62 * A.h) ≤ 2 ^ (63 * A.h) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [flowOf, abs_le]
  constructor
  · have : (0 : ℤ) ≤ ((-s).toNat : ℤ) := Int.natCast_nonneg _
    linarith
  · have : (0 : ℤ) ≤ ((-s).toNat : ℤ) := Int.natCast_nonneg _
    linarith

theorem expOf_le (hA : Bounds A) {s : ℤ} (hs : |s| ≤ 2 ^ (62 * A.h)) : expOf A s ≤ 41 * A.h := by
  have h0 := hA.h_ge
  have h1 : s.toNat ≤ 2 ^ (62 * A.h) := by
    have := le_abs_self s
    zify
    rw [Int.toNat_eq_max]
    exact max_le (by linarith) (by positivity)
  have h2 : 2 ^ (22 * A.h) ≤ 2 ^ (62 * A.h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : Nat.size (1 * 2 ^ (22 * A.h) + s.toNat - 1) ≤ 62 * A.h + 1 := by
    rw [Nat.size_le, pow_succ]
    have : 0 < 2 ^ (62 * A.h) := by positivity
    omega
  rw [expOf]
  omega

end Prices

end MinCostFlowRandomizedNearLinear.Lemma4_13
