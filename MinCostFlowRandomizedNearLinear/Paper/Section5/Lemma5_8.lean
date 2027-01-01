module

public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_11
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_12
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_8.EdgeScale

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma5_8

/-- `√E ≤ 1 + E` for `E ≥ 0`. -/
theorem sqrt_le_one_add {E : ℝ} (hE : 0 ≤ E) : √E ≤ 1 + E := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by linarith [sq_nonneg E]⟩

/-- The bound on `u_*` on one edge: `|(Y - X) / a| ≤ 2 √E + E`. -/
theorem abs_idealFlow_edge {Y E s : ℝ} (hY : 0 ≤ Y) (h1 : |s⁻ - Y| ≤ √E) (h2 : 2 * Y * s⁺ ≤ E) :
    |(Y - s⁻) / edgeScale s| ≤ 2 * √E + E := by
  have hs := posPart_nonneg s
  have h0 : s⁺ * s⁻ = 0 := posPart_mul_negPart_eq_zero s
  have h3 : s⁺ * |Y - s⁻| = Y * s⁺ := by
    rw [← abs_of_nonneg hs, ← abs_mul, abs_of_nonneg hs, mul_sub, h0, sub_zero,
      abs_of_nonneg (mul_nonneg hs hY), mul_comm]
  calc |(Y - s⁻) / edgeScale s| = 1 / edgeScale s * |Y - s⁻| := by
        rw [abs_div, abs_of_pos (edgeScale_pos s)]
        ring
    _ ≤ 2 * (1 + s⁺) * |Y - s⁻| :=
        mul_le_mul_of_nonneg_right (one_div_edgeScale_le s) (abs_nonneg _)
    _ = 2 * |s⁻ - Y| + 2 * Y * s⁺ := by
        rw [abs_sub_comm s⁻ Y]
        linear_combination 2 * h3
    _ ≤ 2 * √E + E := by linarith

/-- The bound on `q_*` on one edge: `|a (s + Y - Z)| ≤ 1 + √E + E`. -/
theorem abs_idealPrice_edge {Y Z E s : ℝ} (hZ : 0 ≤ Z) (h1 : |s⁻ - Y| ≤ √E)
    (h2 : Z * errorF s ≤ E) : |edgeScale s * (s + Y - Z)| ≤ 1 + √E + E := by
  have hs := posPart_nonneg s
  have ha := edgeScale_pos s
  have h3 : edgeScale s * s⁺ ≤ 1 := by
    calc edgeScale s * s⁺ ≤ 1 / (1 + s⁺) * (1 + s⁺) :=
          mul_le_mul (edgeScale_le s) (by linarith) hs (one_div_pos.2 (one_add_posPart_pos s)).le
      _ = 1 := one_div_mul_cancel (one_add_posPart_pos s).ne'
  have h4 : edgeScale s * |s⁻ - Y| ≤ √E :=
    (mul_le_of_le_one_left (abs_nonneg _) (edgeScale_le_one s)).trans h1
  have h5 : edgeScale s * Z ≤ E := by
    refine le_trans ?_ h2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((edgeScale_le s).trans (one_div_le_errorF s)) hZ
  have h6 : |s + Y - Z| ≤ s⁺ + |s⁻ - Y| + Z := by
    have h7 : s + Y - Z = s⁺ - (s⁻ - Y) - Z := by linear_combination -posPart_sub_negPart s
    have h8 := abs_le.1 (le_refl |s⁻ - Y|)
    rw [h7, abs_le]
    constructor <;> linarith
  calc |edgeScale s * (s + Y - Z)| = edgeScale s * |s + Y - Z| := by
        rw [abs_mul, abs_of_pos ha]
    _ ≤ edgeScale s * (s⁺ + |s⁻ - Y| + Z) := mul_le_mul_of_nonneg_left h6 ha.le
    _ = edgeScale s * s⁺ + edgeScale s * |s⁻ - Y| + edgeScale s * Z := by ring
    _ ≤ 1 + √E + E := by linarith

/-- A scale is positive, as a power of two. -/
theorem scale_pos {J : FlowInstance V E} {y : SplitEdge J → ℝ}
    {Pstar : SplitVertex J → ℝ} {γ : ℝ} {P : SplitVertex J → ℝ} (h : IsPriceState J y Pstar γ P) :
    0 < γ := by
  obtain ⟨j, hj⟩ := h.powTwo
  rw [hj]
  exact zpow_pos (by norm_num) j

/-- The split graph has `2 k` edges. -/
theorem card_splitEdge (J : FlowInstance V E) : Fintype.card (SplitEdge J) = 2 * J.numArcs := by
  simp only [SplitEdge, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_coe,
    FlowInstance.numArcs]
  ring

/-- If every entry is at most `2 + 3 E_e` in magnitude and `∑ E_e ≤ D / 8`, then the sum of the
magnitudes is at most `4 k + 3 D / 8 ≤ D`. -/
theorem sum_abs_le_bigD (J : FlowInstance V E) {q Er : SplitEdge J → ℝ}
    (hq : ∀ e, |q e| ≤ 2 + 3 * Er e) (hE : ∑ e, Er e ≤ J.bigD / 8) : ∑ e, |q e| ≤ J.bigD := by
  have hD : (J.bigD : ℝ) = 2 ^ 18 * J.numArcs := by
    rw [FlowInstance.bigD]
    push_cast
    norm_num
  have hk : (0 : ℝ) ≤ J.numArcs := Nat.cast_nonneg _
  calc ∑ e, |q e| ≤ ∑ e, (2 + 3 * Er e) := Finset.sum_le_sum fun e _ => hq e
    _ = 4 * J.numArcs + 3 * ∑ e, Er e := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          card_splitEdge, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ J.bigD := by linarith

/-- `q_* = a (s + Y - Z)`. -/
theorem idealPrice_eq (J : FlowInstance V E) (y : SplitEdge J → ℝ) (Pstar P : SplitVertex J → ℝ)
    (γ : ℝ) (e : SplitEdge J) : J.idealPrice Pstar γ P e =
      J.edgeScales γ P e * (J.scaledCost γ P e + γ * y e - γ * J.slack y Pstar e) := by
  simp only [FlowInstance.idealPrice, FlowInstance.scaledCost, FlowInstance.slack,
    Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Part (c): `Mᵀ u_* = r`. -/
theorem transpose_mulVec_idealFlow (J : FlowInstance V E) {y : SplitEdge J → ℝ}
    (hy : J.splitIncidence *ᵥ y = J.splitInflow) (γ : ℝ) (P : SplitVertex J → ℝ) {T : Type}
    (S : T → Finset (SplitVertex J)) :
    (testMatrix J.splitGraph (J.edgeScales γ P) S)ᵀ *ᵥ J.idealFlow y γ P =
      J.missingInflow γ P S := by
  funext j
  set c := testScale J.splitGraph (J.edgeScales γ P) (S j) with hc
  -- `B (Y - X) = γ d - B X`.
  have hB : J.splitIncidence *ᵥ (γ • y - J.trialFlow γ P) =
      γ • J.splitInflow - J.splitIncidence *ᵥ J.trialFlow γ P := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hy]
  have hsum : ∑ e, (J.splitIncidenceᵀ *ᵥ ind (S j)) e * (γ • y - J.trialFlow γ P) e =
      ∑ v ∈ S j, (γ * J.splitInflow v - (J.splitIncidence *ᵥ J.trialFlow γ P) v) := by
    calc ∑ e, (J.splitIncidenceᵀ *ᵥ ind (S j)) e * (γ • y - J.trialFlow γ P) e
        = ind (S j) ⬝ᵥ (J.splitIncidence *ᵥ (γ • y - J.trialFlow γ P)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          rfl
      _ = _ := by
          rw [hB]
          simp [dotProduct, ind, Finset.sum_ite_mem]
  calc ((testMatrix J.splitGraph (J.edgeScales γ P) S)ᵀ *ᵥ J.idealFlow y γ P) j
      = ∑ e, (J.splitIncidenceᵀ *ᵥ ind (S j)) e * (γ • y - J.trialFlow γ P) e / c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have ha : J.edgeScales γ P e ≠ 0 := (edgeScale_pos _).ne'
        change J.edgeScales γ P e * (J.splitIncidenceᵀ *ᵥ ind (S j)) e / c *
          ((γ * y e - J.trialFlow γ P e) / J.edgeScales γ P e) =
          (J.splitIncidenceᵀ *ᵥ ind (S j)) e * (γ * y e - J.trialFlow γ P e) / c
        field_simp
    _ = J.missingInflow γ P S j := by
        rw [← Finset.sum_div, hsum]
        rfl

end Lemma5_8

open Lemma5_8

/-- **Lemma 5.8.** Suppose the error of `P` is at most `D/8`. (a) `N^-19 ≤ a_e ≤ 1/(1+[s_e]₊) ≤ F(s_e)`
and `1/a_e ≤ 2 (1+[s_e]₊)`. (b) `q_* = a (s + Y - Z)`, and `‖u_*‖₁ ≤ D` and `‖q_*‖₁ ≤ D`. (c)
`Mᵀ u_* = r` for every list of tests. -/
theorem lemma_5_8 [Nonempty V] {J : FlowInstance V E} {y : SplitEdge J → ℝ}
    {Pstar : SplitVertex J → ℝ} {γ : ℝ} {P : SplitVertex J → ℝ} (h : IsPriceState J y Pstar γ P)
    (hE : J.error y Pstar γ (J.scaledCost γ P) ≤ J.bigD / 8) :
    (∀ e, ((J.bigN : ℝ) ^ 19)⁻¹ ≤ J.edgeScales γ P e ∧
      J.edgeScales γ P e ≤ 1 / (1 + (J.scaledCost γ P e)⁺) ∧
      1 / (1 + (J.scaledCost γ P e)⁺) ≤ errorF (J.scaledCost γ P e) ∧
      1 / J.edgeScales γ P e ≤ 2 * (1 + (J.scaledCost γ P e)⁺)) ∧
    ((∀ e, J.idealPrice Pstar γ P e =
        J.edgeScales γ P e * (J.scaledCost γ P e + γ * y e - γ * J.slack y Pstar e)) ∧
      ∑ e, |J.idealFlow y γ P e| ≤ J.bigD ∧ ∑ e, |J.idealPrice Pstar γ P e| ≤ J.bigD) ∧
    ∀ (T : Type) (S : T → Finset (SplitVertex J)), (∀ j, IsTest J.splitGraph (S j)) →
      (testMatrix J.splitGraph (J.edgeScales γ P) S)ᵀ *ᵥ J.idealFlow y γ P =
        J.missingInflow γ P S := by
  have hγ := scale_pos h
  have hD0 : (0 : ℝ) ≤ J.bigD := Nat.cast_nonneg _
  have hrange := (lemma_4_12 J h.pair h.balanced h.le_scale h.scale_le h.grounded
    (hE.trans (by linarith))).1
  have hpair := (lemma_4_9 J h.balanced).2.2 y Pstar h.pair
  have hN : (4 : ℝ) ≤ J.bigN := by
    have h1 : J.bigN = 2 ^ J.logN := rfl
    have h2 : 2 ^ 128 * (2 + Fintype.card V + J.numArcs + J.augmented.maxCapacity +
      J.augmented.maxCost + J.augmented.maxInflow) ≤ J.bigN := Nat.le_pow_clog (by norm_num) _
    have h3 : 4 ≤ J.bigN := by omega
    exact_mod_cast h3
  refine ⟨fun e => ⟨?_, edgeScale_le _, one_div_le_errorF _, one_div_edgeScale_le _⟩,
    ⟨idealPrice_eq J y Pstar P γ, ?_, ?_⟩, fun T S _ =>
      transpose_mulVec_idealFlow J h.pair.solution.1 γ P S⟩
  · -- `1 / a ≤ 2 (1 + N^18) ≤ N^19`.
    have ha : 0 < J.edgeScales γ P e := edgeScale_pos _
    have h1 : (J.scaledCost γ P e)⁺ ≤ (J.bigN : ℝ) ^ 18 :=
      sup_le ((le_abs_self _).trans (hrange e)) (by positivity)
    have h2 : (1 : ℝ) ≤ (J.bigN : ℝ) ^ 18 := one_le_pow₀ (by linarith)
    have h3 : 4 * (J.bigN : ℝ) ^ 18 ≤ (J.bigN : ℝ) ^ 19 := by
      rw [pow_succ' _ 18]
      exact mul_le_mul_of_nonneg_right hN (by linarith)
    have h4 : 1 / J.edgeScales γ P e ≤ (J.bigN : ℝ) ^ 19 :=
      (one_div_edgeScale_le _).trans (by linarith)
    rw [one_div] at h4
    exact inv_le_of_inv_le₀ ha h4
  · refine sum_abs_le_bigD J (fun e => ?_) hE
    have h11 := ((lemma_4_11 J h.pair e hγ).1 (J.scaledCost γ P e))
    have hE0 := add_nonneg (add_nonneg h11.1.1 h11.1.2.1) h11.1.2.2
    have h1 := abs_idealFlow_edge (mul_nonneg hγ.le (hpair e).1.1) h11.2.1 h11.2.2
    have h2 := sqrt_le_one_add hE0
    refine h1.trans ?_
    change √(edgeError _ _ _) ≤ 1 + edgeError _ _ _ at h2
    linarith
  · refine sum_abs_le_bigD J (fun e => ?_) hE
    have h11 := ((lemma_4_11 J h.pair e hγ).1 (J.scaledCost γ P e))
    have hE0 := add_nonneg (add_nonneg h11.1.1 h11.1.2.1) h11.1.2.2
    have h3 : γ * J.slack y Pstar e * errorF (J.scaledCost γ P e) ≤
        edgeError (γ * y e) (γ * J.slack y Pstar e) (J.scaledCost γ P e) :=
      le_add_of_nonneg_left (add_nonneg h11.1.1 h11.1.2.1)
    have h1 := abs_idealPrice_edge (mul_nonneg hγ.le (hpair e).2.1) h11.2.1 h3
    have h2 := sqrt_le_one_add hE0
    rw [idealPrice_eq J y Pstar P γ e]
    refine h1.trans ?_
    change √(edgeError _ _ _) ≤ 1 + edgeError _ _ _ at h2
    change 0 ≤ edgeError _ _ _ at hE0
    linarith

end MinCostFlowRandomizedNearLinear
