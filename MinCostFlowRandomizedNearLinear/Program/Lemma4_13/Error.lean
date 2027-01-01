module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_11
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_8
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_10
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_11
public import MinCostFlowRandomizedNearLinear.Paper.Section5.Lemma5_12

/-!
# Lemma 4.13: the error of the new prices

The paragraph "The error" of the proof in Section 5.5. If the tests are good for the ideal change of
prices, then `(u_*, π)` is a witness. If a vector `v` has the bounds of Lemma 5.6(a) for this witness, then
the prices `newPrices` have error at most `D/32`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

open Matrix Lemma5_8 Lemma5_10

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The edge rules of all edges, as row rules. -/
noncomputable def edgeRules (J : FlowInstance V E) (γ : ℝ) (P : SplitVertex J → ℝ) (e : SplitEdge J)
    (z : ℝ) : ℝ × ℝ :=
  ((edgeRule (bigQ J.logN) (J.scaledCost γ P e) z).u, (edgeRule (bigQ J.logN) (J.scaledCost γ P e) z).w)

theorem bigD_eq (J : FlowInstance V E) : (J.bigD : ℝ) = 2 ^ 18 * J.numArcs := by
  rw [FlowInstance.bigD]
  push_cast
  norm_num

theorem mul_calcError (h : ℕ) : (bigQ h : ℝ) * calcError h = (2 ^ 28)⁻¹ := by
  have := one_le_bigQ h
  rw [calcError]
  field_simp

/-- One summand of `J(z)`: it is at least `(E(l - x) / 4 - 1) / Q`, by Lemma 5.11 and `x l ≤ 1`. -/
theorem edgeError_le_rowProduct [Nonempty V] {J : FlowInstance V E} {y : SplitEdge J → ℝ}
    {Pstar : SplitVertex J → ℝ} {γ : ℝ} {P : SplitVertex J → ℝ} (h : IsPriceState J y Pstar γ P)
    {T : Type} [Fintype T] {M : Matrix (SplitEdge J) T ℝ} {π : T → ℝ}
    (hπ : ∀ e, (M *ᵥ π) e = J.idealPrice Pstar γ P e / bigQ J.logN) (e : SplitEdge J) (z : ℝ) :
    let v := edgeRule (bigQ J.logN) (J.scaledCost γ P e) z
    0 ≤ edgeError (γ * y e) (γ * J.slack y Pstar e) (v.l - v.x) ∧
    edgeError (γ * y e) (γ * J.slack y Pstar e) (v.l - v.x) ≤
      4 * (bigQ J.logN * rowProduct M (edgeRules J γ P) (J.idealFlow y γ P) π e z + 1) := by
  intro v
  obtain ⟨h1, h2⟩ := lemma_5_11 h e z
  obtain ⟨-, -, -, h3, -⟩ := edgeRule_spec (one_le_bigQ J.logN) (J.scaledCost γ P e) z
  obtain ⟨g1, g2, g3⟩ := ((lemma_4_11 J h.pair e (scale_pos h)).1 (v.l - v.x)).1
  refine ⟨add_nonneg (add_nonneg g1 g2) g3, ?_⟩
  rw [rowProduct, hπ]
  change _ ≤ 4 * (bigQ J.logN * ((v.u - _) * (v.w - _)) + 1)
  rw [← mul_assoc]
  change v.x * v.l ≤ 1 at h3
  change _ + v.x * v.l = _ at h1
  change edgeError _ _ (v.l - v.x) / 4 ≤ _ at h2
  linarith

/-- `(u_*, π' / Q)` is a witness, if `M π' = q_*` and `‖π'‖₁ ≤ (Q/2) ‖q_*‖₁`. -/
theorem isWitness [Nonempty V] {J : FlowInstance V E} {y : SplitEdge J → ℝ}
    {Pstar : SplitVertex J → ℝ} {γ : ℝ} {P : SplitVertex J → ℝ} (h : IsPriceState J y Pstar γ P)
    (hE : J.error y Pstar γ (J.scaledCost γ P) ≤ J.bigD / 8) {T : Type} [Fintype T]
    {S : T → Finset (SplitVertex J)} (hS : ∀ j, IsTest J.splitGraph (S j)) {π' : T → ℝ}
    (hπ : testMatrix J.splitGraph (J.edgeScales γ P) S *ᵥ π' = J.idealPrice Pstar γ P)
    (hsum : ∑ j, |π' j| ≤ bigQ J.logN / 2 * ∑ e, |J.idealPrice Pstar γ P e|) :
    (∀ e, (testMatrix J.splitGraph (J.edgeScales γ P) S *ᵥ fun j => π' j / bigQ J.logN) e =
      J.idealPrice Pstar γ P e / bigQ J.logN) ∧
    IsWitness (testMatrix J.splitGraph (J.edgeScales γ P) S) (edgeRules J γ P)
      (J.missingInflow γ P S) J.bigD (calcError J.logN) (J.idealFlow y γ P)
      fun j => π' j / bigQ J.logN := by
  have hQ := one_le_bigQ J.logN
  have hQ0 : (0 : ℝ) < bigQ J.logN := by linarith
  obtain ⟨-, ⟨-, hu, hq⟩, hr⟩ := lemma_5_8 h hE
  have hD0 : (0 : ℝ) ≤ J.bigD := Nat.cast_nonneg _
  have hM : ∀ e, (testMatrix J.splitGraph (J.edgeScales γ P) S *ᵥ fun j => π' j / bigQ J.logN) e =
      J.idealPrice Pstar γ P e / bigQ J.logN := fun e => by
    rw [← hπ]
    simp only [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  refine ⟨hM, hr T S hS, by linarith, ?_, fun z => ?_⟩
  · calc ∑ j, |π' j / bigQ J.logN| = (∑ j, |π' j|) / bigQ J.logN := by
          simp only [abs_div, abs_of_pos hQ0, Finset.sum_div]
      _ ≤ (bigQ J.logN / 2 * J.bigD) / bigQ J.logN := by
          refine div_le_div_of_nonneg_right (hsum.trans ?_) hQ0.le
          exact mul_le_mul_of_nonneg_left hq (by linarith)
      _ = J.bigD / 2 := by field_simp
      _ ≤ J.bigD := by linarith
  · -- Every row is at least `-1/Q`.
    have h1 : ∀ e, -(1 / (bigQ J.logN : ℝ)) ≤ rowProduct
        (testMatrix J.splitGraph (J.edgeScales γ P) S) (edgeRules J γ P) (J.idealFlow y γ P)
        (fun j => π' j / bigQ J.logN) e (z e) := fun e => by
      obtain ⟨g1, g2⟩ := edgeError_le_rowProduct h hM e (z e)
      have g3 := g1.trans g2
      rw [neg_le_iff_add_nonneg, ← mul_le_mul_iff_right₀ hQ0, mul_zero, mul_add,
        mul_one_div_cancel hQ0.ne']
      linarith
    have h2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h1 e
    refine le_trans ?_ h2
    rw [Finset.sum_const, Finset.card_univ, card_splitEdge, nsmul_eq_mul, bigD_eq, calcError]
    push_cast
    have h3 : (0 : ℝ) ≤ J.numArcs / bigQ J.logN := by positivity
    have h4 : (2 : ℝ) ^ 14 * ((2 ^ 28)⁻¹ / bigQ J.logN) * (2 ^ 18 * J.numArcs) =
        16 * (J.numArcs / bigQ J.logN) := by ring
    have h5 : (2 : ℝ) * J.numArcs * -(1 / bigQ J.logN) = -2 * (J.numArcs / bigQ J.logN) := by ring
    rw [h4, h5]
    linarith

theorem incidence_transpose_mulVec {W A : Type*} [Fintype W] [DecidableEq W]
    (G : DirectedMultigraph W A) (P : W → ℝ) (e : A) :
    ((incidence G)ᵀ *ᵥ P) e = P (G.tgt e) - P (G.src e) := by
  simp [incidence, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

theorem testMatrix_apply {W A T : Type*} [Fintype W] [DecidableEq W] [Fintype A]
    (G : DirectedMultigraph W A) (a : A → ℝ) (S : T → Finset W) (e : A) (j : T) :
    testMatrix G a S e j = a e * (ind (S j) (G.tgt e) - ind (S j) (G.src e)) / testScale G a (S j) := by
  rw [testMatrix, incidence_transpose_mulVec]

/-- The new scaled reduced costs: `s' = s - (1 - α) Q (M v) / a`. -/
theorem scaledCost_newPrices (J : FlowInstance V E) {γ : ℝ} (hγ : 0 < γ) (P : SplitVertex J → ℝ)
    {T : Type} [Fintype T] (S : T → Finset (SplitVertex J)) (v : T → ℝ) (e : SplitEdge J) :
    J.scaledCost γ (J.newPrices γ P S v) e = J.scaledCost γ P e -
      (1 - moveRest) * bigQ J.logN *
        (testMatrix J.splitGraph (J.edgeScales γ P) S *ᵥ v) e / J.edgeScales γ P e := by
  have ha : J.edgeScales γ P e ≠ 0 := (edgeScale_pos _).ne'
  have hM : (testMatrix J.splitGraph (J.edgeScales γ P) S *ᵥ v) e / J.edgeScales γ P e =
      ∑ j, v j / testScale J.splitGraph (J.edgeScales γ P) (S j) *
        (ind (S j) (J.splitGraph.tgt e) - ind (S j) (J.splitGraph.src e)) := by
    simp only [mulVec, dotProduct, testMatrix_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  simp only [FlowInstance.scaledCost, FlowInstance.splitIncidence, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, incidence_transpose_mulVec, FlowInstance.newPrices]
  rw [mul_div_assoc ((1 - moveRest) * (bigQ J.logN : ℝ)), hM]
  simp only [mul_sub, Finset.sum_sub_distrib]
  field_simp
  ring

/-- **The error of the new prices.** If `v` has the bounds of Lemma 5.6(a) for the witness of `isWitness`,
then the new prices have error at most `D/32`. -/
theorem error_newPrices_le [Nonempty V] {J : FlowInstance V E} {y : SplitEdge J → ℝ}
    {Pstar : SplitVertex J → ℝ} {γ : ℝ} {P : SplitVertex J → ℝ} (h : IsPriceState J y Pstar γ P)
    (hE : J.error y Pstar γ (J.scaledCost γ P) ≤ J.bigD / 8) {T : Type} [Fintype T]
    {S : T → Finset (SplitVertex J)} (hS : ∀ j, IsTest J.splitGraph (S j)) {π' : T → ℝ}
    (hπ : testMatrix J.splitGraph (J.edgeScales γ P) S *ᵥ π' = J.idealPrice Pstar γ P)
    (hsum : ∑ j, |π' j| ≤ bigQ J.logN / 2 * ∑ e, |J.idealPrice Pstar γ P e|)
    {v : T → ℝ} {A : RowAverage (SplitEdge J)}
    (hv : IsPriceCalculation (testMatrix J.splitGraph (J.edgeScales γ P) S) (edgeRules J γ P)
      (J.missingInflow γ P S) J.bigD (calcError J.logN) v A) :
    J.error y Pstar γ (J.scaledCost γ (J.newPrices γ P S v)) ≤ J.bigD / 32 := by
  obtain ⟨hM, hw⟩ := isWitness h hE hS hπ hsum
  obtain ⟨-, hw2, hw3⟩ := hv _ _ hw
  have hQ := one_le_bigQ J.logN
  have hγ := scale_pos h
  have hQε := mul_calcError J.logN
  set Q : ℝ := ((bigQ J.logN : ℕ) : ℝ) with hQdef
  set ε := calcError J.logN with hε
  have hQ0 : 0 < Q := by linarith
  have hε0 : 0 < ε := by rw [hε, calcError]; positivity
  have hD := bigD_eq J
  have hk : (0 : ℝ) ≤ J.numArcs := Nat.cast_nonneg _
  -- the averages of `l - x`
  let d : SplitEdge J → ℝ → ℝ := fun e z =>
    (edgeRule Q (J.scaledCost γ P e) z).l - (edgeRule Q (J.scaledCost γ P e) z).x
  let Er : SplitEdge J → ℝ → ℝ := fun e => edgeError (γ * y e) (γ * J.slack y Pstar e)
  have hconv : ∀ e, ConvexOn ℝ Set.univ (Er e) := fun e => (lemma_4_11 J h.pair e hγ).2.1.2
  -- the error at the averages, by convexity and Lemma 5.11
  have h1 : ∑ e, Er e (A.avg d e) ≤ (2 ^ 14)⁻¹ * J.bigD := by
    have g1 : ∀ e, Er e (A.avg d e) ≤ 4 * (Q * A.avg (rowProduct
        (testMatrix J.splitGraph (J.edgeScales γ P) S) (edgeRules J γ P) (J.idealFlow y γ P)
        fun j => π' j / Q) e + 1) := fun e => by
      calc Er e (A.avg d e) ≤ ∑ z ∈ A.args e, A.weight e z * Er e (d e z) := by
            have := (hconv e).map_sum_le (t := A.args e) (w := A.weight e) (p := d e)
              (A.weight_nonneg e) (A.weight_sum e) fun _ _ => Set.mem_univ _
            simp only [smul_eq_mul] at this
            exact this
        _ ≤ ∑ z ∈ A.args e, A.weight e z * (4 * (Q * rowProduct
              (testMatrix J.splitGraph (J.edgeScales γ P) S) (edgeRules J γ P) (J.idealFlow y γ P)
              (fun j => π' j / Q) e z + 1)) :=
            Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
              (edgeError_le_rowProduct h hM e z).2 (A.weight_nonneg e z hz)
        _ = ∑ z ∈ A.args e, (4 * Q * (A.weight e z * rowProduct
              (testMatrix J.splitGraph (J.edgeScales γ P) S) (edgeRules J γ P) (J.idealFlow y γ P)
              (fun j => π' j / Q) e z) + 4 * A.weight e z) :=
            Finset.sum_congr rfl fun z _ => by ring
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A.weight_sum,
              RowAverage.avg]
            ring
    have g2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => g1 e
    have g3 : 0 ≤ ε * ∑ j, |v j| := mul_nonneg hε0.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine g2.trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, card_splitEdge, nsmul_eq_mul]
    push_cast
    have g4 := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right g3).trans hw3) hQ0.le
    have g5 : Q * (128 * ε * J.bigD) = 128 * (2 ^ 28)⁻¹ * J.bigD := by
      rw [← hQε]
      ring
    rw [g5] at g4
    rw [hD] at g4 ⊢
    norm_num at g4 ⊢
    linarith
  -- the difference of `w` and `M v`, as a change of `s`
  let α := moveRest
  have hα : α = (2 ^ 16)⁻¹ := rfl
  have hα0 : 0 < α := by rw [hα]; positivity
  have hα1 : 0 ≤ 1 - α := by rw [hα]; norm_num
  let wbar := A.avg fun e z => (edgeRules J γ P e z).2
  let Mv := testMatrix J.splitGraph (J.edgeScales γ P) S *ᵥ v
  let δ : SplitEdge J → ℝ := fun e => (1 - α) * Q * (wbar e - Mv e) / (α * J.edgeScales γ P e)
  have hδ : ∀ e, |δ e| ≤ (1 + (J.scaledCost γ P e)⁺) / 16 := fun e => by
    have ha : 0 < J.edgeScales γ P e := edgeScale_pos _
    have g1 : |δ e| ≤ Q * (64 * ε) / (α * J.edgeScales γ P e) := by
      rw [abs_div, abs_of_pos (mul_pos hα0 ha), abs_mul, abs_mul, abs_of_pos hQ0, abs_of_nonneg hα1]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hα0 ha).le
      refine mul_le_mul ?_ (hw2 e) (abs_nonneg _) hQ0.le
      exact mul_le_of_le_one_left hQ0.le (by linarith)
    have g2 : Q * (64 * ε) / (α * J.edgeScales γ P e) = 1 / 64 * (1 / J.edgeScales γ P e) := by
      have : Q * (64 * ε) = 64 * (2 ^ 28)⁻¹ := by rw [← hQε]; ring
      rw [this, hα]
      field_simp
      norm_num
    have g3 := one_div_edgeScale_le (J.scaledCost γ P e)
    have g4 := one_add_posPart_pos (J.scaledCost γ P e)
    change 1 / J.edgeScales γ P e ≤ _ at g3
    rw [g2] at g1
    linarith
  have h2 := lemma_5_12 h δ hδ
  -- the new state is a convex combination
  have h3 : ∀ e, J.scaledCost γ (J.newPrices γ P S v) e =
      (1 - α) * A.avg d e + α * (J.scaledCost γ P + δ) e := fun e => by
    have ha : J.edgeScales γ P e ≠ 0 := (edgeScale_pos _).ne'
    have g1 : Q * wbar e / J.edgeScales γ P e = J.scaledCost γ P e - A.avg d e := by
      have g2 : wbar e = J.edgeScales γ P e / Q * (J.scaledCost γ P e - A.avg d e) := by
        calc wbar e = ∑ z ∈ A.args e, (J.edgeScales γ P e / Q * (J.scaledCost γ P e *
              A.weight e z - A.weight e z * d e z)) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              change A.weight e z * (J.edgeScales γ P e * (J.scaledCost γ P e -
                (edgeRule Q (J.scaledCost γ P e) z).l + (edgeRule Q (J.scaledCost γ P e) z).x) / Q) = _
              simp only [d]
              ring
          _ = _ := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, A.weight_sum, mul_one,
                RowAverage.avg]
      rw [g2]
      field_simp
    rw [scaledCost_newPrices J hγ, Pi.add_apply]
    change J.scaledCost γ P e - (1 - α) * Q * Mv e / J.edgeScales γ P e = _
    have g3 : α * δ e = (1 - α) * (Q * wbar e / J.edgeScales γ P e) -
        (1 - α) * Q * Mv e / J.edgeScales γ P e := by
      simp only [δ]
      field_simp
    rw [mul_add, g3, g1]
    ring
  have h4 : J.error y Pstar γ (J.scaledCost γ (J.newPrices γ P S v)) ≤
      (1 - α) * ∑ e, Er e (A.avg d e) + α * J.error y Pstar γ (J.scaledCost γ P + δ) := by
    rw [FlowInstance.error, FlowInstance.error, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [h3 e]
    have := (hconv e).2 (Set.mem_univ (A.avg d e)) (Set.mem_univ ((J.scaledCost γ P + δ) e)) hα1
      hα0.le (by ring)
    simpa only [smul_eq_mul] using this
  have h5 : 0 ≤ ∑ e, Er e (A.avg d e) := Finset.sum_nonneg fun e _ => by
    obtain ⟨g1, g2, g3⟩ := ((lemma_4_11 J h.pair e hγ).1 (A.avg d e)).1
    exact add_nonneg (add_nonneg g1 g2) g3
  have h6 : (1 - α) * ∑ e, Er e (A.avg d e) ≤ (2 ^ 14)⁻¹ * J.bigD :=
    (mul_le_of_le_one_left h5 (by linarith)).trans h1
  have h7 : α * J.error y Pstar γ (J.scaledCost γ P + δ) ≤ α * (4 * (J.bigD / 8) + 2 * J.numArcs) :=
    mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hα0.le
  refine h4.trans ((add_le_add h6 h7).trans ?_)
  rw [hD, hα]
  norm_num
  linarith

end MinCostFlowRandomizedNearLinear.Lemma4_13
