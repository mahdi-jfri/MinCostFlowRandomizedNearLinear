module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_5
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_11

/-!
# The bounds on the reduced costs and the prices (proof of Lemma 4.12)
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

namespace Lemma4_12

open Lemma4_9

variable {J : FlowInstance V E}

theorem scaledCost_apply (γ : ℝ) (P : SplitVertex J → ℝ) (e : SplitEdge J) :
    J.scaledCost γ P e = γ * (J.offset e - (J.splitIncidenceᵀ *ᵥ P) e) := rfl

/-- The error of one edge is at most the error of all edges. -/
theorem edgeError_le_error {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}
    (hy : J.IsOptimalPair y Pstar) {γ : ℝ} (hγ : 0 < γ) (s : SplitEdge J → ℝ) (e : SplitEdge J) :
    edgeError (γ * y e) (γ * J.slack y Pstar e) (s e) ≤ J.error y Pstar γ s := by
  refine Finset.single_le_sum
    (f := fun e => edgeError (γ * y e) (γ * J.slack y Pstar e) (s e)) (fun e _ => ?_)
    (Finset.mem_univ e)
  obtain ⟨h1, h2, h3⟩ := ((lemma_4_11 J hy e hγ).1 (s e)).1
  exact add_nonneg (add_nonneg h1 h2) h3

/-- `[-s_e]₊ ≤ Y_e + √D ≤ N^10`. -/
theorem negPart_le (hJ : ∑ v, J.inflow v = 0) {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}
    (hy : J.IsOptimalPair y Pstar) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ (J.bigN : ℝ) ^ 8)
    {s : SplitEdge J → ℝ} (hE : J.error y Pstar γ s ≤ J.bigD) (e : SplitEdge J) :
    (s e)⁻ ≤ (J.bigN : ℝ) ^ 10 := by
  have hN : (2 : ℝ) ≤ J.bigN := le_trans (by norm_num) (two_pow_le_bigN J)
  have h1 := ((lemma_4_11 J hy e hγ).1 (s e)).2.1
  have h2 : √(edgeError (γ * y e) (γ * J.slack y Pstar e) (s e)) ≤ (J.bigN : ℝ) ^ 9 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ (J.bigD : ℝ) := (edgeError_le_error hy hγ s e).trans hE
      _ ≤ J.bigN := bigD_le_bigN J
      _ ≤ ((J.bigN : ℝ) ^ 9) ^ 2 := by
          rw [← pow_mul]
          exact le_self_pow₀ (by linarith) (by norm_num)
  have h3 : γ * y e ≤ (J.bigN : ℝ) ^ 9 := by
    calc γ * y e ≤ (J.bigN : ℝ) ^ 8 * J.bigN :=
          mul_le_mul hγ' (le_bigN_of_isSplitSolution hJ hy.solution e) (hy.solution.2 e)
            (by positivity)
      _ = (J.bigN : ℝ) ^ 9 := by ring
  have h4 := (le_abs_self _).trans (h1.trans h2)
  calc (s e)⁻ ≤ 2 * (J.bigN : ℝ) ^ 9 := by linarith
    _ ≤ J.bigN * (J.bigN : ℝ) ^ 9 := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = (J.bigN : ℝ) ^ 10 := by ring

/-- `yᵀ [s]₊ ≤ D / (2γ) ≤ N^11`. -/
theorem dotProduct_posPart_le {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}
    (hy : J.IsOptimalPair y Pstar) {γ : ℝ} (hγ : 0 < γ) (hγN : ((J.bigN : ℝ) ^ 10)⁻¹ ≤ γ)
    {s : SplitEdge J → ℝ} (hE : J.error y Pstar γ s ≤ J.bigD) :
    (y ⬝ᵥ fun e => (s e)⁺) ≤ (J.bigN : ℝ) ^ 11 := by
  have hN : (0 : ℝ) < J.bigN := lt_of_lt_of_le (by norm_num) (two_pow_le_bigN J)
  have h1 : 2 * γ * (y ⬝ᵥ fun e => (s e)⁺) ≤ J.bigD := by
    refine le_trans ?_ hE
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have := ((lemma_4_11 J hy e hγ).1 (s e)).2.2
    calc 2 * γ * (y e * (s e)⁺) = 2 * (γ * y e) * (s e)⁺ := by ring
      _ ≤ _ := this
  have h2 : (y ⬝ᵥ fun e => (s e)⁺) ≤ J.bigD / (2 * γ) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h1
  have h3 : γ⁻¹ ≤ (J.bigN : ℝ) ^ 10 := inv_le_of_inv_le₀ (by positivity) hγN
  calc _ ≤ (J.bigD : ℝ) / (2 * γ) := h2
    _ = J.bigD * γ⁻¹ / 2 := by
        field_simp
    _ ≤ J.bigD * γ⁻¹ := half_le_self (by positivity)
    _ ≤ J.bigN * (J.bigN : ℝ) ^ 10 :=
        mul_le_mul (bigD_le_bigN J) h3 (by positivity) hN.le
    _ = (J.bigN : ℝ) ^ 11 := by ring

/-- `(y⁰)ᵀ [s]₊ = yᵀ [s]₊ + (y⁰ - y)ᵀ (γ η + [-s]₊)`, since `(y⁰ - y)ᵀ s = γ (y⁰ - y)ᵀ η`. -/
theorem midpoint_dotProduct_posPart {y : SplitEdge J → ℝ} (hy : J.IsSplitSolution y) (γ : ℝ)
    (P : SplitVertex J → ℝ) :
    (J.midpoint ⬝ᵥ fun e => (J.scaledCost γ P e)⁺) = (y ⬝ᵥ fun e => (J.scaledCost γ P e)⁺) +
      (J.midpoint - y) ⬝ᵥ fun e => γ * J.offset e + (J.scaledCost γ P e)⁻ := by
  have h := midpoint_sub_dotProduct hy P
  simp only [dotProduct] at h ⊢
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [← mul_zero (-γ), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 := posPart_sub_negPart (J.scaledCost γ P e)
  have h2 := scaledCost_apply γ P e
  simp only [Pi.sub_apply]
  linear_combination (J.midpoint e - y e) * (h1 + h2)

/-- `[s_e]₊ ≤ 2 (y⁰)ᵀ [s]₊ ≤ 2 N^17 ≤ N^18`. -/
theorem posPart_le (hJ : ∑ v, J.inflow v = 0) {y : SplitEdge J → ℝ} {Pstar : SplitVertex J → ℝ}
    (hy : J.IsOptimalPair y Pstar) {γ : ℝ} (hγ : 0 < γ) (hγN : ((J.bigN : ℝ) ^ 10)⁻¹ ≤ γ)
    (hγ' : γ ≤ (J.bigN : ℝ) ^ 8) {P : SplitVertex J → ℝ}
    (hE : J.error y Pstar γ (J.scaledCost γ P) ≤ J.bigD) (e : SplitEdge J) :
    (J.scaledCost γ P e)⁺ ≤ (J.bigN : ℝ) ^ 18 := by
  have hN : (2 : ℝ) ≤ J.bigN := le_trans (by norm_num) (two_pow_le_bigN J)
  have hN1 : (1 : ℝ) ≤ J.bigN := by linarith
  have h1 : ∀ e, |γ * J.offset e + (J.scaledCost γ P e)⁻| ≤ 2 * (J.bigN : ℝ) ^ 14 := fun e => by
    have h2 := negPart_le hJ hy hγ hγ' hE e
    have h3 : (J.bigN : ℝ) ^ 10 ≤ (J.bigN : ℝ) ^ 14 := pow_le_pow_right₀ hN1 (by norm_num)
    calc |γ * J.offset e + (J.scaledCost γ P e)⁻|
        ≤ |γ * J.offset e| + |(J.scaledCost γ P e)⁻| := abs_add_le _ _
      _ = γ * |J.offset e| + (J.scaledCost γ P e)⁻ := by
          rw [abs_mul, abs_of_pos hγ, abs_of_nonneg (negPart_nonneg _)]
      _ ≤ (J.bigN : ℝ) ^ 8 * (J.bigN : ℝ) ^ 6 + (J.bigN : ℝ) ^ 14 :=
          add_le_add (mul_le_mul hγ' (abs_offset_le J e) (abs_nonneg _) (by positivity))
            (h2.trans h3)
      _ = 2 * (J.bigN : ℝ) ^ 14 := by ring
  have h2 := dotProduct_le (a := J.midpoint - y) (by positivity)
    (abs_midpoint_sub_le hJ hy.solution) h1
  have h3 := dotProduct_posPart_le hy hγ hγN hE
  have h4 : (J.bigN : ℝ) ^ 11 ≤ (J.bigN : ℝ) ^ 16 := pow_le_pow_right₀ hN1 (by norm_num)
  have h5 : 2 * (J.bigN : ℝ) ^ 16 ≤ J.bigN * (J.bigN : ℝ) ^ 16 :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h6 : 2 * (J.bigN : ℝ) ^ 17 ≤ J.bigN * (J.bigN : ℝ) ^ 17 :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h7 := le_two_mul_midpoint_dotProduct hJ (x := fun e => (J.scaledCost γ P e)⁺)
    (fun e => posPart_nonneg _) e
  rw [midpoint_dotProduct_posPart hy.solution] at h7
  have h8 : (J.bigN : ℝ) ^ 2 * (J.bigN : ℝ) ^ 14 = (J.bigN : ℝ) ^ 16 := by ring
  have h9 : J.bigN * (J.bigN : ℝ) ^ 16 = (J.bigN : ℝ) ^ 17 := by ring
  have h10 : J.bigN * (J.bigN : ℝ) ^ 17 = (J.bigN : ℝ) ^ 18 := by ring
  linarith

/-- The split graph is connected, since each arc `v w` became a path from `v` through `p_i` to `w` and
the augmented graph is connected by Lemma 4.5. -/
theorem splitGraph_connected (J : FlowInstance V E) : IsConnected J.splitGraph := by
  set r : SplitVertex J → SplitVertex J → Prop :=
    fun a b => ∃ e, J.splitGraph.src e = a ∧ J.splitGraph.tgt e = b
  have hsrc : ∀ i, Relation.EqvGen r (.inr i) (.inl (J.augmented.graph.src i)) :=
    fun i => .rel _ _ ⟨(i, false), rfl, rfl⟩
  have htgt : ∀ i, Relation.EqvGen r (.inr i) (.inl (J.augmented.graph.tgt i)) :=
    fun i => .rel _ _ ⟨(i, true), rfl, rfl⟩
  have hold : ∀ x y, Relation.EqvGen r (.inl x) (.inl y) := fun x y => by
    induction Lemma4_5.connected J x y with
    | rel x y h =>
      obtain ⟨i, rfl, rfl⟩ := h
      exact ((hsrc i).symm _ _).trans _ _ _ (htgt i)
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm _ _
    | trans x y z _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
  have hroot : ∀ v, Relation.EqvGen r v (.inl none) := by
    rintro (x | i)
    · exact hold x none
    · exact (hsrc i).trans _ _ _ (hold _ none)
  exact fun v w => (hroot v).trans _ _ _ ((hroot w).symm _ _)

/-- The split graph has at most `N` vertices. -/
theorem card_splitVertex_le (J : FlowInstance V E) : Fintype.card (SplitVertex J) ≤ J.bigN := by
  have h := le_bigN J
  have h1 : Fintype.card (SplitVertex J) = Fintype.card V + 1 + J.numArcs := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_coe,
      Fintype.card_option, FlowInstance.numArcs]
    ring
  omega

/-- The split graph without directions. -/
def splitSimpleGraph (J : FlowInstance V E) : SimpleGraph (SplitVertex J) :=
  SimpleGraph.fromRel fun a b => ∃ e, J.splitGraph.src e = a ∧ J.splitGraph.tgt e = b

/-- Every vertex is joined to the root by a path with fewer than `N` edges, since the split graph is
connected and has at most `N` vertices. -/
theorem exists_path_to_root (J : FlowInstance V E) (v : SplitVertex J) :
    ∃ p : (splitSimpleGraph J).Walk v (.inl none), p.length < J.bigN := by
  have h : ∀ w, (splitSimpleGraph J).Reachable v w := fun w => by
    induction splitGraph_connected J v w with
    | rel a b h =>
      by_cases hab : a = b
      · rw [hab]
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, .inl h⟩)
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨p, hp⟩ := (h (.inl none)).exists_isPath
  exact ⟨p, hp.length_lt.trans_le (card_splitVertex_le J)⟩

/-- If every edge changes the price by at most `M`, then a path changes it by at most `M` times its
number of edges. -/
theorem abs_sub_le_of_walk {P : SplitVertex J → ℝ} {M : ℝ}
    (hM : ∀ e, |(J.splitIncidenceᵀ *ᵥ P) e| ≤ M) {v w : SplitVertex J}
    (p : (splitSimpleGraph J).Walk v w) : |P v - P w| ≤ p.length * M := by
  have hedge : ∀ a b, (∃ e, J.splitGraph.src e = a ∧ J.splitGraph.tgt e = b) →
      |P b - P a| ≤ M := by
    rintro _ _ ⟨e, rfl, rfl⟩
    have h := hM e
    rwa [transpose_mulVec_apply] at h
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 : |P a - P b| ≤ M := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
      · rw [abs_sub_comm]
        exact hedge a b h
      · exact hedge b a h
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith [abs_sub_le (P a) (P b) (P c)]

/-- If every edge changes the price by at most `M`, then grounded prices are at most `N M` in magnitude,
since `P_r = 0` and every vertex is joined to the root by a path with fewer than `N` edges. -/
theorem abs_price_le {P : SplitVertex J → ℝ} (hP : J.IsGrounded P) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ e, |(J.splitIncidenceᵀ *ᵥ P) e| ≤ M) (v : SplitVertex J) :
    |P v| ≤ J.bigN * M := by
  obtain ⟨p, hp⟩ := exists_path_to_root J v
  have h1 := abs_sub_le_of_walk hM p
  have h0 : P (.inl none) = 0 := hP
  rw [h0, sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.le) hM0)

end Lemma4_12

end MinCostFlowRandomizedNearLinear
