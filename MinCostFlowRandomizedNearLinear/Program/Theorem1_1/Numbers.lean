module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_21
public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Tools
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The numbers of Algorithm 2

The bounds on the numbers of the augmented instance and on logarithms that the proof of Theorem 1.1 uses.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Theorem1_1

open Cslib.WordRAM

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {U C D : ℕ}

/-! ## The numbers of the augmented instance -/

theorem card_groups_le (J : FlowInstance (Fin n) (Fin m)) : J.groups.card ≤ m :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

theorem numArcs_eq (J : FlowInstance (Fin n) (Fin m)) : J.numArcs = J.groups.card + 2 * n := by
  simp [FlowInstance.numArcs]

/-- "The number of groups satisfies `m' ≤ n² (2 C₀ + 1)`." -/
theorem card_groups_le' (hb : J.IsBoundedBy U C D) : J.groups.card ≤ n ^ 2 * (2 * C + 1) := by
  have h : J.groups ⊆ Finset.univ ×ˢ Finset.univ ×ˢ Finset.Icc (-(C : ℤ)) C := by
    intro g hg
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hg
    simpa [FlowInstance.arcKey] using abs_le.mp (hb.cost_le i)
  refine (Finset.card_le_card h).trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc,
    ← mul_assoc, ← sq]
  congr 1
  omega

/-- "`k ≤ B₀^{O(1)}` by the bound on `m'`." -/
theorem numArcs_le_pow (hb : J.IsBoundedBy U C D) (hn : 1 ≤ n) :
    J.numArcs ≤ (2 + n + U + C + D) ^ 4 := by
  rw [numArcs_eq]
  have h1 := card_groups_le' hb
  set B := 2 + n + U + C + D with hB
  have h2 : n ^ 2 * (2 * C + 1) ≤ B ^ 2 * (2 * B) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
  have h3 : B * 3 ^ 2 ≤ B * B ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h4 : 3 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  have h5 : B ^ 2 * (2 * B) = 2 * B ^ 3 := by ring
  have h6 : B * B ^ 2 = B ^ 3 := by ring
  have h7 : B ^ 4 = B * B ^ 3 := by ring
  omega

/-- The capacities of the grouped instance have the same sum as the given ones. -/
theorem sum_capacity_grouped (hb : J.IsBoundedBy U C D) :
    ∑ g, (J.grouped.capacity g : ℤ) ≤ m * U := by
  have h := Lemma4_21.sum_groups J (fun _ => (1 : ℤ)) (fun i => (J.capacity i : ℤ))
    (fun i hi => by simp [hi])
  simp only [one_mul] at h
  have h2 : ∑ g, (J.grouped.capacity g : ℤ) = ∑ i, (J.capacity i : ℤ) := by
    rw [h]
    simp [FlowInstance.grouped]
  rw [h2]
  calc ∑ i, (J.capacity i : ℤ) ≤ ∑ _i : Fin m, (U : ℤ) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast hb.capacity_le i
    _ = m * U := by simp

theorem abs_capacityInflow_le (hb : J.IsBoundedBy U C D) (v : Fin n) :
    |J.grouped.capacityInflow v| ≤ m * U := by
  have h : ∀ p : J.groups → Prop, ∀ [DecidablePred p],
      0 ≤ ∑ g with p g, (J.grouped.capacity g : ℤ) ∧
        ∑ g with p g, (J.grouped.capacity g : ℤ) ≤ m * U := fun p _ =>
    ⟨Finset.sum_nonneg fun _ _ => by positivity,
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity).trans (sum_capacity_grouped hb)⟩
  have h1 := h fun g => J.grouped.graph.tgt g = v
  have h2 := h fun g => J.grouped.graph.src g = v
  unfold FlowInstance.capacityInflow
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem maxCapacity_le (hb : J.IsBoundedBy U C D) :
    J.augmented.maxCapacity ≤ 1 + 2 * D + m * U := by
  refine Finset.sup_le fun i _ => ?_
  rcases i with g | ⟨v, b⟩
  · have h1 : (J.grouped.capacity g : ℤ) ≤ ∑ g, (J.grouped.capacity g : ℤ) :=
      Finset.single_le_sum (f := fun g => (J.grouped.capacity g : ℤ)) (fun _ _ => by positivity)
        (Finset.mem_univ g)
    have h2 : J.grouped.capacity g ≤ m * U := by
      exact_mod_cast h1.trans (sum_capacity_grouped hb)
    change J.grouped.capacity g ≤ _
    omega
  · have h1 := abs_le.mp (abs_capacityInflow_le hb v)
    have h2 := abs_le.mp (hb.inflow_le v)
    have h3 : J.rootExcess v = 2 * J.inflow v - J.grouped.capacityInflow v := rfl
    have h4 : ((m * U : ℕ) : ℤ) = m * U := by push_cast; rfl
    change 1 + (if b then J.rootExcess v else -J.rootExcess v).toNat ≤ _
    generalize m * U = a at *
    rw [← h4] at h1
    split_ifs <;> omega

theorem maxCost_le (hb : J.IsBoundedBy U C D) (hn : 1 ≤ n) : J.augmented.maxCost ≤ 1 + n * C := by
  have h1 : ∀ g : J.groups, (J.grouped.cost g).natAbs ≤ C := by
    rintro ⟨g, hg⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hg
    have := abs_le.mp (hb.cost_le i)
    change (J.cost i).natAbs ≤ C
    omega
  have h2 : J.grouped.maxCost ≤ C := Finset.sup_le fun g _ => h1 g
  refine Finset.sup_le fun i _ => ?_
  rcases i with g | a
  · have h3 : 1 * C ≤ n * C := Nat.mul_le_mul_right _ hn
    have := h1 g
    change (J.grouped.cost g).natAbs ≤ _
    omega
  · change ((1 + Fintype.card (Fin n) * J.grouped.maxCost : ℕ) : ℤ).natAbs ≤ _
    rw [Int.natAbs_natCast, Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _

theorem maxInflow_le (hb : J.IsBoundedBy U C D) : J.augmented.maxInflow ≤ D := by
  refine Finset.sup_le fun v _ => ?_
  rcases v with _ | v
  · exact Nat.zero_le _
  · have := abs_le.mp (hb.inflow_le v)
    change (J.inflow v).natAbs ≤ D
    omega

/-- "A group has capacity at most `m U₀`, all other numbers in Definition 4.6 are polynomial in
`B₀ + m₀`, and hence `h = O(log (B₀ + m₀))`." -/
theorem logN_le (hb : J.IsBoundedBy U C D) (hn : 1 ≤ n) :
    J.logN ≤ 130 + Nat.size (2 + n + U + C + D) + Nat.size (n + m) := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 := maxCapacity_le hb
  have h2 := maxCost_le hb hn
  have h3 := maxInflow_le hb
  have h4 := numArcs_eq J
  have h5 := card_groups_le J
  rw [Fintype.card_fin]
  set B := 2 + n + U + C + D with hB
  have h6 : 2 + n + J.numArcs + J.augmented.maxCapacity + J.augmented.maxCost +
      J.augmented.maxInflow ≤ 4 * (B * (n + m)) := by
    have e : B * (n + m) = 2 * n + 2 * m + m * U + n * C + (n * n + n * m + n * U + m * C) +
        n * D + m * D := by rw [hB]; ring
    have e2 : 1 * D ≤ n * D := Nat.mul_le_mul_right _ hn
    omega
  have h7 : B * (n + m) ≤ 2 ^ Nat.size B * 2 ^ Nat.size (n + m) :=
    Nat.mul_le_mul (Nat.lt_size_self _).le (Nat.lt_size_self _).le
  calc _ ≤ 2 ^ 128 * (4 * (2 ^ Nat.size B * 2 ^ Nat.size (n + m))) :=
        Nat.mul_le_mul_left _ (h6.trans (Nat.mul_le_mul_left _ h7))
    _ = 2 ^ (130 + Nat.size B + Nat.size (n + m)) := by
        rw [pow_add, pow_add, show (2 : ℕ) ^ 130 = 2 ^ 128 * 4 by norm_num]
        ring

theorem logN_pos (J : FlowInstance (Fin n) (Fin m)) : 1 ≤ J.logN := by
  by_contra h
  have h0 : J.logN = 0 := by omega
  have h1 : 2 ^ 128 * (2 + Fintype.card (Fin n) + J.numArcs + J.augmented.maxCapacity +
      J.augmented.maxCost + J.augmented.maxInflow) ≤ 2 ^ J.logN :=
    Nat.le_pow_clog (by norm_num) _
  rw [h0, pow_zero] at h1
  omega

/-! ## Logarithms -/

theorem one_le_lg (x : ℝ) : 1 ≤ lg x := by
  unfold lg
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  exact le_max_left _ _

/-- The number of binary digits is at most the logarithm plus one. -/
theorem size_le_logb {a : ℕ} (ha : 1 ≤ a) : (Nat.size a : ℝ) ≤ 1 + Real.logb 2 a := by
  have h0 : 0 < Nat.size a := Nat.size_pos.mpr ha
  have h1 : 2 ^ (Nat.size a - 1) ≤ a := Nat.lt_size.mp (by omega)
  have h2 : ((Nat.size a - 1 : ℕ) : ℝ) ≤ Real.logb 2 a := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast ha), Real.rpow_natCast]
    exact_mod_cast h1
  rw [Nat.cast_sub h0, Nat.cast_one] at h2
  linarith

/-- `log B₀ = O(log (n + U₀ + C₀ + D₀))`. -/
theorem logb_le_lg (n U C D : ℕ) :
    Real.logb 2 ((2 + n + U + C + D : ℕ) : ℝ) ≤ 2 * lg (n + U + C + D) := by
  have h1 := one_le_lg ((n : ℝ) + U + C + D)
  have h2 : Real.logb 2 ((2 + n + U + C + D : ℕ) : ℝ) ≤ 1 + lg (n + U + C + D) := by
    have h3 : (1 : ℝ) + lg (n + U + C + D) = Real.logb 2 (2 * max 2 ((n : ℝ) + U + C + D)) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num), lg]
    rw [h3]
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have h4 := le_max_left (2 : ℝ) ((n : ℝ) + U + C + D)
    have h5 := le_max_right (2 : ℝ) ((n : ℝ) + U + C + D)
    push_cast
    linarith
  linarith

end Theorem1_1

end MinCostFlowRandomizedNearLinear
