module

public import MinCostFlowRandomizedNearLinear.Program.Prop4_19.Defs

/-!
# Proposition 4.19: the input of Lemma 4.15 is the augmented instance

The maps `num` and `vertexNumber` carry the augmented instance to the instance that Lemma 4.15 gets.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace RoundProgram

open Matrix BoxProgram CheckProgram

/-- The net inflows do not depend on the names of the vertices and the arcs. -/
theorem incidence_transfer {V V' E E' : Type*} [DecidableEq V] [DecidableEq V'] [Fintype E] [Fintype E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'} (eV : V ≃ V') (eE : E ≃ E')
    (hs : ∀ i, G'.src (eE i) = eV (G.src i)) (ht : ∀ i, G'.tgt (eE i) = eV (G.tgt i)) (f : E' → ℝ)
    (v : V) : (incidence G' *ᵥ f) (eV v) = (incidence G *ᵥ fun i => f (eE i)) v := by
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp eE]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [incidence, hs, ht, eV.injective.eq_iff]

theorem getD_map_range {α : Type*} (g : ℕ → α) (d : α) {k i : ℕ} (hi : i < k) :
    ((List.range k).map g).getD i d = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem graphOf_m (A : StoredInstance) : (graphOf A).m = A.k := by simp [graphOf, NetGraph.m]

section Stores

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k}

/-- The arcs and their numbers in the input of Lemma 4.15. -/
def arcE (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k) (p : List ℤ) :
    J.groups ⊕ Fin n × Bool ≃ Fin (eulerIn A p).G.m :=
  num.trans (finCongr (graphOf_m A).symm)

theorem arcE_val (p : List ℤ) (i : J.groups ⊕ Fin n × Bool) : (arcE num p i : ℕ) = num i := rfl

variable (hS : A.Stores J num)

include hS

/-- The vertices and their numbers in the input of Lemma 4.15. -/
noncomputable def vertE (p : List ℤ) : Option (Fin n) ≃ Fin (eulerIn A p).G.n :=
  (vertexEquiv n).trans (finCongr (by rw [← hS.n_eq]; rfl))

theorem vertE_val (p : List ℤ) (v : Option (Fin n)) : (vertE hS p v : ℕ) = vertexNumber v := rfl

theorem edges_arcE (p : List ℤ) (i : J.groups ⊕ Fin n × Bool) :
    (eulerIn A p).G.graph.src (arcE num p i) = vertE hS p (J.augmented.graph.src i) ∧
      (eulerIn A p).G.graph.tgt (arcE num p i) = vertE hS p (J.augmented.graph.tgt i) := by
  have h1 : (eulerIn A p).G.edges[(arcE num p i : ℕ)]'(arcE num p i).2 =
      (Fin.ofNat (A.n + 1) (arcAt A (num i)).1, Fin.ofNat (A.n + 1) (arcAt A (num i)).2.1) := by
    simp only [eulerIn, graphOf, List.getElem_map, List.getElem_range]
    rfl
  have hlt : ∀ v : Option (Fin n), vertexNumber v % (A.n + 1) = vertexNumber v := fun v =>
    Nat.mod_eq_of_lt (by rw [hS.n_eq]; exact Nat.lt_succ_of_le (vertexNumber_le v))
  constructor
  · refine Fin.ext ?_
    change ((eulerIn A p).G.edges[(arcE num p i : ℕ)]'(arcE num p i).2).1.val = _
    rw [h1, vertE_val, arcAt_num hS]
    exact hlt _
  · refine Fin.ext ?_
    change ((eulerIn A p).G.edges[(arcE num p i : ℕ)]'(arcE num p i).2).2.val = _
    rw [h1, vertE_val, arcAt_num hS]
    exact hlt _

theorem capacity_arcE (p : List ℤ) (i : J.groups ⊕ Fin n × Bool) :
    (eulerIn A p).toInstance.capacity (arcE num p i) = J.augmented.capacity i := by
  change ((List.range A.k).map fun i => (arcAt A i).2.2.1).getD (num i) 0 = _
  rw [getD_map_range _ _ (num i).2, arcAt_num hS]

theorem inflow_vertE (p : List ℤ) (v : Option (Fin n)) :
    (eulerIn A p).toInstance.inflow (vertE hS p v) = J.augmented.inflow v := by
  change ((List.range (A.n + 1)).map (inflowAt A)).getD (vertexNumber v) 0 = _
  rw [getD_map_range _ _ (by rw [hS.n_eq]; exact Nat.lt_succ_of_le (vertexNumber_le v)),
    inflowAt_vertexNumber hS]

omit hS in
theorem amount_arcE (p : List ℤ) (i : J.groups ⊕ Fin n × Bool) :
    (eulerIn A p).amount (arcE num p i) = (trial A p (num i) : ℝ) / 2 ^ (3 * A.h) := by
  change ((((List.range A.k).map fun i => (trial A p i).natAbs).getD (num i) 0 : ℕ) : ℝ) /
    2 ^ (3 * A.h) = _
  rw [getD_map_range _ _ (num i).2]
  congr 1
  have := Int.natAbs_of_nonneg (trial_nonneg A p (num i))
  rw [← Int.cast_natCast (R := ℝ), this]

theorem incidence_vertE (p : List ℤ) (f : Fin (eulerIn A p).G.m → ℝ) (v : Option (Fin n)) :
    (incidence (eulerIn A p).G.graph *ᵥ f) (vertE hS p v) =
      (incidence J.augmented.graph *ᵥ fun i => f (arcE num p i)) v :=
  incidence_transfer _ _ (fun i => (edges_arcE hS p i).1) (fun i => (edges_arcE hS p i).2) f v

/-- The program tests `‖B f - b‖₁ < 1`. -/
theorem near_iff (p : List ℤ) : near A p = true ↔
    ∑ v, |(incidence J.augmented.graph *ᵥ fun i => (trial A p (num i) : ℝ) / 2 ^ (3 * A.h)) v -
      J.augmented.inflow v| < 1 := by
  have h3 : (0 : ℝ) < 2 ^ (3 * A.h) := by positivity
  have h1 : ∀ v : Option (Fin n), |(incidence J.augmented.graph *ᵥ
      fun i => (trial A p (num i) : ℝ) / 2 ^ (3 * A.h)) v - J.augmented.inflow v| =
      ((|excess A (net A (trials A p)) (vertexNumber v)| : ℤ) : ℝ) / 2 ^ (3 * A.h) := fun v => by
    have h2 : (incidence J.augmented.graph *ᵥ fun i => (trial A p (num i) : ℝ) / 2 ^ (3 * A.h)) v =
        ((net A (trials A p)).getD (vertexNumber v) 0 : ℝ) / 2 ^ (3 * A.h) := by
      rw [net_vertexNumber hS]
      simp only [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [trials, getD_map_range _ _ (num i).2]
    rw [h2, excess, inflowAt_vertexNumber hS, Int.cast_abs, ← abs_of_pos h3, ← abs_div,
      abs_of_pos h3]
    congr 1
    push_cast
    field_simp
  simp only [h1]
  rw [← Finset.sum_div, div_lt_one h3, near, decide_eq_true_eq, sum_vertices hS]
  exact_mod_cast Iff.rfl

/-- The amounts satisfy the assumptions of Lemma 4.15 when the program does not report failure. -/
theorem eulerIn_valid (hh : 1 ≤ A.h) (hb : ∑ v, J.inflow v = 0) {p : List ℤ}
    (hp : near A p = true) : (eulerIn A p).IsValid := by
  constructor
  · exact (by simp [eulerIn] : (eulerIn A p).u.length = A.k).trans (graphOf_m A).symm
  · exact (by simp [eulerIn] : (eulerIn A p).b.length = A.n + 1)
  · exact (by simp [eulerIn] : (eulerIn A p).f.length = A.k).trans (graphOf_m A).symm
  · rw [← Equiv.sum_comp (vertE hS p)]
    simp only [inflow_vertE hS, Fintype.sum_option]
    simpa [FlowInstance.augmented] using hb
  · intro e
    obtain ⟨i, rfl⟩ := (arcE num p).surjective e
    rw [amount_arcE, capacity_arcE hS, div_le_iff₀ (by positivity)]
    have := trial_le hh p (num i)
    rw [arcAt_num hS] at this
    exact_mod_cast this
  · rw [← Equiv.sum_comp (vertE hS p)]
    simp only [inflow_vertE hS, incidence_vertE hS, amount_arcE]
    exact (near_iff hS p).1 hp

/-- A feasible flow of the instance of Lemma 4.15 is a feasible flow of the augmented instance. -/
theorem isFeasible_of_eulerIn {p : List ℤ} {g : List ℕ}
    (hg : (eulerIn A p).toInstance.IsFeasible fun e => (g.getD e 0 : ℝ)) :
    J.augmented.IsFeasible (flowVector num g) := by
  refine ⟨funext fun v => ?_, fun _ => Nat.cast_nonneg _, fun i => ?_⟩
  · have h1 := congrFun hg.netInflow (vertE hS p v)
    rw [inflow_vertE hS] at h1
    exact (incidence_vertE hS p _ v).symm.trans h1
  · have h1 := hg.le_capacity (arcE num p i)
    rw [capacity_arcE hS] at h1
    exact h1

end Stores

/-- All numbers in the Euler rounding have `O(h)` bits. -/
theorem size_eulerIn {A : StoredInstance} (hA : Good A) (p : List ℤ) :
    (eulerIn A p).size ≤ 12 * (A.h + 1) := by
  have h1 : (eulerIn A p).toInstance.maxCapacity ≤ 2 ^ A.h := Finset.sup_le fun e _ => by
    have he : (e : ℕ) < A.k := lt_of_lt_of_eq e.2 (graphOf_m A)
    change ((List.range A.k).map fun i => (arcAt A i).2.2.1).getD e 0 ≤ _
    rw [getD_map_range _ _ he]
    exact hA.cap_le _ he
  have h2 : (eulerIn A p).toInstance.maxInflow ≤ 2 ^ A.h := Finset.sup_le fun v _ => by
    change (((List.range (A.n + 1)).map (inflowAt A)).getD v 0).natAbs ≤ _
    rw [getD_map_range (k := A.n + 1) _ _ v.2]
    exact hA.inflow_le _
  have h3 : (eulerIn A p).G.m = A.k := graphOf_m A
  have h4 : 2 ≤ 2 ^ A.h := hA.n_le.trans' (by omega)
  have h5 : 1 + (eulerIn A p).G.m * (eulerIn A p).toInstance.maxCapacity +
      (eulerIn A p).toInstance.maxInflow ≤ 2 ^ (4 * A.h) := by
    have h6 : (eulerIn A p).G.m * (eulerIn A p).toInstance.maxCapacity ≤ 2 ^ A.h * 2 ^ A.h :=
      Nat.mul_le_mul (h3 ▸ hA.k_le) h1
    have h7 : 2 * 2 ^ A.h ≤ 2 ^ A.h * 2 ^ A.h := Nat.mul_le_mul_right _ h4
    have h8 : 2 * 2 * (2 ^ A.h * 2 ^ A.h) ≤ 2 ^ A.h * 2 ^ A.h * (2 ^ A.h * 2 ^ A.h) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h4)
    have h9 : 2 ^ (4 * A.h) = 2 ^ A.h * 2 ^ A.h * (2 ^ A.h * 2 ^ A.h) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    omega
  have h6 : (eulerIn A p).G.n + (eulerIn A p).G.m ≤ 2 ^ (2 * A.h) := by
    have h7 : 2 * 2 ^ A.h ≤ 2 ^ A.h * 2 ^ A.h := Nat.mul_le_mul_right _ h4
    have h8 : (eulerIn A p).G.n = A.n + 1 := rfl
    have h9 := hA.n_le
    have h10 := hA.k_le
    rw [h3, h8, show 2 * A.h = A.h + A.h by ring, pow_add]
    omega
  have h7 := Nat.size_le.2 (h5.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  have h8 := Nat.size_le.2 (h6.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  have h9 : (eulerIn A p).l = 3 * A.h := rfl
  unfold EulerInput.size
  omega

end RoundProgram

end MinCostFlowRandomizedNearLinear
