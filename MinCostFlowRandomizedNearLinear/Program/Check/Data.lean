module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_16.Bounds
public import MinCostFlowRandomizedNearLinear.Program.Check.Tools
public import MinCostFlowRandomizedNearLinear.Program.Section4Data

/-!
# Reading the stored augmented instance

The data of the arcs and the vertices by their numbers, the bounds on these data, and the net inflows of a
vector on the arcs.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CheckProgram

open Matrix BoxProgram

/-! ### The data by numbers -/

/-- The stored data of arc `i`. -/
def arcAt (A : StoredInstance) (i : ℕ) : ℕ × ℕ × ℕ × ℤ := A.arcs.getD i (0, 0, 0, 0)

/-- The net inflow of vertex `v`. The root `n` has net inflow `0`. -/
def inflowAt (A : StoredInstance) (v : ℕ) : ℤ := A.inflow.getD v 0

/-- The nonzero entries of the incidence matrix. A loop has two entries that cancel. -/
def ents (A : StoredInstance) : List Ent :=
  ((List.range A.k).map fun i => ((arcAt A i).2.1, i, false, 64 * A.h)) ++
    (List.range A.k).map fun i => ((arcAt A i).1, i, true, 64 * A.h)

/-- The net inflows of the vector `f` on the arcs. -/
def net (A : StoredInstance) (f : List ℤ) : List ℤ := scat (64 * A.h) (A.n + 1) (ents A) f

/-- The bounds on the stored data that the programs need. -/
structure Good (A : StoredInstance) : Prop where
  h_pos : 1 ≤ A.h
  n_le : A.n + 2 ≤ 2 ^ A.h
  k_le : A.k ≤ 2 ^ A.h
  n_le_k : A.n ≤ A.k
  k_pos : 1 ≤ A.k
  src_le : ∀ i < A.k, (arcAt A i).1 ≤ A.n
  tgt_le : ∀ i < A.k, (arcAt A i).2.1 ≤ A.n
  cap_le : ∀ i < A.k, (arcAt A i).2.2.1 ≤ 2 ^ A.h
  cost_le : ∀ i < A.k, (arcAt A i).2.2.2.natAbs ≤ 2 ^ A.h
  inflow_length : A.inflow.length = A.n
  inflow_le : ∀ v, (inflowAt A v).natAbs ≤ 2 ^ A.h

/-! ### What the numbers mean -/

theorem vertexNumber_le {n : ℕ} (v : Option (Fin n)) : vertexNumber v ≤ n := by
  cases v with
  | none => exact le_rfl
  | some v => exact v.2.le

theorem vertexNumber_injective {n : ℕ} : Function.Injective (vertexNumber (n := n)) := by
  rintro (_ | v) (_ | w) h <;> simp only [vertexNumber, Option.elim] at h
  · rfl
  · have := w.2; omega
  · have := v.2; omega
  · exact congrArg some (Fin.ext h)

theorem exists_vertexNumber {n t : ℕ} (ht : t < n + 1) : ∃ v : Option (Fin n), vertexNumber v = t := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
  · exact ⟨some ⟨t, h⟩, rfl⟩
  · exact ⟨none, h.symm⟩

/-- The vertices of the augmented instance and their numbers. -/
noncomputable def vertexEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) :=
  Equiv.ofBijective (fun v => ⟨vertexNumber v, Nat.lt_succ_of_le (vertexNumber_le v)⟩)
    ⟨fun _ _ h => vertexNumber_injective (congrArg Fin.val h),
      fun t => (exists_vertexNumber t.2).imp fun _ h => Fin.ext h⟩

section Stores

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} (hS : A.Stores J num)

include hS

theorem arcAt_num (i : J.groups ⊕ Fin n × Bool) : arcAt A (num i) =
    (vertexNumber (J.augmented.graph.src i), vertexNumber (J.augmented.graph.tgt i),
      J.augmented.capacity i, J.augmented.cost i) := by
  rw [← hS.arc i, arcAt, List.getD_eq_getElem _ _ (num i).2]
  rfl

theorem inflowAt_vertexNumber (v : Option (Fin n)) :
    inflowAt A (vertexNumber v) = J.augmented.inflow v := by
  rw [inflowAt, hS.inflow]
  cases v with
  | none => exact List.getD_eq_default _ _ (by simp [vertexNumber])
  | some v =>
    rw [List.getD_eq_getElem _ _ (by simp [vertexNumber])]
    simp [vertexNumber, FlowInstance.augmented]

omit hS in
/-- Every number below `k` is the number of an arc. -/
theorem exists_num (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k) {i : ℕ} (hi : i < A.k) : ∃ j, (num j : ℕ) = i :=
  ⟨num.symm ⟨i, hi⟩, by simp⟩

omit hS in
theorem sum_arcs (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ i ∈ Finset.range A.k, g i = ∑ i, g (num i) := by
  rw [Finset.sum_range, Equiv.sum_comp num fun i => g i]

theorem sum_vertices {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ t ∈ Finset.range (A.n + 1), g t = ∑ v : Option (Fin n), g (vertexNumber v) := by
  rw [hS.n_eq, Finset.sum_range, ← Equiv.sum_comp (vertexEquiv n)]
  rfl

/-- The entries of `net` are the net inflows. -/
theorem net_vertexNumber (f : List ℤ) (v : Option (Fin n)) :
    ((net A f).getD (vertexNumber v) 0 : ℝ) =
      (incidence J.augmented.graph *ᵥ fun i => (f.getD (num i) 0 : ℝ)) v := by
  have hv : vertexNumber v < A.n + 1 := by
    rw [hS.n_eq]; exact Nat.lt_succ_of_le (vertexNumber_le v)
  rw [net, getD_scat hv, ents, psum_append,
    psum_map_range _ _ _ (fun i => (arcAt A i).2.1) fun i => i,
    psum_map_range _ _ _ (fun i => (arcAt A i).1) fun i => i, sum_arcs num, sum_arcs num,
    ← Finset.sum_add_distrib, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [arcAt_num hS, incidence, vertexNumber_injective.eq_iff, eq_comm (a := v)]
  split_ifs <;> simp_all

/-- The parameter `N = 2^h` bounds all data. -/
theorem data_le : 2 ^ 128 * (2 + n + A.k + J.augmented.maxCapacity + J.augmented.maxCost +
    J.augmented.maxInflow) ≤ 2 ^ A.h := by
  have h1 : A.k = J.numArcs := by
    rw [← Lemma4_16.card_arcs J, Fintype.card_congr num, Fintype.card_fin]
  have h2 := Nat.le_pow_clog (b := 2) one_lt_two (2 ^ 128 * (2 + Fintype.card (Fin n) + J.numArcs +
    J.augmented.maxCapacity + J.augmented.maxCost + J.augmented.maxInflow))
  rw [Fintype.card_fin, ← h1] at h2
  rw [hS.h_eq, FlowInstance.logN, Fintype.card_fin, ← h1]
  exact h2

theorem capacity_le (i : J.groups ⊕ Fin n × Bool) : J.augmented.capacity i ≤ 2 ^ A.h := by
  have h1 : J.augmented.capacity i ≤ J.augmented.maxCapacity := Finset.le_sup (Finset.mem_univ i)
  have := data_le hS
  omega

theorem natAbs_inflow_le (v : Option (Fin n)) : (J.augmented.inflow v).natAbs ≤ 2 ^ A.h := by
  have h1 : (J.augmented.inflow v).natAbs ≤ J.augmented.maxInflow :=
    Finset.le_sup (f := fun v => (J.augmented.inflow v).natAbs) (Finset.mem_univ v)
  have := data_le hS
  omega

theorem good (hn : 1 ≤ n) : Good A := by
  have hN := data_le hS
  have hk : A.k = J.groups.card + 2 * n := by
    have := Fintype.card_congr num
    rw [Lemma4_16.card_arcs, Fintype.card_fin, FlowInstance.numArcs, Fintype.card_fin] at this
    exact this.symm
  have harc : ∀ {p : ℕ × ℕ × ℕ × ℤ → Prop}, (∀ i, p (vertexNumber (J.augmented.graph.src i),
      vertexNumber (J.augmented.graph.tgt i), J.augmented.capacity i, J.augmented.cost i)) →
      ∀ i < A.k, p (arcAt A i) := fun h i hi => by
    obtain ⟨j, rfl⟩ := exists_num num hi
    rw [arcAt_num hS]
    exact h j
  constructor
  · by_contra h
    have h0 : A.h = 0 := by omega
    rw [h0] at hN
    omega
  · have := hS.n_eq; omega
  · omega
  · have := hS.n_eq; omega
  · omega
  · exact harc (p := fun a => a.1 ≤ A.n) fun i => by rw [hS.n_eq]; exact vertexNumber_le _
  · exact harc (p := fun a => a.2.1 ≤ A.n) fun i => by rw [hS.n_eq]; exact vertexNumber_le _
  · exact harc (p := fun a => a.2.2.1 ≤ 2 ^ A.h) fun i => capacity_le hS i
  · refine harc (p := fun a => a.2.2.2.natAbs ≤ 2 ^ A.h) fun i => ?_
    have h1 : (J.augmented.cost i).natAbs ≤ J.augmented.maxCost :=
      Finset.le_sup (f := fun i => (J.augmented.cost i).natAbs) (Finset.mem_univ i)
    change (J.augmented.cost i).natAbs ≤ _
    omega
  · rw [hS.inflow, List.length_ofFn, hS.n_eq]
  · intro v
    rcases lt_or_ge v (n + 1) with hv | hv
    · obtain ⟨w, rfl⟩ := exists_vertexNumber hv
      rw [inflowAt_vertexNumber hS]
      exact natAbs_inflow_le hS w
    · rw [inflowAt, List.getD_eq_default _ _ (by rw [hS.inflow, List.length_ofFn]; omega)]
      simp

end Stores

theorem good_of_isStored {A : StoredInstance} (h : A.IsStored) : Good A := by
  obtain ⟨n, m, J, num, hn, -, hS⟩ := h
  exact good hS hn

end CheckProgram

end MinCostFlowRandomizedNearLinear
