module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_12.Range
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Bounds
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Transfer

/-!
# Lemma 4.13: the stored numbers are the numbers of Definition 5.7

The numbers of the vertices and the edges, the scaled reduced costs and the edge scales.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

open Matrix

/-! ## Lists -/

theorem getD_map_range {Y : Type*} (f : ℕ → Y) {N i : ℕ} (hi : i < N) (d : Y) :
    ((List.range N).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_edgeList {A : StoredInstance} {j : ℕ} {p : List ℤ} {e : ℕ} (he : e < 2 * A.k)
    (d : EdgeData) : (edgeList A j p).getD e d = edgeData A j p e := getD_map_range _ he d

theorem toEdge_map {N : ℕ} {l : List (ℕ × ℕ)} (h : ∀ e ∈ l, e.1 < N ∧ e.2 < N) :
    (l.filterMap (toEdge N)).map (fun e => ((e.1 : ℕ), (e.2 : ℕ))) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : toEdge N a = some (⟨a.1, (h a (by simp)).1⟩, ⟨a.2, (h a (by simp)).2⟩) := by
      simp [toEdge, h a (by simp)]
    rw [List.filterMap_cons, h1, List.map_cons, ih fun e he => h e (by simp [he])]

/-! ## The edge scale of an integer multiple of `2^-m` -/

theorem le_size_add (m t : ℕ) : m ≤ Nat.size (1 * 2 ^ m + t - 1) := by
  by_contra h
  have h1 := Nat.size_le.1 (Nat.le_of_lt_succ (Nat.lt_of_not_le h |>.trans (Nat.lt_succ_self _)))
  have h2 : Nat.size (1 * 2 ^ m + t - 1) ≤ m - 1 := by omega
  have h3 := Nat.size_le.1 h2
  have h4 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have h5 : 0 < 2 ^ (m - 1) := by positivity
  omega

theorem edgeScale_eq (A : StoredInstance) (s : ℤ) :
    edgeScale ((s : ℝ) / 2 ^ (22 * A.h)) = (2 ^ expOf A s)⁻¹ := by
  set m := 22 * A.h with hm
  have h1 : 1 + ((s : ℝ) / 2 ^ m)⁺ = ((1 * 2 ^ m + s.toNat : ℕ) : ℝ) / 2 ^ m := by
    have h2 : ((s : ℝ) / 2 ^ m)⁺ = (s.toNat : ℝ) / 2 ^ m := by
      have h3 : ((s.toNat : ℕ) : ℝ) = max (s : ℝ) 0 := by
        have := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_eq_max s)
        push_cast at this
        exact this
      rw [h3, posPart_def, ← max_div_div_right (by positivity), zero_div]
    rw [h2]
    push_cast
    field_simp
  have h2 : 1 ≤ 1 * 2 ^ m + s.toNat := by
    have : 0 < 2 ^ m := by positivity
    omega
  rw [edgeScale, h1, up_div h2, one_div, inv_div, expOf]
  have h3 := le_size_add m s.toNat
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h3
  rw [hc, Nat.add_sub_cancel_left, pow_add]
  field_simp

section Names

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} {j : ℕ} {p : List ℤ}

/-- The number of an edge. -/
def edgeNo (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k) (e : SplitEdge J) : ℕ :=
  2 * num e.1 + if e.2 then 0 else 1

theorem edgeNo_lt (e : SplitEdge J) : edgeNo num e < 2 * A.k := by
  have := (num e.1).2
  rw [edgeNo]
  split <;> omega

theorem edgeNo_div (e : SplitEdge J) : edgeNo num e / 2 = num e.1 := by
  rw [edgeNo]
  split <;> omega

theorem isPlus_edgeNo (e : SplitEdge J) : isPlus (edgeNo num e) = e.2 := by
  rw [isPlus, edgeNo_div, edgeNo]
  cases e.2 <;> simp <;> omega

theorem edgeNo_injective : Function.Injective (edgeNo num : SplitEdge J → ℕ) := by
  intro e e' h
  have h1 := congrArg (· / 2) h
  have h2 := congrArg isPlus h
  simp only [edgeNo_div] at h1
  rw [isPlus_edgeNo, isPlus_edgeNo] at h2
  exact Prod.ext (num.injective (Fin.ext h1)) h2

theorem vertexNumber_injective : Function.Injective (vertexNumber : Option (Fin n) → ℕ) := by
  intro v v' h
  cases v with
  | none =>
    cases v' with
    | none => rfl
    | some v' => exact absurd h (Nat.ne_of_gt v'.2)
  | some v =>
    cases v' with
    | none => exact absurd h (Nat.ne_of_lt v.2)
    | some v' => exact congrArg some (Fin.ext h)

theorem splitNumber_lt (x : SplitVertex J) : splitNumber num x < n + 1 + A.k := by
  cases x with
  | inl v => exact lt_of_le_of_lt (vertexNumber_le v) (by omega)
  | inr i => exact Nat.add_lt_add_left (num i).2 _

theorem splitNumber_injective : Function.Injective (splitNumber num : SplitVertex J → ℕ) := by
  intro x x' h
  cases x with
  | inl v =>
    have h1 := vertexNumber_le v
    cases x' with
    | inl v' => exact congrArg _ (vertexNumber_injective h)
    | inr i => change vertexNumber v = n + 1 + num i at h; omega
  | inr i =>
    cases x' with
    | inl v =>
      have h1 := vertexNumber_le v
      change n + 1 + num i = vertexNumber v at h
      omega
    | inr i' =>
      change n + 1 + (num i : ℕ) = n + 1 + num i' at h
      exact congrArg _ (num.injective (Fin.ext (by omega)))

/-- The names of the vertices. -/
noncomputable def vertexEquiv (hA : A.Stores J num) : SplitVertex J ≃ Fin (A.n + 1 + A.k) :=
  Equiv.ofBijective (fun x => ⟨splitNumber num x, by rw [hA.n_eq]; exact splitNumber_lt x⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x x' h => splitNumber_injective (Fin.mk.inj_iff.1 h), ?_⟩
    have := Fintype.card_congr num
    rw [Fintype.card_fin] at this
    rw [Fintype.card_sum, this, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, hA.n_eq]

theorem vertexEquiv_val (hA : A.Stores J num) (x : SplitVertex J) :
    (vertexEquiv hA x : ℕ) = splitNumber num x := rfl

theorem srcOf_edgeNo (hA : A.Stores J num) (e : SplitEdge J) :
    srcOf A (edgeNo num e) = splitNumber num (J.splitGraph.src e) := by
  rw [srcOf, edgeNo_div, hA.n_eq]
  rfl

theorem tgtOf_edgeNo (hA : A.Stores J num) (e : SplitEdge J) :
    tgtOf A (edgeNo num e) = splitNumber num (J.splitGraph.tgt e) := by
  rw [tgtOf, isPlus_edgeNo, arcAt_eq hA e.1 (edgeNo_div e)]
  change _ = vertexNumber (if e.2 then _ else _)
  cases e.2 <;> rfl

theorem ends_lt (hA : Bounds A) {e : ℕ} (he : e < 2 * A.k) :
    srcOf A e < A.n + 1 + A.k ∧ tgtOf A e < A.n + 1 + A.k := by
  obtain ⟨h1, h2, -⟩ := hA.arc e he
  rw [srcOf, tgtOf]
  refine ⟨by omega, ?_⟩
  split <;> omega

theorem edges_testInput (hA : Bounds A) (j : ℕ) (p : List ℤ) :
    (testInput A (edgeList A j p)).G.edges.map (fun e => ((e.1 : ℕ), (e.2 : ℕ))) =
      (List.range (2 * A.k)).map fun e => (srcOf A e, tgtOf A e) := by
  have h := toEdge_map (N := A.n + 1 + A.k) (l := (edgeList A j p).map fun e => (e.1, e.2.1)) ?_
  · exact h.trans (by simp [edgeList, edgeData])
  · intro e he
    simp only [edgeList, List.map_map, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact ends_lt hA hi

theorem m_testInput (hA : Bounds A) (j : ℕ) (p : List ℤ) :
    (testInput A (edgeList A j p)).G.m = 2 * A.k := by
  simpa using congrArg List.length (edges_testInput hA j p)

theorem ends_testInput (hA : Bounds A) (e : Fin (testInput A (edgeList A j p)).G.m) :
    (((testInput A (edgeList A j p)).G.graph.src e : ℕ) = srcOf A e) ∧
      (((testInput A (edgeList A j p)).G.graph.tgt e : ℕ) = tgtOf A e) := by
  have he : (e : ℕ) < 2 * A.k := (m_testInput hA j p) ▸ e.2
  have h := congrArg (fun l => l[(e : ℕ)]?) (edges_testInput hA j p)
  simp only [List.getElem?_map, List.getElem?_range he, Option.map_some,
    List.getElem?_eq_getElem e.2, Option.some.injEq, Prod.mk.injEq] at h
  exact h

/-- The names of the edges. -/
noncomputable def edgeEquiv (hA : A.Stores J num) (hB : Bounds A) (j : ℕ) (p : List ℤ) :
    SplitEdge J ≃ Fin (testInput A (edgeList A j p)).G.m :=
  Equiv.ofBijective (fun x => ⟨edgeNo num x, by rw [m_testInput hB]; exact edgeNo_lt x⟩) <| by
    have _ := hA
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x x' h => edgeNo_injective (Fin.mk.inj_iff.1 h), ?_⟩
    rw [Lemma5_8.card_splitEdge, Fintype.card_fin, m_testInput hB, k_eq num]

theorem edgeEquiv_val (hA : A.Stores J num) (hB : Bounds A) (e : SplitEdge J) :
    (edgeEquiv hA hB j p e : ℕ) = edgeNo num e := rfl

theorem scaleAt_eq (hA : A.Stores J num) (j : ℕ) : scaleAt J j = 2 ^ j / 2 ^ (10 * A.h) := by
  rw [scaleAt, FlowInstance.bigN, hA.h_eq]
  push_cast
  rw [← pow_mul, mul_comm (J.logN) 10]

theorem priceVector_eq (hA : A.Stores J num) (p : List ℤ) (x : SplitVertex J) :
    priceVector num p x = (p.getD (splitNumber num x) 0 : ℝ) / 2 ^ (12 * A.h) := by
  rw [priceVector, dyadic, hA.h_eq]

/-- The scaled reduced costs. -/
theorem scaledCost_eq (hA : A.Stores J num) (j : ℕ) (p : List ℤ) (e : SplitEdge J) :
    J.scaledCost (scaleAt J j) (priceVector num p) e =
      (costOf A j p (edgeNo num e) : ℝ) / 2 ^ (22 * A.h) := by
  have h1 : J.offset e = ((if isPlus (edgeNo num e) then
      (arcAt A (edgeNo num e)).2.2.2 * 2 ^ (17 * A.h) else 0 : ℤ) : ℝ) / 2 ^ (12 * A.h) := by
    rw [isPlus_edgeNo, arcAt_eq hA e.1 (edgeNo_div e), FlowInstance.offset, FlowInstance.bigN,
      ← hA.h_eq]
    cases e.2
    · simp
    · simp only [ite_true]
      push_cast
      rw [show 17 * A.h = 5 * A.h + 12 * A.h by ring, pow_add, ← pow_mul, mul_comm A.h 5]
      field_simp
  have h2 : (J.splitIncidenceᵀ *ᵥ priceVector num p) e =
      priceVector num p (J.splitGraph.tgt e) - priceVector num p (J.splitGraph.src e) :=
    incidence_transpose_mulVec _ _ _
  simp only [FlowInstance.scaledCost, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h1, h2,
    priceVector_eq hA, scaleAt_eq hA, costOf, srcOf_edgeNo hA, tgtOf_edgeNo hA]
  push_cast
  rw [show 22 * A.h = 10 * A.h + 12 * A.h by ring, pow_add]
  field_simp

theorem edgeScales_eq (hA : A.Stores J num) (j : ℕ) (p : List ℤ) (e : SplitEdge J) :
    J.edgeScales (scaleAt J j) (priceVector num p) e =
      (2 ^ expOf A (costOf A j p (edgeNo num e)))⁻¹ := by
  rw [FlowInstance.edgeScales, scaledCost_eq hA, edgeScale_eq]

theorem scale_testInput (hB : Bounds A) (e : Fin (testInput A (edgeList A j p)).G.m) :
    (testInput A (edgeList A j p)).scale e = (2 ^ expOf A (costOf A j p e))⁻¹ := by
  have he : (e : ℕ) < 2 * A.k := (m_testInput hB j p) ▸ e.2
  have h : (testInput A (edgeList A j p)).a.getD e 0 = -(expOf A (costOf A j p e) : ℤ) := by
    simp [testInput, edgeList, edgeData, List.getD_eq_getElem?_getD, he]
  rw [TestInput.scale, h, _root_.zpow_neg, zpow_natCast]

/-- The stored graph is the split graph, with the names `vertexEquiv` and `edgeEquiv`. -/
theorem renames (hA : A.Stores J num) (hB : Bounds A) (j : ℕ) (p : List ℤ) :
    Renames J.splitGraph (testInput A (edgeList A j p)).G.graph
      (J.edgeScales (scaleAt J j) (priceVector num p)) (testInput A (edgeList A j p)).scale
      (vertexEquiv hA) (edgeEquiv hA hB j p) := by
  refine ⟨fun e => Fin.ext ?_, fun e => Fin.ext ?_, fun e => ?_⟩
  · exact (ends_testInput hB _).1.trans (srcOf_edgeNo hA e)
  · exact (ends_testInput hB _).2.trans (tgtOf_edgeNo hA e)
  · rw [scale_testInput hB, edgeScales_eq hA]
    rfl

/-- `γ y⁰ - X`. -/
theorem flowOf_eq (hA : A.Stores J num) (hB : Bounds A) (j : ℕ) (p : List ℤ) (e : SplitEdge J) :
    scaleAt J j * J.midpoint e - J.trialFlow (scaleAt J j) (priceVector num p) e =
      (flowOf A j (costOf A j p (edgeNo num e)) (edgeNo num e) : ℝ) / 2 ^ (22 * A.h) := by
  set s := costOf A j p (edgeNo num e) with hs
  have h1 : J.trialFlow (scaleAt J j) (priceVector num p) e = ((-s).toNat : ℝ) / 2 ^ (22 * A.h) := by
    have h3 : (((-s).toNat : ℕ) : ℝ) = max (-(s : ℝ)) 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_eq_max (-s))
      push_cast at this
      exact this
    rw [FlowInstance.trialFlow, scaledCost_eq hA, ← hs, h3, negPart_def,
      ← max_div_div_right (by positivity), zero_div, neg_div]
  have h2 : (2 : ℝ) ^ (12 * A.h) = 2 * 2 ^ (12 * A.h - 1) := by
    rw [← pow_succ']
    congr 1
    have := hB.h_ge
    omega
  rw [h1, flowOf, arcAt_eq hA e.1 (edgeNo_div e), FlowInstance.midpoint, scaleAt_eq hA]
  push_cast
  rw [show 22 * A.h = 10 * A.h + 12 * A.h by ring, pow_add, pow_add, h2]
  field_simp

end Names

end MinCostFlowRandomizedNearLinear.Lemma4_13
