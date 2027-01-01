module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# Helpers for Section 8: sums over ends of edges, parameters, and the balance of a flow

`sum_ends` changes a sum over vertices and edges at them into a sum over edges. `sum_by_parts` is
the step "multiply the net inflow of every node by its price, and add" of Lemma 8.9.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

open scoped Classical

namespace CutGraph

variable {H : CutGraph V E}

omit [Fintype V] in
theorem weightOf_cast (H : CutGraph V E) (p : E → Prop) :
    (H.weightOf p : ℝ) = ∑ e, if p e then (H.w e : ℝ) else 0 := by
  rw [weightOf, Nat.cast_sum, Finset.sum_filter]

omit [Fintype V] in
theorem weightOf_mono (H : CutGraph V E) {p q : E → Prop} (h : ∀ e, p e → q e) :
    H.weightOf p ≤ H.weightOf q :=
  Finset.sum_le_sum_of_subset fun e he => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact h e he

/-- A sum over the vertices and the edges at them that satisfy `p` is a sum over these edges. -/
theorem sum_ends (H : CutGraph V E) (p : E → Prop) [DecidablePred p]
    (hp : ∀ e, p e → H.graph.src e ≠ H.graph.tgt e) (g : V → ℝ) :
    ∑ v, (H.weightOf (fun e => H.IsEnd e v ∧ p e) : ℝ) * g v =
      ∑ e, if p e then (H.w e : ℝ) * (g (H.graph.src e) + g (H.graph.tgt e)) else 0 := by
  simp_rw [weightOf_cast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : p e
  · have hne := hp e h
    trans ∑ v, ((if H.graph.src e = v then (H.w e : ℝ) * g v else 0) +
        if H.graph.tgt e = v then (H.w e : ℝ) * g v else 0)
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h1 : H.graph.src e = v
      · have h2 : H.graph.tgt e ≠ v := fun h2 => hne (h1.trans h2.symm)
        simp [IsEnd, h, h1, h2]
      · simp [IsEnd, h, h1]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true, h]
      ring
  · simp [h]

theorem IsValid.ne (hH : H.IsValid) (e : E) : H.graph.src e ≠ H.graph.tgt e :=
  fun h => hH.loopless e h

/-- `∑ d(v) g(v)` as a sum over the crossing edges. -/
theorem sum_crossing (hH : H.IsValid) (Q : Setoid V) (g : V → ℝ) :
    ∑ v, (H.crossing Q v : ℝ) * g v = ∑ e, if ¬Q (H.graph.src e) (H.graph.tgt e) then
      (H.w e : ℝ) * (g (H.graph.src e) + g (H.graph.tgt e)) else 0 :=
  H.sum_ends (fun e => ¬Q (H.graph.src e) (H.graph.tgt e)) (fun e _ => hH.ne e) g

/-- `d(V) ≤ 2 W`. -/
theorem sum_crossing_le (hH : H.IsValid) (Q : Setoid V) : ∑ v, H.crossing Q v ≤ 2 * H.W := by
  have h := sum_crossing hH Q fun _ => 1
  have : ((∑ v, H.crossing Q v : ℕ) : ℝ) ≤ ((2 * H.W : ℕ) : ℝ) := by
    simp only [mul_one] at h
    push_cast [W]
    rw [h, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have : (0 : ℝ) ≤ H.w e := Nat.cast_nonneg _
    split_ifs <;> linarith
  exact_mod_cast this

theorem IsValid.nonempty (hH : H.IsValid) : Nonempty V :=
  Fintype.card_pos_iff.1 (by have := hH.two_le; omega)

theorem IsValid.m_pos (hH : H.IsValid) : 1 ≤ H.m := by
  have hκ := hH.κ_ge
  have hK : 1 ≤ H.K := by unfold K; omega
  rcases hH.m_eq with h | h <;> rw [h]
  · exact hK
  · exact Nat.one_le_pow _ _ hK

theorem IsValid.Λ_ge (hH : H.IsValid) : 512 ≤ H.Λ := by
  have := hH.m_pos
  unfold Λ; omega

theorem IsValid.Q₀_ge (hH : H.IsValid) : 1 ≤ H.Q₀ := by
  have hκ : 0 < H.κ := lt_of_lt_of_le (by norm_num) hH.κ_ge
  have hm : 0 < H.m := hH.m_pos
  unfold Q₀ A Γ K Λ
  exact Nat.succ_le_of_lt (by positivity)

omit [Fintype V] in
theorem variation_nonneg (H : CutGraph V E) (z : V → ℝ) : 0 ≤ H.variation z :=
  Finset.sum_nonneg fun _ _ => by positivity

end CutGraph

/-- The split of a round is a valid split. -/
theorem roundData_isValid {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) (cand : Setoid V) (isLeft : V → Bool) :
    (roundData H P i cand isLeft).IsValid H := by
  have hν : ∀ v, (roundData H P i cand isLeft).ν v = H.crossing (P i) v := by
    intro v
    simp only [SplitData.ν, roundData]
    split_ifs <;> simp
  refine ⟨hP.bot, hP.i_range, .inr rfl, fun v => (hν v).ge, ?_⟩
  simp_rw [hν]
  exact (CutGraph.sum_crossing_le hH _).trans (by omega)

/-- The last split is a valid split. -/
theorem lastData_isValid {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) (cand : Setoid V) : (lastData H P i cand).IsValid H := by
  refine ⟨hP.bot, hP.i_range, .inl rfl, fun v => Nat.le_add_left _ _, ?_⟩
  simp only [SplitData.ν, lastData, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := CutGraph.sum_crossing_le hH cand
  have h2 := CutGraph.sum_crossing_le hH (P i)
  omega

namespace SplitData

variable {H : CutGraph V E} {S : SplitData V} {f : SplitFlow V E}

theorem group_one (h : S.P 1 = ⊥) (hi : 1 ≤ S.i) (v : V) : group S.P S.i 1 v = {v} := by
  ext v'
  simp only [group, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hv
    have := hv 1 le_rfl hi
    rw [h] at this
    exact (show v = v' from this).symm
  · rintro rfl l _ _
    exact (S.P l).refl _

/-- Every single vertex is a node. -/
theorem singleton_mem_nodes (h : S.P 1 = ⊥) (hi : 1 ≤ S.i) (v : V) : {v} ∈ S.nodes := by
  simp only [nodes, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨1, ⟨le_rfl, hi⟩, v, ?_⟩
  rw [group_one h hi, Finset.singleton_inter_of_mem]
  simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
  exact S.cand.refl v

theorem IsParent.unique {C C' C'' : Finset V} (h : S.IsParent C' C) (h' : S.IsParent C'' C) :
    C' = C'' :=
  (h.2.2.2 _ h'.2.1 h'.2.2.1).antisymm (h'.2.2.2 _ h.2.1 h.2.2.1)

omit [Fintype V] [Fintype E] in
theorem edgeCap_nonneg (e : E) : 0 ≤ S.edgeCap H e := by
  unfold edgeCap; split_ifs <;> positivity

theorem linkCap_nonneg (C : Finset V) : 0 ≤ S.linkCap H C := by
  unfold linkCap; split_ifs <;> positivity

/-- A sum over the parents of `C`, of which there is at most one. -/
theorem sum_parent {C C' : Finset V} (h : S.IsParent C' C) (g : Finset V → ℝ) :
    ∑ C'' ∈ S.nodes with S.IsParent C'' C, g C'' = g C' := by
  rw [Finset.sum_eq_single C']
  · intro C'' h1 h2
    exact absurd ((Finset.mem_filter.1 h1).2.unique h) h2
  · intro h1
    exact absurd (Finset.mem_filter.2 ⟨h.2.1, h⟩) h1

theorem link_eq_zero (hf : S.IsSplit H f) {C : Finset V} (h : ¬∃ C', S.IsParent C' C) :
    f.link C = 0 := by
  have := hf.link_le C
  rw [linkCap, ite_eq_right h, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- Multiply the net outflow of every node, which is zero, by its price `g`, and add. -/
theorem sum_by_parts (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i) (hf : S.IsSplit H f) (g : Finset V → ℝ) :
    ∑ e, f.edge e * (g {H.graph.src e} - g {H.graph.tgt e}) +
      ∑ v, (f.right v - f.left v) * g {v} +
      ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C, f.link C * (g C - g C') = 0 := by
  have h0 : ∑ C ∈ S.nodes, S.netOutflow H f C * g C = 0 :=
    Finset.sum_eq_zero fun C hC => by rw [hf.conserve C hC, zero_mul]
  have hA : ∀ X : V → ℝ,
      ∑ C ∈ S.nodes, (∑ v with C = {v}, X v) * g C = ∑ v, X v * g {v} := by
    intro X
    simp_rw [Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single {v}]
    · simp
    · intro C _ hC
      simp [hC]
    · exact fun h => absurd (singleton_mem_nodes h1 hi v) h
  have hB : ∀ s : E → V, ∑ v, (∑ e with s e = v, f.edge e) * g {v} = ∑ e, f.edge e * g {s e} := by
    intro s
    simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => by simp
  have hC : ∑ C ∈ S.nodes, (∑ C' ∈ S.nodes with S.IsParent C C', f.link C') * g C =
      ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C, f.link C * g C' := by
    simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    exact Finset.sum_comm
  have hD : ∀ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C, f.link C * (g C - g C') =
      f.link C * g C - ∑ C' ∈ S.nodes with S.IsParent C' C, f.link C * g C' := by
    intro C _
    by_cases h : ∃ C', S.IsParent C' C
    · obtain ⟨C', h⟩ := h
      rw [sum_parent h fun C' => f.link C * (g C - g C'), sum_parent h fun C' => f.link C * g C']
      ring
    · simp [link_eq_zero hf h]
  rw [Finset.sum_congr rfl hD, Finset.sum_sub_distrib, ← hC]
  simp only [netOutflow, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA,
    hB] at h0
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  linarith

end SplitData

end MinCostFlowRandomizedNearLinear
