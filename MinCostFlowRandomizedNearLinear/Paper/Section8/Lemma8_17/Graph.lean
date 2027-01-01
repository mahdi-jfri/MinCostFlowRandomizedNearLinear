module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms

/-! # Facts on the graph `H` of Section 8 -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

namespace Lemma8_17

variable {V E : Type*} [Fintype V] [Fintype E] {H : CutGraph V E}

/-- The weight of a set of edges as a sum over all edges. -/
theorem weightOf_eq (p : E → Prop) [DecidablePred p] :
    H.weightOf p = ∑ e, if p e then H.w e else 0 := by
  unfold CutGraph.weightOf
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem weightOf_mono {p q : E → Prop} (h : ∀ e, p e → q e) : H.weightOf p ≤ H.weightOf q := by
  classical
  unfold CutGraph.weightOf
  refine Finset.sum_le_sum_of_subset fun e he => ?_
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨he.1, h e he.2⟩

/-- `d(V) ≤ 2 W`. -/
theorem sum_crossing_le (P : Setoid V) : ∑ v, H.crossing P v ≤ 2 * H.W := by
  classical
  unfold CutGraph.crossing CutGraph.W
  simp only [weightOf_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  calc ∑ v, (if H.IsEnd e v ∧ ¬P (H.graph.src e) (H.graph.tgt e) then H.w e else 0)
      ≤ ∑ v, ((if H.graph.src e = v then H.w e else 0) + if H.graph.tgt e = v then H.w e else 0) := by
        refine Finset.sum_le_sum fun v _ => ?_
        unfold CutGraph.IsEnd
        split_ifs with h h1 h2 h2 <;> first | omega | (exfalso; tauto)
    _ = 2 * H.w e := by
        rw [Finset.sum_add_distrib]
        simp [two_mul]

theorem crossing_le (P : Setoid V) (v : V) : H.crossing P v ≤ H.W := by
  classical
  rw [CutGraph.crossing, weightOf_eq]
  exact Finset.sum_le_sum fun e _ => by split_ifs <;> simp

/-- A nonempty set without an edge that leaves it is everything. -/
theorem exists_leaving (hH : H.IsValid) {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e, ¬(H.graph.src e ∈ S ↔ H.graph.tgt e ∈ S) := by
  by_contra hne
  push Not at hne
  have : u ∈ S ↔ v ∈ S := by
    clear hu hv
    induction hH.connected u v with
    | rel x y h => obtain ⟨e, rfl, rfl⟩ := h; exact hne e
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y w _ _ ih ih' => exact ih.trans ih'
  exact hv (this.mp hu)

/-- If no edge crosses `P`, then `P` has one block. -/
theorem eq_top_of_sum_crossing (hH : H.IsValid) {P : Setoid V} (h : ∑ v, H.crossing P v = 0) :
    P = ⊤ := by
  classical
  refine Setoid.eq_top_iff.mpr fun u v => ?_
  by_contra hne
  obtain ⟨e, he⟩ := exists_leaving hH (S := {x | P u x}) (P.refl u) hne
  have h0 : H.crossing P (H.graph.src e) = 0 := (Finset.sum_eq_zero_iff.mp h) _ (Finset.mem_univ _)
  have hc : ¬P (H.graph.src e) (H.graph.tgt e) := fun hP =>
    he ⟨fun h => P.trans h hP, fun h => P.trans h (P.symm hP)⟩
  rw [CutGraph.crossing, weightOf_eq] at h0
  have := (Finset.sum_eq_zero_iff.mp h0) e (Finset.mem_univ _)
  rw [ite_eq_left ⟨.inl rfl, hc⟩] at this
  exact (hH.w_pos e).ne' this

theorem variation_nonneg (z : V → ℝ) : 0 ≤ H.variation z :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- "The graph `H` is connected and its weights are at least one, so all prices differ by at most `|z|_H`."
We grow a set around `u` in which the edges already pay for all differences from `z u`. -/
theorem abs_sub_le_variation (hH : H.IsValid) (z : V → ℝ) (u v : V) :
    |z v - z u| ≤ H.variation z := by
  classical
  let inside : Finset V → Finset E := fun S =>
    Finset.univ.filter fun e => H.graph.src e ∈ S ∧ H.graph.tgt e ∈ S
  let cost : E → ℝ := fun e => (H.w e : ℝ) * |z (H.graph.src e) - z (H.graph.tgt e)|
  have hcost : ∀ e, 0 ≤ cost e := fun e => by positivity
  have hge : ∀ e, |z (H.graph.src e) - z (H.graph.tgt e)| ≤ cost e := fun e =>
    le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hH.w_pos e)
  let good : Finset V → Prop := fun S => u ∈ S ∧ ∀ x ∈ S, |z x - z u| ≤ ∑ e ∈ inside S, cost e
  have h0 : good {u} := by
    refine ⟨Finset.mem_singleton_self u, fun x hx => ?_⟩
    rw [Finset.mem_singleton.mp hx, sub_self, abs_zero]
    exact Finset.sum_nonneg fun e _ => hcost e
  obtain ⟨S, hS, hmax⟩ := (Finset.univ.filter good).exists_max_image Finset.card
    ⟨{u}, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  have hv : v ∈ S := by
    by_contra hv
    obtain ⟨e, he⟩ := exists_leaving hH (S := (S : Set V)) (u := u) (v := v) hS.1 hv
    -- The edge `e` joins a vertex `x` of `S` and a vertex `y` outside.
    obtain ⟨x, y, hx, hy, hin, hxy⟩ : ∃ x y, x ∈ S ∧ y ∉ S ∧
        (H.graph.src e ∈ insert y S ∧ H.graph.tgt e ∈ insert y S) ∧ |z y - z x| ≤ cost e := by
      by_cases hs : H.graph.src e ∈ S
      · refine ⟨_, H.graph.tgt e, hs, fun ht => he ⟨fun _ => ht, fun _ => hs⟩,
          ⟨Finset.mem_insert_of_mem hs, Finset.mem_insert_self _ _⟩, ?_⟩
        rw [abs_sub_comm]
        exact hge e
      · have ht : H.graph.tgt e ∈ S := by
          by_contra ht
          exact he ⟨fun h => absurd h hs, fun h => absurd h ht⟩
        exact ⟨_, _, ht, hs, ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ht⟩, hge e⟩
    have hnot : e ∉ inside S := fun h => by
      have := (Finset.mem_filter.mp h).2
      exact he ⟨fun _ => this.2, fun _ => this.1⟩
    have hsub : insert e (inside S) ⊆ inside (insert y S) := by
      intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩
      · have := (Finset.mem_filter.mp h).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem this.1,
          Finset.mem_insert_of_mem this.2⟩
    have hle : cost e + ∑ e ∈ inside S, cost e ≤ ∑ e ∈ inside (insert y S), cost e := by
      rw [← Finset.sum_insert hnot]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hcost e
    have hbig : good (insert y S) := by
      refine ⟨Finset.mem_insert_of_mem hS.1, fun x' hx' => ?_⟩
      rcases Finset.mem_insert.mp hx' with rfl | h
      · have := abs_sub_le (z x') (z x) (z u)
        linarith [hS.2 x hx]
      · linarith [hS.2 x' h, hcost e]
    have := hmax _ hbig
    rw [Finset.card_insert_of_notMem hy] at this
    omega
  exact (hS.2 v hv).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => hcost e)

/-- `2 W ≤ 2^κ`. -/
theorem two_mul_W_le (hH : H.IsValid) : 2 * H.W ≤ 2 ^ H.κ := by
  have h1 : 2 ^ 16 * (H.size + H.W) ≤ 2 ^ H.κ₀ := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ H.κ₀ ≤ 2 ^ H.κ := Nat.pow_le_pow_right (by norm_num) hH.κ₀_le
  omega

theorem K_pos (hH : H.IsValid) : 0 < H.K := by
  have := hH.κ_ge
  unfold CutGraph.K
  omega

theorem m_pos (hH : H.IsValid) : 0 < H.m := by
  have := K_pos hH
  rcases hH.m_eq with h | h <;> rw [h] <;> positivity

theorem Q₀_pos (hH : H.IsValid) : 0 < H.Q₀ := by
  have := K_pos hH
  have := m_pos hH
  have := hH.κ_ge
  unfold CutGraph.Q₀ CutGraph.A CutGraph.Γ CutGraph.Λ
  positivity

/-- The split of a round is a split network as in Definition 8.6. -/
theorem roundData_isValid {P : ℕ → Setoid V} {i : ℕ} (hP : IsSequence H P i)
    (cand : Setoid V) (isLeft : V → Bool) : (roundData H P i cand isLeft).IsValid H := by
  have hν : ∀ v, (roundData H P i cand isLeft).ν v = H.crossing (P i) v := by
    intro v
    simp only [SplitData.ν, roundData]
    split_ifs <;> simp
  refine ⟨hP.bot, hP.i_range, .inr rfl, fun v => (hν v).ge, ?_⟩
  simp only [hν]
  exact (sum_crossing_le _).trans (by omega)

end Lemma8_17

end MinCostFlowRandomizedNearLinear
