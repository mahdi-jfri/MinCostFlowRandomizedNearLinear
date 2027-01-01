module

public import MinCostFlowRandomizedNearLinear.Program.Section4Data
public import MinCostFlowRandomizedNearLinear.Program.Arrays
public import MinCostFlowRandomizedNearLinear.Program.Finish.FillLoop
public import MinCostFlowRandomizedNearLinear.Program.Finish.Residual

/-!
# The steps of Algorithm 2 after its loop

Undoing the grouping (Lemma 4.21(a)) and the set `A` of Lemma 4.20(b).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-- **Lemma 4.21(a)**, with its running time. One program gets an integral feasible flow of the grouped
instance, as the first entries of a list with the numbers of the arcs of the augmented instance. In linear
time it computes an integral feasible flow of the given instance, and all prices that certify the first flow
certify the second one. -/
theorem lemma_4_21_program : ∃ F : Prepared × List ℕ → List ℕ,
    (∀ (n m : ℕ) (J : FlowInstance (Fin n) (Fin m)) (P : Prepared)
      (num : J.groups ⊕ Fin n × Bool ≃ Fin P.A.k), 1 ≤ n → ∑ v, J.inflow v = 0 → P.Stores J num →
      ∀ f, f.length = P.A.k → J.grouped.IsFeasible (fun g => flowVector num f (.inl g)) →
        (F (P, f)).length = m ∧ J.IsFeasible (fun i => ((F (P, f)).getD i 0 : ℝ)) ∧
        ∀ q, J.grouped.IsCertifying (fun g => flowVector num f (.inl g)) q →
          J.IsCertifying (fun i => ((F (P, f)).getD i 0 : ℝ)) q) ∧
    Computes (Prepared.layout.prod Layout.nat.list) Layout.nat.list F
      (fun x => x.1.IsStored ∧ x.2.length = x.1.A.k ∧ ∀ a ∈ x.2, a ≤ 2 ^ (32 * x.1.A.h))
      (fun x => x.1.size) (fun x => x.1.arcs.length + x.1.A.k) := by
  refine ⟨FillProgram.newFlow, fun n m J P num _ _ hP f _ hfeas => ?_,
    BoxProgram.mono FillProgram.computes_newFlow (fun x hx => ?_) 1 fun _ _ => by omega⟩
  · have hm := FillProgram.arcs_length hP
    have e : (fun i : Fin m => ((FillProgram.newFlow (P, f)).getD i 0 : ℝ)) =
        fun i : Fin m => (FillProgram.share (P, f) i : ℝ) := funext fun i => by
      rw [FillProgram.getD_newFlow (P, f) (by rw [hm]; exact i.isLt)]
    rw [e]
    exact ⟨by simpa [FillProgram.newFlow] using hm, FillProgram.share_correct hP f hfeas⟩
  · obtain ⟨⟨n, m, J, num, -, -, hP⟩, h1, h2⟩ := hx
    exact FillProgram.dom_of_stores hP h1 h2

/-- **The set `A` of Lemma 4.20(b).** One program computes, in linear time, which vertices of the grouped
instance can be reached by residual steps along arcs of the grouped instance from some vertex `v` with
`f_{vr} > 0`. -/
theorem reachedSet_program : ∃ F : StoredInstance × List ℕ → List Bool,
    (∀ (n m : ℕ) (J : FlowInstance (Fin n) (Fin m)) (A : StoredInstance)
      (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k), 1 ≤ n → ∑ v, J.inflow v = 0 → A.Stores J num →
      ∀ f, f.length = A.k → (F (A, f)).length = n ∧
        ∀ v : Fin n, (F (A, f)).getD v false = true ↔ v ∈ J.reachedSet (flowVector num f)) ∧
    Computes (StoredInstance.layout.prod Layout.nat.list) Layout.bool.list F
      (fun x => x.1.IsStored ∧ x.2.length = x.1.k ∧ ∀ a ∈ x.2, a ≤ 2 ^ (32 * x.1.h))
      (fun x => x.1.h) (fun x => x.1.k) := by
  obtain ⟨F, hF, hc⟩ := ReachProgram.exists_program
  refine ⟨F, fun n m J A num hn _ hS f hf => ?_, BoxProgram.mono hc
    (fun x hx => ⟨CheckProgram.good_of_isStored hx.1, hx.2.1⟩) 1 fun _ _ => by omega⟩
  obtain ⟨h1, h2⟩ := hF (A, f) ⟨CheckProgram.good hS hn, hf⟩
  dsimp only at h1 h2
  rw [hS.n_eq] at h1 h2
  exact ⟨h1, fun v => (h2 v v.isLt).trans (ReachProgram.reach_iff hS f v)⟩

end MinCostFlowRandomizedNearLinear
