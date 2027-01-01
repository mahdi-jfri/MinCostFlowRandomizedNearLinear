module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_3
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeLoop
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeOutputProgram

/-!
# Helpers for Lemma 8.29: Algorithm 6

The main loop and then the output. Everything here is about the tuple `Ctx` and the two programs in `Subroutines`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

variable {Out : Type} (B : Subroutines Out)

/-- The program of Algorithm 6. -/
def treeL (x : Ctx × List Bool) : List (Option ℕ) := outputL x.1 (loopL B x.1 x.2 x.1.κ)

/-- The output is the output of Algorithm 6 with the choices `rules`. -/
theorem treeL_spec (c : Ctx) (hc : c.Ok) (h0 : 0 < c.n) (β : List Bool) :
    ∃ T, (rules B c h0).IsOutput (outcome c β) T ∧ StoresL T (treeL B (c, β)) := by
  obtain ⟨T, i', h1', htop', hmin', hT⟩ :=
    Lemma8_3.exists_output hc.valid (rules_isValid B c hc h0) (outcome c β)
  obtain ⟨i, h1, h2, h3, h4, htop⟩ := loopL_top B c hc h0 β
  have hi : i' = i := by
    rcases Nat.lt_trichotomy i' i with h | h | h
    · exact absurd htop' (h4 i' h1' h)
    · exact h
    · have := hmin' i h1 h
      rw [Lemma8_23.partsOf_eq _ h1 h.le] at this
      exact absurd htop this
  subst hi
  refine ⟨T, ⟨i', h1', htop', hmin', hT⟩, ?_⟩
  have h5 := outputL_stores c hc _ i' (isSequence_of B c hc h0 β h1 h2).bot h1 ⟨hT.1, hT.2⟩
  rw [← h3] at h5
  exact h5

theorem computes_treeL : Computes (Ctx.layout.prod Layout.bool.list) Layout.nat.option.list (treeL B)
    TreeDom (fun x => x.1.κ) fun x => x.1.κ * (x.1.rounds * budget x.1) := by
  refine app (F := fun x : Ctx × List Bool => (x.1, loopL B x.1 x.2 x.1.κ)) 1 computes_output
    (pair (fst self) (computes_loop B)) (fun x hx => ?_) (fun _ _ => le_mul_succ _ le_rfl) fun x hx => ?_
  · have h0 : 0 < x.1.n := by have := hx.1.two_le; omega
    obtain ⟨i, h1, h2, h3, -⟩ := loopL_top B x.1 hx.1 h0 x.2
    refine ⟨hx.1, ?_, fun l hl => ?_⟩
    · change (loopL B x.1 x.2 x.1.κ).length ≤ x.1.κ
      rw [h3, List.length_map, length_seq]
      exact h2.trans hx.1.valid.κ₀_le
    · change l ∈ loopL B x.1 x.2 x.1.κ at hl
      rw [h3] at hl
      obtain ⟨P, -, rfl⟩ := List.mem_map.mp hl
      exact ⟨length_labels P, mem_labels_lt P⟩
  · have h1 := Nat.mul_le_mul_left x.1.κ ((base_le_budget hx.1).trans (budget_le hx.1))
    dsimp only
    omega

end TreeProgram

end MinCostFlowRandomizedNearLinear
