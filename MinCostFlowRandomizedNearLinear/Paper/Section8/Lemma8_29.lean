module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_3

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

/-- **Lemma 8.29**, the part about the tree. For both choices of `m` in Definition 8.4 and for every outcome,
Algorithm 6 returns a cut tree of `H` in which every node with children has at least two of them and in which
every leaf has at most `κ₀` nonroot nodes above it, including itself. The time and the number of random bits
are in `lemma_8_29`. -/
theorem lemma_8_29_tree {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid)
    (o : Outcome H) :
    (∃ T, 𝓡.IsOutput o T) ∧ ∀ T, 𝓡.IsOutput o T → T.IsBranching ∧ ∀ v, T.depth v ≤ H.κ₀ := by
  refine ⟨Lemma8_3.exists_output hH h𝓡 o, fun T hT => ?_⟩
  obtain ⟨i, _, _, hmin, hleaves, hunique⟩ := hT
  have hS : Lemma8_23.IsSuppressed (𝓡.partsOf o i) i T := ⟨hleaves, hunique⟩
  exact ⟨Lemma8_3.isBranching hS, fun v =>
    (Lemma8_3.depth_le hS v).trans (Lemma8_23.index_le hH h𝓡 o hmin)⟩

end MinCostFlowRandomizedNearLinear
