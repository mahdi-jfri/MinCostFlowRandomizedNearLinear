module

public import MinCostFlowRandomizedNearLinear.Program.Section6.CostTotal

/-!
# Lemma 5.6: the program and its two parts
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ : Type*} {good : ℕ → S → ρ → Prop} {τ : S → ℕ} {approx : ℕ × S × ρ × ℤ → ℤ}
  {A : Layout S} {B : Layout ρ}

/-- A row rule, to have a setting also when no row rules are given. -/
theorem isRowRule_id : IsRowRule fun z => (z, 0) := ⟨fun z => add_zero z, fun z => by dsimp only; linarith⟩

/-- The stored column trees describe the setting for all row rules and all vectors `r`. -/
theorem exists_trees {F : ℕ × ℕ × SparseRows × ℕ → List TreeNode}
    (hF : ∀ h L M C, TreesValid (h, L, M, C) → ∃ tree : Fin C → Option (RowTree (Fin M.length)),
      (∀ j T, tree j = some T → IsColumnTree (fun i => M.matrix M.length C i j) T) ∧
      (∀ j, tree j = none ↔ ∀ i, M.matrix M.length C i j = 0) ∧
      ∀ X : CalcData (Fin M.length) (Fin C), X.M = M.matrix _ _ → X.tree = tree →
        StoresTrees X (F (h, L, M, C))) {X : CalcInput S ρ} (hX : X.IsValid good τ) :
    ∃ tree, ∀ rule r, (∀ i, IsRowRule (rule i)) →
      ∃ nm, Stored (dataOf X rule r tree) (nodesOf F X) X.rows (lhOf X.L) nm := by
  obtain ⟨tree, h1, h2, h3⟩ := hF X.h X.L X.rows X.cols (treesValid hX)
  exact ⟨tree, fun rule r hrule => exists_stored hX (dataOf_valid hX hrule h1 h2)
    (h3 (dataOf X rule r tree) rfl rfl)⟩

/-- Lemma 5.6. The program is `algorithm`, with the program for the column trees. -/
theorem lemma_program
    (hrule : Computes (Layout.nat.prod (A.prod (B.prod .int))) .int approx
      (fun x => good x.1 x.2.1 x.2.2.1 ∧ |x.2.2.2| ≤ 2 ^ (1400 * x.1)) (fun x => x.1)
      (fun x => τ x.2.1)) :
    ∃ F : CalcInput S ρ → Option (List ℤ),
      (∀ X, X.IsValid good τ → ∀ rule r, X.Describes approx rule r →
        (∃ ustar π, IsWitness X.M rule r X.D X.ε ustar π) →
        ∃ out, F X = some out ∧ ∃ avg, IsPriceCalculation X.M rule r X.D X.ε (X.value out) avg) ∧
      (∀ X, X.IsValid good τ → ∀ out, F X = some out →
        out.length = X.cols ∧ ∀ a ∈ out, |a| ≤ 2 ^ (300 * X.h)) ∧
      Computes (CalcInput.layout A B) Layout.int.list.option F (CalcInput.IsValid good τ)
        (fun X => X.h) (fun X => X.D * X.L ^ 2 * X.h * τ X.par * 2 ^ X.q) := by
  obtain ⟨Ft, h1, h2⟩ := columnTrees_program
  refine ⟨algorithm approx Ft, fun X hX rule r hd hw => ?_, fun X _ out h => algorithm_out h,
    algorithm_comp hrule (fun X hX => ?_) h2⟩
  · obtain ⟨ustar, π, hw⟩ := hw
    obtain ⟨tree, ht⟩ := exists_trees h1 hX
    obtain ⟨nm, hs⟩ := ht rule r hd.isRowRule
    exact algorithm_correct hs hX hd hw
  · obtain ⟨tree, ht⟩ := exists_trees h1 hX
    obtain ⟨nm, hs⟩ := ht (fun _ z => (z, 0)) 0 fun _ => isRowRule_id
    exact ⟨_, _, tree, nm, hs⟩

end CalcProgram

end MinCostFlowRandomizedNearLinear
