module

public import MinCostFlowRandomizedNearLinear.Program.Section4Data
public import MinCostFlowRandomizedNearLinear.Program.SearchTree
public import MinCostFlowRandomizedNearLinear.Program.Prepare.Correct
public import MinCostFlowRandomizedNearLinear.Program.Prepare.Run
public import MinCostFlowRandomizedNearLinear.Statement.Main

/-!
# The preparation of Algorithm 2

"Time of one attempt" in the proof of Theorem 1.1: the program reads the instance, groups parallel arcs with
a balanced search tree, builds the augmented instance, and finds `N = 2^h` by repeated doubling.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-- **The preparation in Algorithm 2.** One program reads an instance with `n ≥ 1` vertices as Theorem 1.1
writes it, finds out whether its net inflows sum to zero, and, if they do, builds the augmented instance
(Definition 4.4) and its parameters (Definition 4.6). It takes `O(log k)` word operations for each vertex and
each arc, and `O(h)` further ones. -/
theorem prepare_program : ∃ F : AnyInstance → Prepared,
    (∀ (n m : ℕ) (J : FlowInstance (Fin n) (Fin m)), 1 ≤ n →
      ((F ⟨n, m, J⟩).balanced = true ↔ ∑ v, J.inflow v = 0) ∧
      (F ⟨n, m, J⟩).arcs.length = m ∧ (F ⟨n, m, J⟩).A.h ≤ J.logN ∧ (F ⟨n, m, J⟩).A.k ≤ J.numArcs ∧
      (∑ v, J.inflow v = 0 → ∃ num, (F ⟨n, m, J⟩).Stores J num)) ∧
    Computes (Layout.input fun x : AnyInstance => x.2.2.encode) Prepared.layout F (fun x => 1 ≤ x.1)
      (fun x => x.2.2.logN + Nat.size x.2.1)
      (fun x => (x.1 + x.2.1) * Nat.size x.2.2.numArcs + x.2.2.logN) := by
  open PrepareProgram in
  refine ⟨fun x => prep (rawOf x), fun n m J hn => ⟨balanced_iff J, List.length_ofFn,
    (exponent_eq J hn).le, (allArcs_length J hn).le, fun _ => ⟨numbering J hn, stores J hn⟩⟩, ?_⟩
  let bounds : AnyInstance → ℕ × ℕ := fun x =>
    (x.2.2.logN + Nat.size x.2.1, Nat.size x.2.2.numArcs)
  have h₁ : Computes (Layout.input fun x : AnyInstance => x.2.2.encode) (rawL.prod ghostL)
      (fun x => (rawOf x, bounds x)) (fun x => 1 ≤ x.1) (fun x => x.2.2.logN + Nat.size x.2.1)
      (fun _ => 0) :=
    Computes.pair₀ (rawOf_computes.weaken 1 (fun _ _ => trivial) (fun _ _ => rfl)
      (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _) (Computes.nothing bounds _ _ _)
  refine (prep_computes.comp h₁ (fun x hx => good x.2.2 hx) fun _ _ => le_rfl).weaken 2
    (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => ?_
  have h2 : 1 ≤ Nat.size x.2.2.numArcs := (good x.2.2 hx).pos
  have h3 : Nat.size x.2.1 ≤ x.2.1 := Nat.size_le.2 Nat.lt_two_pow_self
  have h4 := Nat.le_mul_of_pos_right x.2.1 h2
  have h5 : (arcsOf x.2.2).length = x.2.1 := List.length_ofFn
  change 0 + ((x.1 + (arcsOf x.2.2).length) * Nat.size x.2.2.numArcs + (x.2.2.logN + Nat.size x.2.1)) ≤ _
  rw [h5]
  have h6 := Nat.add_mul x.1 x.2.1 (Nat.size x.2.2.numArcs)
  omega

end MinCostFlowRandomizedNearLinear
