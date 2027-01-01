module

public import MinCostFlowRandomizedNearLinear.Paper.Section5Defs
public import MinCostFlowRandomizedNearLinear.Program.Arithmetic
public import MinCostFlowRandomizedNearLinear.Program.EdgeRule.Program

/-!
# The program for the edge rule

The proof of Lemma 4.13 in Section 5.5: "An edge rule consists of a constant number of additions,
multiplications, and divisions with positive divisors, applied to numbers with `O(h)` bits." Algorithm 3
calls Lemma 5.6 "with `256 h` in place of `h`". So the first input is `256 h`, as `lemma_5_6` asks.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-- The data of an edge rule that are allowed: `h ≥ 128`, and the scaled reduced cost `s` in multiples of
`N^-22`, of magnitude at most `N^40`. -/
def EdgeRuleGood (h' h : ℕ) (s : ℤ) : Prop :=
  h' = 256 * h ∧ 128 ≤ h ∧ |s| ≤ 2 ^ (62 * h)

/-- **The edge rule** (Definition 5.9). One program computes `u(z)` for an edge up to an error of
`ε / (1024 √(2 κ))`, in `O(h)` word operations. -/
theorem edgeRule_program : ∃ approx : ℕ × ℕ × ℤ × ℤ → ℤ,
    (∀ h s, EdgeRuleGood (256 * h) h s → ∀ ζ : ℤ, |ζ| ≤ 2 ^ (1400 * (256 * h)) →
      |(approx (256 * h, h, s, ζ) : ℝ) / 2 ^ (8 * (256 * h)) -
        (edgeRule (bigQ h) (s / 2 ^ (22 * h)) (ζ / 2 ^ (1100 * (256 * h)))).u| ≤
        calcError h / (1024 * √(2 * kappa h : ℕ))) ∧
    Computes (Layout.nat.prod (Layout.nat.prod (Layout.int.prod .int))) .int approx
      (fun x => EdgeRuleGood x.1 x.2.1 x.2.2.1 ∧ |x.2.2.2| ≤ 2 ^ (1400 * x.1)) (fun x => x.1)
      (fun x => 256 * x.2.1) := by
  refine ⟨EdgeRuleProgram.approx, fun h s hg ζ _ => ?_, ?_⟩
  · exact (EdgeRuleProgram.abs_approx_sub_le _ h s ζ).trans
      (EdgeRuleProgram.grid_le (by have := hg.2.1; omega))
  · have hd : ∀ x : ℕ × ℕ × ℤ × ℤ,
        EdgeRuleGood x.1 x.2.1 x.2.2.1 ∧ |x.2.2.2| ≤ 2 ^ (1400 * x.1) → EdgeRuleProgram.Dom x :=
      fun x hx => ⟨hx.1.1, hx.1.2.2, hx.2⟩
    exact BoxProgram.mono EdgeRuleProgram.num_approx.1 hd 1 fun x hx => by
      have := hx.1.1
      omega

end MinCostFlowRandomizedNearLinear
