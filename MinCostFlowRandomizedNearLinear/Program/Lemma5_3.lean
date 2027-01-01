module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Program
public import MinCostFlowRandomizedNearLinear.Program.Section5Data
public import MinCostFlowRandomizedNearLinear.Program.Section8

/-!
# Lemma 5.3: tests for one price vector
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

/-- **Lemma 5.3** (Tests for one price vector). One program gets a graph of size `σ ≤ N` with a power of two
`N^-20 ≤ a_e ≤ N^20` for every edge, and `O(κ³)` random bits. It returns a list of tests, and for every
edge the list of the tests that it crosses. There are fewer tests than twice the number of vertices, and
every vertex lies in at most `κ` tests.

For every outcome there is a linear map that sends every price vector `χ` to a vector `π` on the tests with
`M π = a Bᵀ χ`. For every fixed `χ`, with probability at least `1 - 1/(1024 κ)` over the random bits,
`‖π‖₁ ≤ (Q/2) ‖a Bᵀ χ‖₁`. The program takes `O(σ κ^9)` word operations on words of `Ω(h)` bits. -/
theorem lemma_5_3 : ∃ F : TestInput × List Bool → TestOutput,
    (∀ X, X.IsValid → ∀ β, β.length = testBits X.h → (F (X, β)).IsTestList X) ∧
    (∀ X, X.IsValid →
      ∃ Φ : ∀ β, (Fin X.G.n → ℝ) →ₗ[ℝ] (Fin (F (X, β)).tests.length → ℝ),
        (∀ β, β.length = testBits X.h → ∀ χ,
          testMatrix X.G.graph X.scale ((F (X, β)).test X.G.n) *ᵥ Φ β χ =
            fun e => X.scale e * ((incidence X.G.graph)ᵀ *ᵥ χ) e) ∧
        ∀ χ, 1 - 1 / (1024 * kappa X.h) ≤ bitProb (testBits X.h) fun β =>
          ∑ j, |Φ β χ j| ≤
            bigQ X.h / 2 * ∑ e, |X.scale e * ((incidence X.G.graph)ᵀ *ᵥ χ) e|) ∧
    Computes (TestInput.layout.prod .bits) TestOutput.layout F
      (fun x => x.1.IsValid ∧ x.2.length = testBits x.1.h) (fun x => x.1.h)
      (fun x => (x.1.G.n + x.1.G.m) * kappa x.1.h ^ 9) := by
  obtain ⟨tree, htree, hprog⟩ := lemma_8_29
  exact ⟨fun x => TestProgram.testOutput tree x.1 x.2, fun X hX => (TestProgram.output_spec htree hX).1,
    fun X hX => (TestProgram.output_spec htree hX).2, TestProgram.computes_testOutput htree hprog⟩

end MinCostFlowRandomizedNearLinear
