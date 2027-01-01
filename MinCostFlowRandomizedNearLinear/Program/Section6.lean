module

public import MinCostFlowRandomizedNearLinear.Program.Section6Data
public import MinCostFlowRandomizedNearLinear.Program.Section6.Main

/-!
# The program of Section 6

Algorithm 4 on the word RAM. This gives Lemma 5.6 with both of its parts.

The row rules are given by a program. It gets the parameter `h`, an object `par` that is common to all
rows, the data of a row, and the argument `z`, and it returns `u_e(z)` up to an error of
`ε / (1024 √L)`. The arguments that Algorithm 4 uses are multiples of `2^(-1100 h)` and less than
`2^(300 h)` in magnitude. The program returns a multiple of `2^(-8 h)`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

/-- **Lemma 5.6** (Deterministic price calculation). Let one program compute the row rules in `O(τ)` word
operations. Then one program returns a vector `v̄` on the columns or reports failure, and it has the
following properties.

(a) If a witness exists, then it returns a vector, and there is a row average that satisfies the three
bounds, for every witness.

(b) It uses only the approximations of the row rules and of `r`, and it stops within `O(D L² h τ / ε)` word
operations on words of `Ω(h)` bits, whether or not a witness exists. The entries of `v̄` have `O(h)` bits
and are multiples of `ε / (256 up(√L)²)`. -/
theorem lemma_5_6 {S ρ : Type*} {A : Layout S} {B : Layout ρ} {good : ℕ → S → ρ → Prop} {τ : S → ℕ}
    {approx : ℕ × S × ρ × ℤ → ℤ}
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
        (fun X => X.h) (fun X => X.D * X.L ^ 2 * X.h * τ X.par * 2 ^ X.q) :=
  CalcProgram.lemma_program hrule

end MinCostFlowRandomizedNearLinear
