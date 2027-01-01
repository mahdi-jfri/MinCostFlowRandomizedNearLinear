module

public import CslibFrontier.Computability.WordRAM.Time
public import MinCostFlowRandomizedNearLinear.Statement.Machine
public import MinCostFlowRandomizedNearLinear.Statement.Problem
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The main theorem: statement

This file states Theorem 1.1 of M. Hajiaghayi and M. JafariRaviz, *A Simpler Randomized Near-Linear
Time Algorithm for Minimum-Cost Flow* (Section 1.1).

> **Theorem 1.1** (Minimum-cost flow). Let `U₀, C₀, D₀ ≥ 0`. Given a directed multigraph with
> `n ≥ 1` vertices and `m` arcs, integral capacities `0 ≤ u_i ≤ U₀`, integral costs `|c_i| ≤ C₀`,
> and integral net inflows `|b_v| ≤ D₀`, there is a Las Vegas algorithm that finds an integral
> minimum-cost feasible flow and integral certifying prices, or an infeasibility certificate, in
> expected `O((n+m) log^10(n+U₀+C₀+D₀))` time. Let `B₁ = 2+n+m+U₀+C₀+D₀`. The algorithm runs on a
> word RAM with words of `Θ(log B₁)` bits, and it uses `O(log^4 B₁)` random bits in expectation.

How the statement reads the words of the paper:

* "There is a Las Vegas algorithm": there is one program `P` for all instances and all word sizes.
  The program, its number `r` of registers, and the constants `k` and `K` are fixed first.
* The machine is the randomized word RAM of cslib-frontier with the word operations of Section 3.3
  (`wordOps`): addition, subtraction and shifts, but no multiplication or division. Its random
  numbers are single uniform bits (`DrawsOnlyBits`).
* "Las Vegas": "every answer that it reports is correct and only its running time is random"
  (Section 1.1). So no run faults, and every run that halts, whatever its random bits, has written a
  correct answer (`IsSolvedBy.correct`). The expected time is finite, so a run halts with
  probability one.
* "Let `U₀, C₀, D₀ ≥ 0`": all natural numbers that bound the instance. They are not part of the
  input. Real bounds say nothing more, since the data are integers and all bounds of the theorem
  grow with `U₀`, `C₀` and `D₀`.
* "In running times `log x` means `log₂ max(2, x)`" (Section 1.1): this is `lg x`.
* "Words of `Θ(log B₁)` bits": there is a constant `k` such that the program works, with the same
  bounds, at every word size `w ≥ k * (⌊log₂ B₁⌋ + 1)` (`Cslib.WordRAM.logWidth k B₁`). The least of
  these word sizes is `Θ(log B₁)`. Nothing asks that the input fits in words, because we may take
  `k ≥ 3`: a larger `k` only asks for less, and then `2^w > B₁^3` is larger than every word and
  every address of the input.
* "Expected `O(…)` time" and "`O(…)` random bits in expectation": the expected number of steps
  (`Cslib.WordRAM.expectedTime`) is at most `K * ((n+m) * lg(n+U₀+C₀+D₀)^10)`, and the expected
  number of random bits (`expectedBits`) is at most `K * lg(B₁)^4`. Every instruction is one step,
  including `halt` and the drawing of a bit. Neither bound needs an additive constant, since
  `n ≥ 1` and `lg x ≥ 1`.
* The input is in memory when the run starts, and the output is read from memory when it halts.
  `FlowInstance.encode` and `Answer.encode` fix how they are written.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib.WordRAM

open scoped ENNReal

/-- The logarithm in running times (Section 1.1): "`log x` means `log₂ max(2, x)`". -/
noncomputable def lg (x : ℝ) : ℝ :=
  Real.logb 2 (max 2 x)

/-- What Theorem 1.1 says about the runs of the program `P` on the instance `I` at word size `w`,
for the bound `T` on the expected time and the bound `R` on the expected number of random bits. -/
structure IsSolvedBy {n m r : ℕ} (I : FlowInstance (Fin n) (Fin m)) (P : Program wordOps r)
    (w : ℕ) (T R : ℝ) : Prop where
  /-- No run faults. -/
  faultFree : RandFaultFree w P (.init I.encode)
  /-- Every random number that the program draws is a uniform bit. -/
  drawsOnlyBits : DrawsOnlyBits w P (.init I.encode)
  /-- Every run that has halted, at any time `t`, has written a correct answer. -/
  correct : ∀ t v d, .halted v d ∈ (evalRand w P t (.init I.encode)).support →
    ∃ a : Answer (Fin n) (Fin m), a.IsCorrect I ∧ HaltedWith w a.encode (.halted v d : RandCfg r)
  /-- The expected running time is at most `T`. -/
  time : expectedTime w P (.init I.encode) ≤ ENNReal.ofReal T
  /-- The expected number of random bits is at most `R`. -/
  randomBits : expectedBits w P (.init I.encode) ≤ ENNReal.ofReal R

/-- **Theorem 1.1** (Minimum-cost flow). There are a program `P` and constants `k` and `K` such that
for all `U₀`, `C₀`, `D₀` and every flow instance with `n ≥ 1` vertices, `m` arcs, capacities at most
`U₀`, and costs and net inflows of magnitude at most `C₀` and `D₀`, at every word size of at least
`k * (⌊log₂ B₁⌋ + 1)` bits, where `B₁ = 2+n+m+U₀+C₀+D₀`: every answer of `P` is correct, the
expected time is at most `K * ((n+m) * lg(n+U₀+C₀+D₀)^10)`, and the expected number of random bits
is at most `K * lg(B₁)^4`. -/
def MinCostFlowStatement : Prop :=
  ∃ (r : ℕ) (P : Program wordOps r) (k K : ℕ),
    ∀ (U₀ C₀ D₀ n m : ℕ) (I : FlowInstance (Fin n) (Fin m)), 1 ≤ n → I.IsBoundedBy U₀ C₀ D₀ →
      ∀ w, logWidth k (2 + n + m + U₀ + C₀ + D₀) ≤ w →
        IsSolvedBy I P w (K * ((n + m) * lg (n + U₀ + C₀ + D₀) ^ 10))
          (K * lg (2 + n + m + U₀ + C₀ + D₀) ^ 4)

end MinCostFlowRandomizedNearLinear
