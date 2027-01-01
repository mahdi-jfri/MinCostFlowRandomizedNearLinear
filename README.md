# Minimum-cost flow in randomized near-linear time, in Lean

This repository contains a Lean 4 proof of the main theorem of M. Hajiaghayi and M. JafariRaviz,
*A Simpler Randomized Near-Linear Time Algorithm for Minimum-Cost Flow*
([PDF](paper/simpler-randomized-min-cost-flow.pdf), [source](paper)).

> **Theorem 1.1 (Minimum-cost flow).** Let `U₀, C₀, D₀ ≥ 0`. Given a directed multigraph with `n ≥ 1`
> vertices and `m` arcs, integral capacities `0 ≤ u_i ≤ U₀`, integral costs `|c_i| ≤ C₀`, and integral
> net inflows `|b_v| ≤ D₀`, there is a Las Vegas algorithm that finds an integral minimum-cost feasible
> flow and integral certifying prices, or an infeasibility certificate, in expected
> `O((n+m) log^10(n+U₀+C₀+D₀))` time. Let `B₁ = 2+n+m+U₀+C₀+D₀`. The algorithm runs on a word RAM with
> words of `Θ(log B₁)` bits, and it uses `O(log^4 B₁)` random bits in expectation.

```lean
theorem MinCostFlowRandomizedNearLinear.theorem_1_1 : MinCostFlowStatement
```

- [`Challenge.lean`](MinCostFlowRandomizedNearLinear/Comparator/Challenge.lean) states the theorem. It
  imports only Mathlib and holds every other definition that the statement uses.
- [`Solution.lean`](MinCostFlowRandomizedNearLinear/Comparator/Solution.lean) proves it, with no
  hypotheses and only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- [`FORMALIZATION.md`](FORMALIZATION.md) explains how the statement reads the paper, the machine
  model, the cited results and the layout, and lists the Lean version of every numbered result.

## Build

The build uses Lean `v4.36.0` and Mathlib `v4.36.0`. From the repository root, run:

```sh
ulimit -s 1048576
lake exe cache get
lake build
```

The build prints one expected `sorry` warning, from `Challenge.lean`. It also prints linter warnings for
seven lemmas that keep a hypothesis of the paper that their proofs do not need. `tools/check` runs the
same build and also checks that `Challenge.lean` has the definitions of the library.

## Comparator

[`comparator.json`](comparator.json) sets up comparator, which is part of Lean `v4.36.0` and needs
[bubblewrap](https://github.com/containers/bubblewrap). After the build, run:

```sh
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator
```

Comparator checks that the statement and its definitions are the same in the challenge and in the library, that
the proof uses only the three axioms, and that Lean's kernel and the kernel `nanoda` accept it. The run takes
about five minutes and 600 MB in the temporary directory.

## License

The Lean code is licensed under [Apache-2.0](LICENSE). The authors of the paper hold its copyright. The
files in [`vendor/PaperLib`](vendor/README.md) are copied from
[formal-papers](https://github.com/google-deepmind/formal-papers) and keep
[their license](vendor/PaperLib/LICENSE), which is also Apache-2.0.
