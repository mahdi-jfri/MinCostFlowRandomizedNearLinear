# About the formalization

This file describes the Lean proof of Theorem 1.1 of M. Hajiaghayi and M. JafariRaviz, *A Simpler
Randomized Near-Linear Time Algorithm for Minimum-Cost Flow*. The library has 319 files under
`MinCostFlowRandomizedNearLinear/` and about 80,000 lines of Lean, without its dependencies. The proof
follows Sections 3 to 8 of the paper. The two appendices and the remarks on other flow problems
(Section 4.10) are not part of Theorem 1.1, and they are not formalized.

## The statement

| File | Contents |
| --- | --- |
| [`Statement/Problem.lean`](MinCostFlowRandomizedNearLinear/Statement/Problem.lean) | flow instances, feasible flows, certifying prices, infeasibility certificates, the input and the output |
| [`Statement/Machine.lean`](MinCostFlowRandomizedNearLinear/Statement/Machine.lean) | the word operations, and the expected number of random bits |
| [`Statement/Main.lean`](MinCostFlowRandomizedNearLinear/Statement/Main.lean) | `MinCostFlowStatement` (Theorem 1.1) |

The docstrings of these files quote the paper and explain how they read its words. The main readings:

- **The algorithm.** There are one program `P` and constants `k` and `K` that work for all bounds `U₀`,
  `C₀`, `D₀` and every instance within them. The bounds are not part of the input.
- **The input** is `n`, then `m`, then the tail, the head, the capacity and the cost of each arc, and then
  the `n` net inflows. Parallel arcs and loops are allowed. An integer is written as twice its absolute
  value, plus one if it is negative.
- **The output** is `1`, a flow and prices, or `0` if the net inflows do not sum to zero, or `2` and a
  vertex set that loses more flow than its leaving arcs can carry.
- **Correctness.** No run faults, and every run that halts, whatever its random bits, has written a correct
  answer. The flow is integral, and its cost is at most that of every feasible real flow.
- **Word size.** The bounds hold at every word size `w ≥ k(⌊log₂ B₁⌋ + 1)`.
- **Time and random bits.** The expected number of steps is at most `K(n+m) lg(n+U₀+C₀+D₀)^10`, and the
  expected number of random bits is at most `K lg(B₁)^4`. Here `lg x = log₂ max(2, x)`, as in the paper.

[`Checks/StatementExamples.lean`](Checks/StatementExamples.lean) tries these definitions on a small graph.

## The machine model

The machine is the randomized word RAM `Cslib.WordRAM` of cslib-frontier, with the word operations of Section
3.3 of the paper (`wordOps`): addition, the two shifts, and subtraction, which the paper uses as the addition of
signed numbers. A program is a list of
instructions over a fixed number of registers. An instruction sets a register to a constant, copies a
register, applies an operation, loads or stores a memory cell, jumps, branches on `=` or `<`, halts, or draws a
random number. Every instruction costs one step. A result that does not fit in a word stops the run with a
fault, and the theorem says that no run faults. It also says that the program draws only single uniform bits.
Multiplication and division are not instructions. They are programs of `O(h)` shifts and additions, as in the
paper.

## Programs

[`Program/Basic.lean`](MinCostFlowRandomizedNearLinear/Program/Basic.lean) says what "computable in `O(T)` word
operations on words of `Ω(h)` bits" means: `Computes A B F dom size time` says that one program computes the
function `F`. Every result about a program of the paper has this form. Random bits are a part of the input of
such a program, and a probability is over uniform bits.

## Cited results

The proof assumes no result from other work. Section 3.3 of the paper uses the standard bounds for balanced
search trees and heaps, and for multiplication and long division. The library proves them in
[`Program/SearchTree.lean`](MinCostFlowRandomizedNearLinear/Program/SearchTree.lean) and
[`Program/Arithmetic.lean`](MinCostFlowRandomizedNearLinear/Program/Arithmetic.lean).

## The paper's results

Names are inside the namespace `MinCostFlowRandomizedNearLinear`, and files are inside
`MinCostFlowRandomizedNearLinear/`.

| Paper | Lean |
| --- | --- |
| Theorem 1.1 | `theorem_1_1` (`Program/Theorem1_1.lean`); `MinCostFlowStatement` (`Statement/Main.lean`) |
| Definition 4.1 | `FlowInstance`, `FlowInstance.IsFeasible`, `FlowInstance.flowCost` (`Statement/Problem.lean`) |
| Definition 4.2 | `FlowInstance.ResidualStep`, `FlowInstance.IsCertifying`, `FlowInstance.IsUnbalanced`, `FlowInstance.IsBlockingSet` (`Statement/Problem.lean`) |
| Lemma 4.3 | `lemma_4_3` (`Paper/Section4/Lemma4_3.lean`) |
| Definition 4.4 | `FlowInstance.grouped`, `FlowInstance.rootExcess`, `FlowInstance.rootCost`, `FlowInstance.augmented` (`Paper/Instances.lean`); `prepare_program` (`Program/Prepare.lean`) |
| Lemma 4.5 | `lemma_4_5` (`Paper/Section4/Lemma4_5.lean`) |
| Definition 4.6 | `FlowInstance.logN`, `FlowInstance.bigN`, `FlowInstance.bigD` (`Paper/Instances.lean`) |
| Definition 4.7 | `FlowInstance.splitGraph`, `FlowInstance.offset`, `FlowInstance.midpoint`, `FlowInstance.splitInflow` (`Paper/Instances.lean`) |
| Lemma 4.8 | `lemma_4_8` (`Paper/Section4/Lemma4_8.lean`) |
| Lemma 4.9 | `lemma_4_9` (`Paper/Section4/Lemma4_9.lean`) |
| Definition 4.10 | `FlowInstance.scaledCost`, `FlowInstance.IsGrounded`, `errorF`, `edgeError`, `FlowInstance.error` (`Paper/Instances.lean`) |
| Lemma 4.11 | `lemma_4_11` (`Paper/Section4/Lemma4_11.lean`) |
| Lemma 4.12 | `lemma_4_12` (`Paper/Section4/Lemma4_12.lean`) |
| Lemma 4.13 | `lemma_4_13` (`Program/Lemma4_13.lean`) |
| Lemma 4.14 | `lemma_4_14` (`Program/Lemma4_14.lean`) |
| Lemma 4.15 | `lemma_4_15` (`Paper/Section4/Lemma4_15.lean`); `lemma_4_15_program` (`Program/Lemma4_15.lean`) |
| Lemma 4.16 | `lemma_4_16` (`Paper/Section4/Lemma4_16.lean`) |
| Lemma 4.17 | `lemma_4_17` (`Paper/Section4/Lemma4_17.lean`) |
| Lemma 4.18 | `lemma_4_18` (`Paper/Section4/Lemma4_18.lean`) |
| Proposition 4.19 | `prop_4_19` (`Program/Prop4_19.lean`) |
| Lemma 4.20 | `lemma_4_20` (`Paper/Section4/Lemma4_20.lean`) |
| Lemma 4.21 | `lemma_4_21` (`Paper/Section4/Lemma4_21.lean`); `lemma_4_21_program` (`Program/Finish.lean`) |
| Definition 5.1 | `IsTest`, `testScale`, `testMatrix` (`Paper/Section5Defs.lean`) |
| Definition 5.2 | `kappa`, `bigQ0`, `bigQ` (`Paper/Section5Defs.lean`) |
| Lemma 5.3 | `lemma_5_3` (`Program/Lemma5_3.lean`) |
| Definition 5.4 | `IsRowRule`, `RowAverage`, `RowAverage.avg` (`Paper/Section5Defs.lean`) |
| Definition 5.5 | `rowProduct`, `IsWitness` (`Paper/Section5Defs.lean`) |
| Lemma 5.6 | `CalcData.lemma_5_6_a` (`Paper/Section6/Lemma5_6_a.lean`); `lemma_5_6` (`Program/Section6.lean`) |
| Definition 5.7 | `moveRest`, `calcError`, `edgeScale`, `FlowInstance.edgeScales`, `FlowInstance.trialFlow`, `FlowInstance.missingInflow` (`Paper/Section5Defs.lean`) |
| Lemma 5.8 | `lemma_5_8` (`Paper/Section5/Lemma5_8.lean`) |
| Definition 5.9 | `EdgeRuleValues`, `edgeRule` (`Paper/Section5Defs.lean`); `edgeRule_program` (`Program/EdgeRule.lean`) |
| Lemma 5.10 | `lemma_5_10` (`Paper/Section5/Lemma5_10.lean`) |
| Lemma 5.11 | `lemma_5_11` (`Paper/Section5/Lemma5_11.lean`) |
| Lemma 5.12 | `lemma_5_12` (`Paper/Section5/Lemma5_12.lean`) |
| Definition 6.1 | `CalcData`, `CalcData.IsValid`, `CalcData.H` (`Paper/Section6Defs.lean`) |
| Definition 6.2 | `IsColumnTree`, `CalcData.p` (`Paper/Section6Defs.lean`); `columnTrees_program` (`Program/Section6Parts.lean`) |
| Lemma 6.3 | `CalcData.lemma_6_3` (`Paper/Section6/Lemma6_3.lean`) |
| Definition 6.4 | `CalcData.Pos`, `CalcData.A` (`Paper/Section6Defs.lean`) |
| Definition 6.5 | `CalcData.extRow`, `CalcData.extCol` (`Paper/Section6Defs.lean`) |
| Lemma 6.6 | `CalcData.lemma_6_6` (`Paper/Section6/Lemma6_6.lean`) |
| Definition 6.7 | `CalcData.skew`, `CalcData.rhat`, `CalcData.firstSum`, `CalcData.arg`, `CalcData.U`, `CalcData.W`, `CalcData.F` (`Paper/Section6Defs.lean`) |
| Lemma 6.8 | `CalcData.lemma_6_8` (`Paper/Section6/Lemma6_8.lean`) |
| Lemma 6.9 | `CalcData.lemma_6_9` (`Paper/Section6/Lemma6_9.lean`) |
| Definition 6.10 | `CalcData.ell`, `CalcData.bigR`, `CalcData.ρ`, `CalcData.T`, `CalcData.β`, `CalcData.Φ` (`Paper/Section6Defs.lean`) |
| Lemma 6.11 | `CalcData.lemma_6_11` (`Paper/Section6/Lemma6_11.lean`) |
| Definition 6.12 | `CalcData.rtilde`, `CalcData.Utilde`, `CalcData.Wtilde`, `CalcData.rate` (`Paper/Section6Defs.lean`) |
| Lemma 6.13 | `CalcData.lemma_6_13` (`Paper/Section6/Lemma6_13.lean`) |
| Definition 6.14 | `TrajState`, `CalcData.tick`, `CalcData.display`, `CalcData.MustSave`, `CalcData.traj` (`Paper/Section6Defs.lean`) |
| Lemma 6.15 | `CalcData.lemma_6_15` (`Paper/Section6/Lemma6_15.lean`) |
| Proposition 6.16 | `CalcData.prop_6_16` (`Paper/Section6/Prop6_16.lean`) |
| Corollary 6.17 | `CalcData.cor_6_17` (`Paper/Section6/Cor6_17.lean`) |
| Definition 6.18 | `CalcData.avgDisplay`, `CalcData.output` (`Paper/Section6Defs.lean`) |
| Lemma 7.1 | `BoxData.lemma_7_1` (`Paper/Section7/Lemma7_1.lean`); `lemma_7_1_program` (`Program/Section7.lean`) |
| Definition 7.2 | `BoxData.A`, `BoxData.B`, `BoxData.φ`, `BoxData.toZero`, `BoxData.roundUp`, `BoxData.clip` (`Paper/Section7Defs.lean`) |
| Lemma 7.3 | `BoxData.lemma_7_3` (`Paper/Section7/Lemma7_3.lean`) |
| Definition 7.4 | `BoxData.Γ`, `BoxData.Ψ` (`Paper/Section7Defs.lean`) |
| Lemma 7.5 | `BoxData.lemma_7_5` (`Paper/Section7/Lemma7_5.lean`) |
| Definition 8.1 | `CutGraph`, `CutGraph.variation` (`Paper/Section8Defs.lean`); `CutInput` (`Program/Section8.lean`) |
| Definition 8.2 | `CutTree`, `CutTree.leaves`, `CutTree.variation`, `CutTree.IsExtensionRule` (`Paper/Section8Defs.lean`) |
| Lemma 8.3 | `lemma_8_3` (`Paper/Section8/Lemma8_3.lean`) |
| Definition 8.4 | `CutGraph.crossing`, `group`, `forestVariation`, `SplitData.IsValid` (`Paper/Section8Defs.lean`) |
| Definition 8.5 | `SplitData.nodes` (`Paper/Section8Defs.lean`) |
| Definition 8.6 | `SplitData`, `SplitData.ν`, `SplitData.nodes`, `SplitData.L` (`Paper/Section8Defs.lean`); `SplitInput` (`Program/Section8.lean`) |
| Lemma 8.7 | `lemma_8_7` (`Paper/Section8/Lemma8_7.lean`); `lemma_8_7_program` (`Program/Section8.lean`) |
| Definition 8.8 | `SplitData.networkVariation` (`Paper/Section8Defs.lean`) |
| Lemma 8.9 | `lemma_8_9` (`Paper/Section8/Lemma8_9.lean`) |
| Definition 8.10 | `IsRound` (`Paper/Section8Algorithms.lean`); `SplitData.children`, `roundData` (`Paper/Section8Defs.lean`); `PairInput` (`Program/Section8.lean`) |
| Definition 8.11 | `priceSize`, `priceSizeΛ`, `SplitData.copyPrice` (`Paper/Section8Defs.lean`) |
| Lemma 8.12 | `lemma_8_12` (`Paper/Section8/Lemma8_12.lean`) |
| Lemma 8.13 | `lemma_8_13` (`Paper/Section8/Lemma8_13.lean`) |
| Definition 8.14 | `roundedDegree` (`Paper/Section8Algorithms.lean`); `IsMarked` (`Paper/Section8Defs.lean`) |
| Lemma 8.15 | `lemma_8_15` (`Paper/Section8/Lemma8_15.lean`); `lemma_8_15_program` (`Program/Section8.lean`) |
| Definition 8.16 | `distToConst` (`Paper/Section8Algorithms.lean`) |
| Lemma 8.17 | `lemma_8_17` (`Paper/Section8/Lemma8_17.lean`) |
| Lemma 8.18 | `lemma_8_18` (`Paper/Section8/Lemma8_18.lean`) |
| Lemma 8.19 | `lemma_8_19` (`Paper/Section8/Lemma8_19.lean`); `lemma_8_19_transitions` (`Paper/Section8/Lemma8_19_transitions.lean`) |
| Definition 8.20 | `newDegree` (`Paper/Section8Algorithms.lean`) |
| Lemma 8.21 | `lemma_8_21` (`Paper/Section8/Lemma8_21.lean`) |
| Definition 8.22 | `TreeRules.IsHigh`, `TreeRules.f`, `TreeRules.zhat`, `TreeRules.variationAt` (`Paper/Section8Algorithms.lean`) |
| Lemma 8.23 | `lemma_8_23` (`Paper/Section8/Lemma8_23.lean`) |
| Definition 8.24 | `TreeRules.y`, `TreeRules.ρ`, `TreeRules.Y`, `TreeRules.pathLength`, `TreeRules.Φ` (`Paper/Section8Algorithms.lean`) |
| Lemma 8.25 | `lemma_8_25` (`Paper/Section8/Lemma8_25.lean`) |
| Lemma 8.26 | `lemma_8_26` (`Paper/Section8/Lemma8_26.lean`) |
| Lemma 8.27 | `lemma_8_27` (`Paper/Section8/Lemma8_27.lean`) |
| Lemma 8.28 | `lemma_8_28` (`Paper/Section8/Lemma8_28.lean`) |
| Lemma 8.29 | `lemma_8_29_tree` (`Paper/Section8/Lemma8_29.lean`); `lemma_8_29` (`Program/Section8.lean`) |
| Algorithm 1 | `Lemma4_14.loop` (`Program/Lemma4_14/Code.lean`) |
| Algorithm 2 | `Theorem1_1.attempt` (`Program/Theorem1_1/Attempt.lean`); `Theorem1_1.attempt_program` (`Program/Theorem1_1/AttemptProgram.lean`); `prepare_program` (`Program/Prepare.lean`); `check_program` (`Program/Check.lean`); `reachedSet_program` (`Program/Finish.lean`); `exists_lasVegas_program` (`Program/Attempts.lean`) |
| Algorithm 3 | `Lemma4_13.priceChange` (`Program/Lemma4_13/Steps.lean`); `Lemma4_13.priceChange_program` (`Program/Lemma4_13/Assemble.lean`) |
| Algorithm 4 | `CalcProgram.algorithm`, `CalcProgram.algorithm_spec` (`Program/Section6/Correct.lean`) |
| Algorithm 5 | `BoxData.start`, `BoxData.pass`, `BoxData.output` (`Paper/Section7Defs.lean`) |
| Algorithm 6 | `TreeRules.next` (`Paper/Section8Algorithms.lean`); `CutGraph.crossing`, `lastData` (`Paper/Section8Defs.lean`) |
| Algorithm 7 | `StageState`, `TreeRules.partner`, `TreeRules.stageState` (`Paper/Section8Algorithms.lean`) |

A few statements are written differently from the paper:

- **Algorithm 2.** An attempt draws all its random bits at its start, and not when they are needed. For the same
  bits the result is the same.
- **The preparation in Algorithm 2.** It may take `O(log k)` word operations for each vertex and arc. The paper has
  `O(log B₀)` for each arc in the search tree, and `O(m₀ + h)` for the rest. Both are within the bound of Theorem 1.1.
- **Lemma 4.9.** The prices `P_*` of the fixed optimal pair are not unique. The results hold for every such pair.
- **Lemma 5.6.** The numbers `D` and `L` are integers. The paper uses the lemma with `D = 2^18 k` and `L = 2κ`.
- **Definition 6.2.** The paper does not say how ties between equal masses are broken. The results hold for every
  tree that the process can build.
- **Definition 6.14.** Saves happen at multiples of `R^-4`, so the trajectory is a recursion over steps of this
  length, and an integral over time is a finite sum.
- **Definitions 8.5 and 8.6.** After suppression, different nodes have different leaf sets. So a node of a split
  network is given by its leaf set.
- **Algorithms 6 and 7.** `TreeRules` holds the choices that the paper leaves open: the flow of a split, the
  matrix `J`, the order of the entries of a row, the names, and the first vertex of a set. The results hold for
  all of them.
- **Lemma 8.15.** The paper counts steps that change a constant number of list entries. Here such a step may
  take `O(κ)` word operations, since the lists are kept in search trees. The bound of Lemma 8.29 is the paper's.

## Layout

| Path | Contents |
| --- | --- |
| `MinCostFlowRandomizedNearLinear/Statement` | the statement of Theorem 1.1 and its definitions |
| `MinCostFlowRandomizedNearLinear/Paper` | the definitions of the paper, and its results that do not speak about running time, by section |
| `MinCostFlowRandomizedNearLinear/Program/Basic.lean`, `Rules`, `Arrays`, `Arithmetic`, `SearchTree`, `Compose.lean` | what it means that a program computes a function, and the rules to build programs |
| `MinCostFlowRandomizedNearLinear/Program/Attempts` | the outermost loop, which draws the random bits |
| `MinCostFlowRandomizedNearLinear/Program/Section7`, `Section8` | Algorithms 5, 6 and 7: signed intervals, one split, the pairing, and the cut trees |
| `MinCostFlowRandomizedNearLinear/Program/Section6`, `Section6Parts` | Algorithm 4: the deterministic price calculation |
| `MinCostFlowRandomizedNearLinear/Program/Lemma5_3`, `EdgeRule`, `Lemma4_13` | the tests, the edge rule, and Algorithm 3: one price change |
| `MinCostFlowRandomizedNearLinear/Program/Prepare`, `Lemma4_14`, `Lemma4_15`, `Prop4_19`, `Check`, `Finish`, `Theorem1_1` | Algorithms 1 and 2: the preparation, the doubling loop, the rounding, the check, the answer, and Theorem 1.1 |
| `MinCostFlowRandomizedNearLinear/Comparator` | the challenge and the solution |
| `Checks` | examples for the statement, and the check of the axioms |
| `tools` | the check of the repository, and the program that writes the challenge |
| `vendor/PaperLib` | four modules of PaperLib with its directed multigraphs, copied unchanged |
| `paper` | the LaTeX source of the paper and its PDF |
