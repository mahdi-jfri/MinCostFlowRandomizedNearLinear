module

public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1

/-!
# The solution of the comparator challenge

`MinCostFlowRandomizedNearLinear/Comparator/Challenge.lean` states Theorem 1.1 without proof, over copies
of the definitions that it uses. The library proves it over its own definitions, under the same name:
`MinCostFlowRandomizedNearLinear.theorem_1_1` in
`MinCostFlowRandomizedNearLinear/Program/Theorem1_1.lean`.

This file imports the proof, so its environment holds the theorem. Comparator checks that it has the type of
the challenge, that every definition it uses is the same as in the challenge, and that it uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`. No cited result is a hypothesis.
-/
