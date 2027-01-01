module

import Lean

/-!
# The challenge has the library's definitions

    lake env lean --run tools/check_challenge.lean <MODULE>

`MinCostFlowRandomizedNearLinear/Comparator/Challenge.lean` states Theorem 1.1 over its own copies of
the definitions of `MinCostFlowRandomizedNearLinear/Statement/` and of the packages. The proof is
over the original definitions. The comparator program matches the two by the constants that the
statement depends on, by name and content. This program checks the same thing.

It loads the environment of the challenge and, separately, that of MODULE, which is
`MinCostFlowRandomizedNearLinear.Comparator.Solution` by default. It collects the constants that the
type of the theorem uses, then the constants used by their types and values, and so on, together with
the constructors and recursors of each inductive type. For each collected constant that the challenge
makes, it checks that the other environment has a constant with the same name, kind, universe
parameters, type and value, compared as expressions, and with the same other fields. For the theorem
it checks only the kind, universe parameters and type, since the challenge has no proof. It prints the
number of constants compared, then `CHALLENGE MATCHES` or each mismatch, and in the second case it
exits with code 1.
-/

open Lean

/-- The kind of a constant. -/
def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- The theorems that the challenge states without proof. -/
def theorems : List Name := [`MinCostFlowRandomizedNearLinear.theorem_1_1]

/-- How the constant `c` of the challenge differs from the constant `s` of the solution, or
`none` if they agree. -/
def difference (c s : ConstantInfo) : Option String :=
  if kind c != kind s then some s!"kind ({kind c} in the challenge, {kind s} in the solution)"
  else if c.levelParams != s.levelParams then some "universe parameters"
  else if c.type != s.type then some "type"
  else if theorems.contains c.name then none
  else if c.value? (allowOpaque := true) != s.value? (allowOpaque := true) then some "value"
  else if c != s then some "other fields"
  else none

/-- The environment of the module `m` with everything it imports. -/
def load (m : Name) : IO Environment :=
  importModules #[{ module := m }] {} (loadExts := false)

/-- The constants that `c` refers to directly: those in its type and value, and the
constructors and recursors of an inductive type. -/
def uses (c : ConstantInfo) : Array Name := Id.run do
  let mut out := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then
    out := out ++ v.getUsedConstants
  if let .inductInfo i := c then
    out := out ++ i.ctors.toArray ++ #[mkRecName i.name]
  if let .ctorInfo i := c then
    out := out.push i.induct
  return out

public def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let other := (args.head?.map String.toName).getD `MinCostFlowRandomizedNearLinear.Comparator.Solution
  let challenge ← load `MinCostFlowRandomizedNearLinear.Comparator.Challenge
  let solution ← load other
  let some idx := challenge.getModuleIdx? `MinCostFlowRandomizedNearLinear.Comparator.Challenge
    | throw (IO.userError "MinCostFlowRandomizedNearLinear.Comparator.Challenge is not loaded")
  let mine := challenge.header.moduleData[idx.toNat]!.constNames
  let mut bad : Array String := #[]
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[]
  for t in theorems do
    match challenge.find? t with
    | none => bad := bad.push s!"{t}: not in the challenge"
    | some c =>
      seen := seen.insert t; todo := todo ++ c.type.getUsedConstants
      if other == `MinCostFlowRandomizedNearLinear.Comparator.Solution && (solution.find? t).isNone then
        bad := bad.push s!"{t}: not in {other}"
  let mut compared := 0
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := challenge.find? n | bad := bad.push s!"{n}: not found in the challenge"; continue
    if !mine.contains n then continue
    todo := todo ++ uses c
    compared := compared + 1
    match solution.find? n with
    | none =>
      unless theorems.contains n do bad := bad.push s!"{n}: not in {other}"
    | some s =>
      if let some why := difference c s then
        bad := bad.push s!"{n}: different {why}"
  for t in theorems do
    if let (some c, some s) := (challenge.find? t, solution.find? t) then
      compared := compared + 1
      if let some why := difference c s then
        bad := bad.push s!"{t}: different {why}"
  IO.println s!"compared {compared} constants of MinCostFlowRandomizedNearLinear.Comparator.Challenge"
  if bad.isEmpty then
    IO.println "CHALLENGE MATCHES"
    return 0
  for b in bad do
    IO.println b
  IO.println s!"{bad.size} mismatches"
  return 1
