module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15
public import MinCostFlowRandomizedNearLinear.Program.Prop4_19.Rounding

/-!
# Proposition 4.19: the function

The test of `‖B f - b‖₁ < 1`, the input of Lemma 4.15, and the choice of the common shift.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace RoundProgram

open BoxProgram CheckProgram

/-- The amounts of Lemma 4.16, in multiples of `N^-3`. -/
def trials (A : StoredInstance) (p : List ℤ) : List ℤ := (List.range A.k).map (trial A p)

/-- The entry of `B f - b` at the vertex `v`, in multiples of `N^-3`. -/
def excess (A : StoredInstance) (N : List ℤ) (v : ℕ) : ℤ :=
  N.getD v 0 - inflowAt A v * 2 ^ (3 * A.h)

/-- Whether `‖B f - b‖₁ < 1`. If not, the program reports failure. -/
def near (A : StoredInstance) (p : List ℤ) : Bool :=
  decide (∑ v ∈ Finset.range (A.n + 1), |excess A (net A (trials A p)) v| < 2 ^ (3 * A.h))

/-- The graph of the augmented instance, with the numbers of its vertices and arcs. -/
def graphOf (A : StoredInstance) : NetGraph where
  n := A.n + 1
  edges := (List.range A.k).map fun i =>
    (Fin.ofNat (A.n + 1) (arcAt A i).1, Fin.ofNat (A.n + 1) (arcAt A i).2.1)

/-- The input of Lemma 4.15, with `2^-l = N^-3`. -/
def eulerIn (A : StoredInstance) (p : List ℤ) : EulerInput where
  G := graphOf A
  u := (List.range A.k).map fun i => (arcAt A i).2.2.1
  b := (List.range (A.n + 1)).map (inflowAt A)
  l := 3 * A.h
  f := (List.range A.k).map fun i => (trial A p i).natAbs

/-- For each interval the number of prices with their fractional part in it. The interval is marked if this
number is not zero. -/
def marks (A : StoredInstance) (p : List ℤ) : List ℤ :=
  scat (64 * A.h) (A.n + 2)
    ((List.range (A.n + 1)).map fun v => ((bucket A p v).natAbs, 0, false, 64 * A.h)) [1]

/-- The number `j` of an interval that is not marked. -/
def freeOf (A : StoredInstance) (M : List ℤ) : ℕ :=
  (List.range (A.n + 2)).foldl (fun s i => if decide (M.getD i 0 = 0) then i else s) 0

/-- The integral prices of Lemma 4.18. -/
def newPrices (A : StoredInstance) (p : List ℤ) : List ℤ :=
  (List.range (A.n + 1)).map (shifted A p (freeOf A (marks A p)))

/-- The algorithm of Proposition 4.19, with the algorithm `Φ` of Lemma 4.15. -/
def round (Φ : EulerInput → List ℕ) (x : StoredInstance × List ℤ) : Option (List ℕ × List ℤ) :=
  if near x.1 x.2 then some (Φ (eulerIn x.1 x.2), newPrices x.1 x.2) else none

end RoundProgram

end MinCostFlowRandomizedNearLinear
