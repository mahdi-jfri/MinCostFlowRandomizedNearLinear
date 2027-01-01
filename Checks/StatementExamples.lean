module

public import MinCostFlowRandomizedNearLinear.Statement.Main

/-!
# Examples for the definitions of the statement

Small instances on which the definitions of `MinCostFlowRandomizedNearLinear/Statement/` say what they
should. The graph has two vertices and two parallel arcs from vertex `0` to vertex `1`. Both arcs have
capacity `1`, and their costs are `2` and `-3`.
-/

namespace MinCostFlowRandomizedNearLinear.Checks

open Cslib.WordRAM

/-- The instance in which one unit leaves vertex `0` and enters vertex `1`. -/
def oneUnit : FlowInstance (Fin 2) (Fin 2) where
  graph := ⟨fun _ => 0, fun _ => 1⟩
  capacity _ := 1
  cost := ![2, -3]
  inflow := ![-1, 1]

/-- The same graph, but three units have to go from `0` to `1`, which is more than the capacities
allow. -/
def threeUnits : FlowInstance (Fin 2) (Fin 2) := { oneUnit with inflow := ![-3, 3] }

/-- The input: two vertices, two arcs, then tail, head, capacity and cost of each arc, then the net
inflows. An integer is twice its absolute value, plus one if it is negative. -/
example : oneUnit.encode = [2, 2, 0, 1, 1, 4, 0, 1, 1, 7, 3, 2] := by decide

/-- The bounds of the theorem. -/
example : oneUnit.IsBoundedBy 1 3 1 :=
  ⟨by decide, by decide, by decide⟩

/-- One unit on the cheaper arc is a minimum-cost flow, and the prices `0` and `-3` certify it. -/
example : (Answer.flow ![0, 1] ![0, -3]).IsCorrect oneUnit := by
  have net (f : Fin 2 → ℝ) : Matrix.mulVec (incidence oneUnit.graph) f =
      ![-(f 0 + f 1), f 0 + f 1] := by
    funext v
    fin_cases v <;> simp [incidence, oneUnit, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun g hg => ?_⟩, ?_⟩
  · rw [net]; funext v; fin_cases v <;> simp [oneUnit]
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp [oneUnit]
  · have h := congrFun hg.netInflow 1
    rw [net] at h
    have h0 := hg.nonneg 0
    simp only [oneUnit, FlowInstance.flowCost, dotProduct, Fin.sum_univ_two] at h ⊢
    norm_num at h ⊢
    linarith
  · rintro _ _ _ (⟨i, h⟩ | ⟨i, h⟩) <;> fin_cases i <;> simp_all [oneUnit]
    norm_num

/-- The output for this flow: `1`, the flow, and the prices. -/
example : (Answer.flow ![0, 1] ![0, -3] : Answer (Fin 2) (Fin 2)).encode = [1, 0, 1, 0, 7] := by
  decide

/-- In the second instance the set `{0}` loses three units, and its leaving arcs can carry only two. -/
example : (Answer.blocked {0}).IsCorrect threeUnits := by
  show threeUnits.IsBlockingSet {0}
  unfold FlowInstance.IsBlockingSet
  decide

/-- The output for this certificate. -/
example : (Answer.blocked {0} : Answer (Fin 2) (Fin 2)).encode = [2, 1, 0] := by decide

end MinCostFlowRandomizedNearLinear.Checks
