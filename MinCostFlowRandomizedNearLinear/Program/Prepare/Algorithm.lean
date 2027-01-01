module

public import Mathlib.Data.List.GetD
public import MinCostFlowRandomizedNearLinear.Program.Prepare.Steps
public import MinCostFlowRandomizedNearLinear.Program.Section4Data

/-!
# The preparation of Algorithm 2: what the program computes

`prep` computes the prepared data from the number of vertices, the list of the arcs and the list of the net
inflows. It also does so if the net inflows do not sum to zero, because this does not cost more.

The paper gives no details for the sums `(B' u')_v`. We keep the numbers `δ_v` in a second search tree with the
vertices as keys, so each grouped arc costs `O(log n)` here instead of `O(1)`. The bound of `prepare_program`
allows this.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PrepareProgram

/-- An instance as it is read: the number of vertices, the arcs and the net inflows. -/
abbrev Raw : Type := ℕ × List Arc × List ℤ

/-- How an instance is stored after it is read. -/
abbrev rawL : Layout Raw := Layout.nat.prod (arcL.list.prod Layout.int.list)

/-- The tree of the groups. -/
def groupsOf (x : Raw) : List (ℕ × Arc) := groupTree (Nat.size x.1) x.2.1

/-- The numbers `δ_v` of Definition 4.4 with their vertices. -/
def excess (x : Raw) : List (ℕ × ℤ) := (groupsOf x).foldl excessStep (x.2.2.foldl startStep ([], 0)).1

/-- `‖c'‖_∞`. -/
def costMax (x : Raw) : ℕ := maxOf (fun e : ℕ × Arc => e.2.2.2.2.natAbs) (groupsOf x)

/-- The cost of the root arcs. -/
def rootPrice (x : Raw) : ℕ := 1 + costMax x * x.1

/-- The arcs of the augmented instance. -/
def allArcs (x : Raw) : List Arc :=
  (groupsOf x).map Prod.snd ++ (excess x).flatMap (rootArcs x.1 (rootPrice x))

/-- The number `2 + n + k + ‖u‖_∞ + ‖c‖_∞ + ‖b‖_∞` of Definition 4.6. The largest cost is the cost of the
root arcs. -/
def total (x : Raw) : ℕ :=
  2 + x.1 + (allArcs x).length + maxOf (fun a : Arc => a.2.2.1) (allArcs x) + rootPrice x +
    maxOf Int.natAbs x.2.2

/-- The numbers of the groups of the arcs. -/
def groupNumbers (x : Raw) : List ℕ := x.2.1.map (groupOf (Nat.size x.1) (indexTree (groupsOf x)))

/-- What the program computes. -/
def prep (x : Raw) : Prepared where
  balanced := decide (x.2.2.sum.natAbs = 0)
  A := ⟨x.1, 128 + Nat.size (total x - 1), allArcs x, x.2.2⟩
  arcs := x.2.1
  group := groupNumbers x

/-- What the program needs of its input. The number `b` bounds the number of bits, and `κ` bounds the
logarithm of the number of keys in the trees. -/
structure Good (x : Raw × ℕ × ℕ) : Prop where
  pos : 1 ≤ x.2.2
  logs : x.2.2 ≤ x.2.1
  shift : Nat.size x.1.1 ≤ x.2.2
  ends : ∀ a ∈ x.1.2.1, a.1 < x.1.1 ∧ a.2.1 < x.1.1
  cost : ∀ a ∈ x.1.2.1, 0 < a.2.2.1 → a.2.2.2.natAbs ≤ 2 ^ x.2.1
  caps : (x.1.2.1.map fun a => a.2.2.1).sum ≤ 2 ^ x.2.1
  groups : Nat.size (groupsOf x.1).length ≤ x.2.2
  inflow_length : x.1.2.2.length = x.1.1
  inflow : ∀ z ∈ x.1.2.2, z.natAbs ≤ 2 ^ x.2.1

namespace Good

variable {x : Raw × ℕ × ℕ}

theorem valid (hx : Good x) : Valid (Nat.size x.1.1) x.1.2.1 := fun a ha =>
  ⟨(hx.ends a ha).1.trans (Nat.lt_size_self _), (hx.ends a ha).2.trans (Nat.lt_size_self _)⟩

theorem n_le (hx : Good x) : x.1.1 ≤ 2 ^ x.2.1 :=
  (Nat.lt_size_self _).le.trans (two_pow_mono (hx.shift.trans hx.logs))

theorem keyed (hx : Good x) : IsKeyed (groupsOf x.1) := (groupTree_spec _ _ hx.valid).1

theorem groups_length_le (hx : Good x) : (groupsOf x.1).length ≤ x.1.2.1.length :=
  length_groupTree_le_length hx.valid

/-- The bounds for a grouped arc. -/
theorem group_bounds (hx : Good x) : ∀ e ∈ groupsOf x.1, (e.2.1 < x.1.1 ∧ e.2.2.1 < x.1.1) ∧
    e.2.2.2.1 ≤ 2 ^ x.2.1 ∧ e.2.2.2.2.natAbs ≤ 2 ^ x.2.1 := by
  rintro ⟨k, v⟩ he
  obtain ⟨a, ha, h1, -, rfl⟩ := ((groupTree_spec _ _ hx.valid).2 k v).1 he
  exact ⟨hx.ends a ha, (capSum_le _ _ _).trans hx.caps, hx.cost a ha h1⟩

/-- Twice the net inflow of a vertex. -/
theorem start_eq (hx : Good x) : (x.1.2.2.foldl startStep ([], 0)).1 =
    table x.1.1 fun v => 2 * x.1.2.2.getD v 0 := by
  rw [start_spec (fun v => 2 * x.1.2.2.getD v 0) x.1.2.2 fun i hi => by
    rw [List.getD_eq_getElem _ _ hi], hx.inflow_length]

theorem excess_eq (hx : Good x) : excess x.1 = table x.1.1 fun v =>
    2 * x.1.2.2.getD v 0 + ((groupsOf x.1).map (contrib v)).sum := by
  unfold excess
  rw [hx.start_eq, excess_spec _ fun e he => (hx.group_bounds e he).1]

theorem excess_length (hx : Good x) : (excess x.1).length = x.1.1 := by
  rw [hx.excess_eq, length_table]

theorem start_bound (hx : Good x) {v : ℕ} (hv : v < x.1.1) : (2 * x.1.2.2.getD v 0).natAbs +
    ((groupsOf x.1).map fun e => e.2.2.2.1).sum ≤ 2 ^ (3 * (x.2.1 + 1)) := by
  have h1 : (x.1.2.2.getD v 0).natAbs ≤ 2 ^ x.2.1 := by
    rw [← hx.inflow_length] at hv
    rw [List.getD_eq_getElem _ _ hv]
    exact hx.inflow _ (List.getElem_mem _)
  have h2 : ((groupsOf x.1).map fun e => e.2.2.2.1).sum ≤ 2 ^ x.2.1 * 2 ^ x.2.1 := by
    refine (List.sum_le_length_nsmul _ (2 ^ x.2.1) fun a ha => ?_).trans ?_
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact (hx.group_bounds e he).2.1
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _
        ((Nat.lt_size_self _).le.trans (two_pow_mono (hx.groups.trans hx.logs)))
  have h3 : 2 ^ (3 * (x.2.1 + 1)) = 8 * (2 ^ x.2.1 * 2 ^ x.2.1 * 2 ^ x.2.1) := by ring
  have h4 : 1 ≤ 2 ^ x.2.1 := Nat.one_le_two_pow
  have h5 := Nat.le_mul_of_pos_right (2 ^ x.2.1) h4
  have h6 := Nat.le_mul_of_pos_right (2 ^ x.2.1 * 2 ^ x.2.1) h4
  rw [h3]
  omega

theorem excess_bound (hx : Good x) : ∀ e ∈ excess x.1, e.2.natAbs ≤ 2 ^ (3 * (x.2.1 + 1)) := by
  rintro ⟨v, z⟩ he
  rw [hx.excess_eq, mem_table] at he
  obtain ⟨hv, rfl⟩ := he
  refine le_trans ?_ (hx.start_bound hv)
  dsimp only
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine (natAbs_sum_le _).trans ?_
  rw [List.map_map]
  exact List.sum_le_sum fun e _ => natAbs_contrib_le v e

theorem length_roots (n : ℕ) (L : ℤ) (l : List (ℕ × ℤ)) :
    (l.flatMap (rootArcs n L)).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    change 2 + _ = _
    omega

theorem length_allArcs (hx : Good x) : (allArcs x.1).length = (groupsOf x.1).length + 2 * x.1.1 := by
  rw [allArcs, List.length_append, List.length_map, length_roots, hx.excess_length]

theorem allArcs_cap (hx : Good x) : ∀ a ∈ allArcs x.1, a.2.2.1 ≤ 2 ^ (5 * (x.2.1 + 1)) := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    exact (hx.group_bounds e he).2.1.trans (two_pow_mono (by omega))
  · obtain ⟨e, he, ha⟩ := List.mem_flatMap.1 ha
    have h1 := hx.excess_bound e he
    have h2 : 2 ^ (3 * (x.2.1 + 1) + 1) ≤ 2 ^ (5 * (x.2.1 + 1)) := two_pow_mono (by omega)
    have h3 : 1 ≤ 2 ^ (3 * (x.2.1 + 1)) := Nat.one_le_two_pow
    rw [pow_succ] at h2
    unfold rootArcs at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · dsimp only
      omega
    · dsimp only
      omega

end Good

/-- The bound on the time: `κ` for each vertex and each arc, and `b` more. -/
def budget (x : Raw × ℕ × ℕ) : ℕ := (x.1.1 + x.1.2.1.length) * x.2.2 + x.2.1

theorem Good.costs {x : Raw × ℕ × ℕ} (hx : Good x) : x.2.1 ≤ budget x ∧ x.1.1 ≤ budget x ∧
    x.1.2.1.length ≤ budget x ∧ (groupsOf x.1).length ≤ budget x ∧ x.1.1 * (x.2.2 + 1) ≤ 2 * (budget x + 1) ∧
    x.1.2.1.length * (x.2.2 + 1) ≤ 2 * (budget x + 1) ∧
    (groupsOf x.1).length * (x.2.2 + 1) ≤ 2 * (budget x + 1) := by
  have e : budget x = x.1.1 * x.2.2 + x.1.2.1.length * x.2.2 + x.2.1 := by unfold budget; ring
  have h1 := Nat.le_mul_of_pos_right x.1.1 hx.pos
  have h2 := Nat.le_mul_of_pos_right x.1.2.1.length hx.pos
  have h3 := hx.groups_length_le
  have h4 := Nat.mul_le_mul_right x.2.2 h3
  simp only [Nat.mul_add, Nat.mul_one]
  omega

end PrepareProgram

end MinCostFlowRandomizedNearLinear
