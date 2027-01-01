module

public import MinCostFlowRandomizedNearLinear.Program.Prepare.Algorithm

/-!
# The preparation of Algorithm 2: the whole program

One lemma for each part of `prep`, and then the program for `prep`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PrepareProgram

/-- One program computes `F` within the bounds of the preparation. -/
abbrev Part {Y : Type*} (B : Layout Y) (F : Raw × ℕ × ℕ → Y) : Prop :=
  Computes (rawL.prod ghostL) B F Good (fun x => x.2.1) budget

/-- The same for a number with `O(b)` bits. -/
abbrev NumPart (F : Raw × ℕ × ℕ → ℕ) (K : ℕ) : Prop :=
  Num (rawL.prod ghostL) F Good (fun x => x.2.1) budget K

variable {D₁ : Layout (List (ℕ × Arc))} {D₂ : Layout (List (ℕ × ℕ))} {D₃ : Layout (List (ℕ × ℤ))}

/-! ## The input -/

theorem input_fast : TreeFast (rawL.prod ghostL) (rawL.prod ghostL) (fun x => x) Good fun x => x.2.1 :=
  TreeFast.id _ _ _

theorem ghost_part : Part ghostL fun x => x.2 := slow input_fast.snd

theorem n_part : NumPart (fun x => x.1.1) 1 :=
  ⟨slow input_fast.fst.fst, fun _ hx => hx.n_le.trans (pow_le_bits le_rfl)⟩

theorem arcs_part : Part arcL.list fun x => x.1.2.1 := slow input_fast.fst.snd.fst

theorem inflow_part : Part Layout.int.list fun x => x.1.2.2 := slow input_fast.fst.snd.snd

theorem bits_enough : ∀ x, Good x → x.2.1 ≤ budget x := fun _ hx => hx.costs.1

theorem shift_part : NumPart (fun x => Nat.size x.1.1) 1 := n_part.bits bits_enough

/-! ## The groups -/

theorem groups_part (o₁ : Ops arcL D₁) : Part D₁ fun x => groupsOf x.1 :=
  op (F := fun x : Raw × ℕ × ℕ => ((Nat.size x.1.1, x.2), ([] : List (ℕ × Arc)), x.1.2.1)) (group_loop o₁)
    (pr (pr shift_part.prog ghost_part) (pr (slow o₁.nil) arcs_part))
    (fun x hx => ⟨hx.shift.trans hx.logs, hx.logs, [], rfl, hx.valid, hx.cost, hx.caps, hx.groups⟩) 2
    (fun _ _ => by dsimp only; omega) fun x hx => hx.costs.2.2.2.2.2.1

theorem groupList_part : Part (Layout.nat.prod arcL).list fun x => groupsOf x.1 := by
  obtain ⟨D₁, o₁⟩ := exists_ops arcL
  exact op (F := fun x : Raw × ℕ × ℕ => groupsOf x.1) (G := fun l => l) o₁.list (groups_part o₁) (fun x hx => hx.keyed) 1 (fun x hx => by
    have := hx.groups.trans hx.logs
    unfold keyBits
    omega) fun x hx => by have := hx.costs.2.2.2.1; omega

theorem index_part (o₂ : Ops .nat D₂) : Part D₂ fun x => indexTree (groupsOf x.1) :=
  p1 (op (F := fun x : Raw × ℕ × ℕ => (x.2, (([] : List (ℕ × ℕ)), 0), groupsOf x.1)) (index_loop o₂)
    (pr ghost_part (pr (pr (slow o₂.nil) (slow (TreeFast.natConst 0))) groupList_part))
    (fun x hx => ⟨hx.logs, List.Pairwise.nil, le_rfl, by
      rw [Nat.zero_add]
      exact hx.groups⟩) 2
    (fun _ _ => by dsimp only; omega) fun x hx => hx.costs.2.2.2.2.2.2)

theorem index_length_le {x : Raw × ℕ × ℕ} (hx : Good x) :
    (indexTree (groupsOf x.1)).length ≤ (groupsOf x.1).length := by
  obtain ⟨g1, g2, g3⟩ := indexTree_spec _ hx.keyed
  have h1 := (List.subperm_of_subset (keyed_nodup g2) (l₂ := (groupsOf x.1).zipIdx.map
    fun e => (e.1.1, e.2)) fun e he => ?_).length_le
  · simpa using h1
  · obtain ⟨v, hv⟩ := (g3 e.1 e.2).1 he
    exact List.mem_map.2 ⟨((e.1, v), e.2), List.mk_mem_zipIdx_iff_getElem?.2 hv, rfl⟩

theorem numbers_part : Part Layout.nat.list fun x => groupNumbers x.1 := by
  obtain ⟨D₂, o₂⟩ := exists_ops Layout.nat
  refine op (F := fun x : Raw × ℕ × ℕ => ((Nat.size x.1.1, indexTree (groupsOf x.1), x.2), x.1.2.1))
    (Computes.map (groupOf_computes o₂) (fun x => x.1.2.2.1) fun _ _ _ _ => le_rfl)
    (pr (pr shift_part.prog (pr (index_part o₂) ghost_part)) arcs_part) (fun x hx a ha => ?_) 2
    (fun _ _ => by dsimp only; omega) fun x hx => ?_
  · exact ⟨hx.shift.trans hx.logs, hx.logs, (indexTree_spec _ hx.keyed).2.1,
      le_trans (Nat.size_le_size (index_length_le hx)) hx.groups, hx.valid a ha, hx.cost a ha⟩
  · refine le_trans (le_of_eq ?_) hx.costs.2.2.2.2.2.1
    simp

/-! ## The numbers of the vertices -/

theorem start_part (o₃ : Ops .int D₃) : Part D₃ fun x => (x.1.2.2.foldl startStep ([], 0)).1 :=
  p1 (op (F := fun x : Raw × ℕ × ℕ => (x.2, (([] : List (ℕ × ℤ)), 0), x.1.2.2)) (start_loop o₃)
    (pr ghost_part (pr (pr (slow o₃.nil) (slow (TreeFast.natConst 0))) inflow_part))
    (fun x hx => ⟨hx.logs, List.Pairwise.nil, le_rfl, by
      rw [Nat.zero_add, hx.inflow_length]
      exact hx.shift, hx.inflow⟩) 2
    (fun _ _ => by dsimp only; omega) fun x hx => by
      dsimp only
      rw [hx.inflow_length]
      exact hx.costs.2.2.2.2.1)

theorem excess_part (o₃ : Ops .int D₃) : Part D₃ fun x => excess x.1 :=
  op (F := fun x : Raw × ℕ × ℕ => (x.2, (x.1.2.2.foldl startStep ([], 0)).1, groupsOf x.1))
    (excess_loop o₃) (pr ghost_part (pr (start_part o₃) groupList_part))
    (fun x hx => ⟨hx.logs, _, _, hx.start_eq, hx.shift, fun e he => (hx.group_bounds e he).1,
      fun v hv => hx.start_bound hv⟩) 2
    (fun _ _ => by dsimp only; omega) fun x hx => hx.costs.2.2.2.2.2.2

theorem excessList_part : Part (Layout.nat.prod .int).list fun x => excess x.1 := by
  obtain ⟨D₃, o₃⟩ := exists_ops Layout.int
  exact op (F := fun x : Raw × ℕ × ℕ => excess x.1) (G := fun l => l) o₃.list (excess_part o₃) (fun x hx => by
    rw [hx.excess_eq]
    exact keyed_table _ _) 1 (fun x hx => by
    have := hx.shift.trans hx.logs
    rw [keyBits, hx.excess_length]
    omega) fun x hx => by
    have := hx.costs.2.1
    rw [hx.excess_length]
    omega

/-! ## The arcs of the augmented instance -/

theorem costMax_part : NumPart (fun x => costMax x.1) 1 := by
  refine maxOf_num (g := fun e : ℕ × Arc => e.2.2.2.2.natAbs) groupList_part ?_ (fun x hx e he =>
    (hx.group_bounds e he).2.2.trans (pow_le_bits le_rfl)) 1 fun x hx => ?_
  · exact (IntNum.natAbs (F := fun x : ℕ × ℕ × ℕ × Arc => x.2.2.2.2.2.2) (K := 1)
      ⟨(TreeFast.id _ _ _).snd.snd.snd.snd.snd.snd, fun x hx => hx.2⟩).prog
  · have := hx.costs.2.2.2.1
    omega

theorem price_part : NumPart (fun x => rootPrice x.1) 4 :=
  (Num.const 1).add (costMax_part.mul n_part bits_enough)

theorem roots_part : Part arcL.list fun x => (excess x.1).flatMap (rootArcs x.1.1 (rootPrice x.1)) :=
  op (F := fun x : Raw × ℕ × ℕ => ((x.1.1, (rootPrice x.1 : ℤ), x.2.1), excess x.1)) (rootArcs_loop 3)
    (pr (pr n_part.prog (pr price_part.toInt.prog (Computes.nothing _ _ _ _))) excessList_part)
    (fun x hx => hx.excess_bound) 2 (fun _ _ => by dsimp only; omega) fun x hx => by
      have := hx.costs.2.1
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, hx.excess_length]
      omega

theorem grouped_part : Part arcL.list fun x => (groupsOf x.1).map Prod.snd :=
  op (F := fun x : Raw × ℕ × ℕ => ((), groupsOf x.1)) (Computes.map (A := .unit) (B := Layout.nat.prod arcL)
    (C := arcL) (f := fun x => x.2.2) (dom := fun _ => True) (size := fun _ => 0) (t := fun _ => 0)
    (TreeFast.id _ _ _).snd.snd (fun _ => 0) fun _ _ _ _ => le_rfl)
    (pr (slow (Computes.const () (fun i => i.elim0) (fun _ => trivial) _ _)) groupList_part)
    (fun _ _ _ _ => trivial) 1 (fun _ _ => Nat.zero_le _) fun x hx => by
      have := hx.costs.2.2.2.1
      simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      omega

theorem allArcs_part : Part arcL.list fun x => allArcs x.1 :=
  op (F := fun x : Raw × ℕ × ℕ => ((groupsOf x.1).map Prod.snd,
      (excess x.1).flatMap (rootArcs x.1.1 (rootPrice x.1)))) (Computes.append arcL fun _ => 0)
    (pr grouped_part roots_part) (fun _ _ => trivial) 3 (fun _ _ => Nat.zero_le _) fun x hx => by
      have h1 := hx.costs.2.1
      have h2 := hx.costs.2.2.2.1
      dsimp only
      rw [List.length_map, Good.length_roots, hx.excess_length]
      omega

/-! ## The parameter `h` -/

theorem numArcs_part : NumPart (fun x => (allArcs x.1).length) 2 := by
  refine ⟨fast (Computes.length arcL _) allArcs_part fun _ _ => trivial, fun x hx => ?_⟩
  rw [hx.length_allArcs]
  have h1 := hx.n_le
  have h2 := (Nat.lt_size_self _).le.trans (two_pow_mono (hx.groups.trans hx.logs))
  have h3 : 2 ^ (x.2.1 + 2) ≤ 2 ^ (2 * (x.2.1 + 1)) := two_pow_mono (by omega)
  rw [pow_add] at h3
  omega

theorem maxCap_part : NumPart (fun x => maxOf (fun a : Arc => a.2.2.1) (allArcs x.1)) 5 :=
  maxOf_num (g := fun a : Arc => a.2.2.1) allArcs_part (TreeFast.id _ _ _).snd.snd.snd.snd.fst
    (fun x hx => hx.allArcs_cap) 3 fun x hx => by
      have h1 := hx.costs.2.1
      have h2 := hx.costs.2.2.2.1
      rw [hx.length_allArcs]
      omega

theorem maxInflow_part : NumPart (fun x => maxOf Int.natAbs x.1.2.2) 1 := by
  refine maxOf_num inflow_part ?_ (fun x hx e he =>
    (hx.inflow e he).trans (pow_le_bits le_rfl)) 1 fun x hx => ?_
  · exact (IntNum.natAbs (F := fun x : ℕ × ℕ × ℤ => x.2.2) (K := 1)
      ⟨(TreeFast.id _ _ _).snd.snd, fun x hx => hx.2⟩).prog
  · have := hx.costs.2.1
    rw [hx.inflow_length]
    omega

theorem exponent_part : Part .nat fun x => 128 + Nat.size (total x.1 - 1) :=
  ((Num.const 128).add ((((((((Num.const 2).add n_part).add numArcs_part).add maxCap_part).add
    price_part).add maxInflow_part).sub' (.const 1)).bits bits_enough)).prog

/-! ## The sum of the net inflows, and the whole program -/

theorem balanced_part : Part .bool fun x => decide (x.1.2.2.sum.natAbs = 0) := by
  refine fast (G := fun n : ℕ => decide (n = 0))
    ((TreeFast.id .nat (fun _ => True) fun _ => 0).eq (TreeFast.natConst 0))
    (sum_num (K := 2) inflow_part (fun x hx => ?_) 1 fun x hx => ?_).natAbs.prog fun _ _ => trivial
  · refine (List.sum_le_length_nsmul _ (2 ^ x.2.1) fun a ha => ?_).trans ?_
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      exact hx.inflow z hz
    · rw [List.length_map, hx.inflow_length, smul_eq_mul]
      refine (Nat.mul_le_mul_right _ hx.n_le).trans ?_
      rw [← pow_add]
      exact two_pow_mono (by omega)
  · have := hx.costs.2.1
    rw [hx.inflow_length]
    omega

theorem prep_computes : Part Prepared.layout fun x => prep x.1 :=
  pr balanced_part (pr (pr n_part.prog (pr exponent_part (pr allArcs_part inflow_part)))
    (pr arcs_part numbers_part))

end PrepareProgram

end MinCostFlowRandomizedNearLinear
