module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_21
public import MinCostFlowRandomizedNearLinear.Program.Check.Data

/-!
# Undoing the grouping (Lemma 4.21(a))

The program goes through the given arcs in input order. It keeps, for each group, how much of the amount of
the group is given away, and gives each arc as much of the rest as its capacity allows. Arcs of capacity
zero get zero.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace FillProgram

open Matrix

/-! ### The function -/

/-- The input: the prepared data and the amounts of the arcs of the augmented instance. -/
abbrev In : Type := Prepared × List ℕ

/-- The capacity of arc `i`. -/
def capAt (P : Prepared) (i : ℕ) : ℕ := (P.arcs.getD i (0, 0, 0, 0)).2.2.1

/-- The group of arc `i`. It has a meaning only if the arc has positive capacity. -/
def grpAt (P : Prepared) (i : ℕ) : ℕ := P.group.getD i 0

/-- The total capacity of the arcs of group `g` among the first `i` arcs. -/
def pre (P : Prepared) (g i : ℕ) : ℕ := ∑ j ∈ Finset.range i, if grpAt P j = g then capAt P j else 0

/-- How much of the amount of group `g` is given away before arc `i`. -/
def used (x : In) (g i : ℕ) : ℕ := min (x.2.getD g 0) (pre x.1 g i)

/-- The amount that arc `i` gets. -/
def share (x : In) (i : ℕ) : ℕ := used x (grpAt x.1 i) (i + 1) - used x (grpAt x.1 i) i

theorem pre_succ (P : Prepared) (g i : ℕ) :
    pre P g (i + 1) = pre P g i + if grpAt P i = g then capAt P i else 0 :=
  Finset.sum_range_succ _ _

/-- Each arc gets as much of the rest as its capacity allows. -/
theorem share_eq (x : In) (i : ℕ) : share x i =
    min (x.2.getD (grpAt x.1 i) 0 - used x (grpAt x.1 i) i) (capAt x.1 i) := by
  simp only [share, used, pre_succ, ite_true]
  omega

theorem used_succ (x : In) (g i : ℕ) :
    used x g (i + 1) = if grpAt x.1 i = g then used x g i + share x i else used x g i := by
  by_cases h : grpAt x.1 i = g
  · subst h
    simp only [share, used, pre_succ, ite_true]
    omega
  · simp [used, pre_succ, h]

/-- What the program needs from its input. -/
structure Dom (x : In) : Prop where
  group_length : x.1.group.length = x.1.arcs.length
  group_lt : ∀ i < x.1.arcs.length, 0 < capAt x.1 i → grpAt x.1 i < x.1.A.k
  cap_le : ∀ i < x.1.arcs.length, capAt x.1 i ≤ 2 ^ x.1.A.h
  f_length : x.2.length = x.1.A.k
  f_le : ∀ a ∈ x.2, a ≤ 2 ^ (32 * x.1.A.h)

/-! ### Correctness -/

section Correct

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {P : Prepared}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin P.A.k} (hP : P.Stores J num)

include hP

theorem arcs_length : P.arcs.length = m := by rw [hP.arcs, List.length_ofFn]

theorem capAt_eq (i : Fin m) : capAt P i = J.capacity i := by
  rw [capAt, hP.arcs, List.getD_eq_getElem _ _ (by simp)]
  simp

theorem grpAt_eq (i : Fin m) (hi : 0 < J.capacity i) (g : J.groups) :
    grpAt P i = num (.inl g) ↔ J.arcKey i = g.1 := by
  rw [grpAt, hP.group i hi]
  constructor
  · intro h
    have := Sum.inl.inj (num.injective (Fin.ext h))
    exact congrArg Subtype.val this
  · intro h
    exact congrArg (fun g => (num (.inl g) : ℕ)) (Subtype.ext h)

/-- The total capacity before the end is the capacity of the grouped arc. -/
theorem pre_eq (g : J.groups) : pre P (num (.inl g)) m = J.grouped.capacity g := by
  change _ = ∑ i with J.arcKey i = g.1, J.capacity i
  rw [pre, Finset.sum_range, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [capAt_eq hP]
  rcases Nat.eq_zero_or_pos (J.capacity i) with h | h
  · simp [h]
  · simp only [grpAt_eq hP i h]

/-- The arcs of a group together get the amount of the group. -/
theorem sum_share (f : List ℕ) (g : J.groups) (hf : f.getD (num (.inl g)) 0 ≤ J.grouped.capacity g) :
    ∑ i with J.arcKey i = g.1, share (P, f) i = f.getD (num (.inl g)) 0 := by
  have hmono : Monotone (used (P, f) (num (.inl g))) := monotone_nat_of_le_succ fun i => by
    simp only [used, pre_succ]; omega
  have h1 := Finset.sum_range_tsub hmono m
  have h2 : used (P, f) (num (.inl g)) m = f.getD (num (.inl g)) 0 := by
    rw [used, pre_eq hP]; exact min_eq_left hf
  have h3 : used (P, f) (num (.inl g)) 0 = 0 := by simp [used, pre]
  rw [h2, h3, Nat.sub_zero, Finset.sum_range] at h1
  rw [← h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos (J.capacity i) with h | h
  · have hs : share (P, f) i = 0 := by rw [share_eq, capAt_eq hP, h, min_zero]
    rw [hs, used_succ, hs]
    simp
  · rw [← if_congr (grpAt_eq hP i h g) rfl rfl, used_succ]
    split_ifs <;> omega

/-- The new flow is feasible, and the prices still certify it. This is the proof of Lemma 4.21(a) for the
flow that the program computes. -/
theorem share_correct (f : List ℕ)
    (hf : J.grouped.IsFeasible (fun g => flowVector num f (.inl g))) :
    J.IsFeasible (fun i => (share (P, f) i : ℝ)) ∧
      ∀ q, J.grouped.IsCertifying (fun g => flowVector num f (.inl g)) q →
        J.IsCertifying (fun i => (share (P, f) i : ℝ)) q := by
  have hle : ∀ i : Fin m, share (P, f) i ≤ J.capacity i := fun i => by
    rw [share_eq, capAt_eq hP]; exact min_le_right _ _
  have hcap : ∀ g : J.groups, f.getD (num (.inl g)) 0 ≤ J.grouped.capacity g := fun g =>
    Nat.cast_le.mp (hf.le_capacity g)
  have hsum : ∀ g : J.groups, ∑ i with J.arcKey i = g.1, share (P, f) i = f.getD (num (.inl g)) 0 :=
    fun g => sum_share hP f g (hcap g)
  refine ⟨⟨?_, fun i => Nat.cast_nonneg _, fun i => Nat.cast_le.mpr (hle i)⟩, fun q hq => ?_⟩
  · rw [Lemma4_21.netInflow_groups J _ (fun g => flowVector num f (.inl g)) ?_ ?_, hf.netInflow]
    · rfl
    · intro i hi
      exact_mod_cast Nat.le_zero.mp (hi ▸ hle i)
    · intro g
      change ∑ i with J.arcKey i = g.1, ((share (P, f) i : ℕ) : ℝ) = ((f.getD (num (.inl g)) 0 : ℕ) : ℝ)
      exact_mod_cast hsum g
  · rintro _ _ _ (⟨i, hi⟩ | ⟨i, hi⟩)
    · -- If an arc has room, then its group has room.
      have hi' : share (P, f) i < J.capacity i := Nat.cast_lt.mp hi
      have hm := Lemma4_21.key_mem J i (by omega)
      have hroom : f.getD (num (.inl ⟨_, hm⟩)) 0 < J.grouped.capacity ⟨_, hm⟩ := by
        rw [← hsum]
        exact Finset.sum_lt_sum (fun j _ => hle j)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, hi'⟩
      exact hq _ _ _ (.forward (I := J.grouped) ⟨_, hm⟩ (Nat.cast_lt.mpr hroom))
    · -- If an arc has positive flow, then its group has positive flow.
      have hi' : 0 < share (P, f) i := Nat.cast_pos.mp hi
      have hm := Lemma4_21.key_mem J i (by have := hle i; omega)
      have hpos : 0 < f.getD (num (.inl ⟨_, hm⟩)) 0 := by
        rw [← hsum]
        exact hi'.trans_le (Finset.single_le_sum (f := fun i : Fin m => share (P, f) i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))
      exact hq _ _ _ (.backward (I := J.grouped) ⟨_, hm⟩ (Nat.cast_pos.mpr hpos))

theorem dom_of_stores {f : List ℕ} (h1 : f.length = P.A.k)
    (h2 : ∀ a ∈ f, a ≤ 2 ^ (32 * P.A.h)) : Dom (P, f) := by
  have hm := arcs_length hP
  refine ⟨hP.group_length.trans hm.symm, fun i hi hc => ?_, fun i hi => ?_, h1, h2⟩
  · change i < P.arcs.length at hi
    rw [hm] at hi
    rw [capAt_eq hP ⟨i, hi⟩] at hc
    change P.group.getD i 0 < P.A.k
    rw [hP.group ⟨i, hi⟩ hc]
    exact Fin.isLt _
  · change i < P.arcs.length at hi
    rw [hm] at hi
    rw [capAt_eq hP ⟨i, hi⟩]
    rcases Nat.eq_zero_or_pos (J.capacity ⟨i, hi⟩) with h | h
    · rw [h]; exact Nat.zero_le _
    · refine le_trans ?_ (CheckProgram.capacity_le hP.stored
        (.inl ⟨_, Lemma4_21.key_mem J ⟨i, hi⟩ h.ne'⟩))
      change _ ≤ ∑ j with J.arcKey j = J.arcKey ⟨i, hi⟩, J.capacity j
      exact Finset.single_le_sum (f := J.capacity) (a := ⟨i, hi⟩) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

end Correct

end FillProgram

end MinCostFlowRandomizedNearLinear
