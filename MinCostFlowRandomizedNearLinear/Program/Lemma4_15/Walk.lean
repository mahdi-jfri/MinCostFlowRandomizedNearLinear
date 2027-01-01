module

public import Mathlib.Tactic.Ring
public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_15.Round

/-!
# Closed walks that are found step by step

The program of Lemma 4.15 follows unused arcs and appends each new step at the end of the walk. This file
has the facts about walks that its loops need. They restate parts of the proofs of `exists_trail`,
`exists_circuits`, `exists_push` and `round` for a walk that grows at its end.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

open Lemma4_15

variable {W A : Type*} [DecidableEq W]

omit [DecidableEq W] in
theorem isWalk_append (G : DirectedMultigraph W A) {d : A × Bool} :
    ∀ {l : List (A × Bool)} {x y : W}, IsWalk G x l y → start G d = y →
      IsWalk G x (l ++ [d]) (finish G d)
  | [], _, _, h, hd => ⟨hd.trans (Eq.symm h), rfl⟩
  | _ :: _, _, _, h, hd => ⟨h.1, isWalk_append G h.2 hd⟩

theorem arcs_append (l : List (A × Bool)) (d : A × Bool) : arcs (l ++ [d]) = arcs l ++ [d.1] := by
  simp [arcs]

theorem change_append [DecidableEq A] (d : A × Bool) (a : A) :
    ∀ l : List (A × Bool), change (l ++ [d]) a =
      change l a + if d.1 = a then (if d.2 then 1 else -1) else 0
  | [] => by simp [change]
  | e :: l => by
    rw [List.cons_append, change, change, change_append d a l]
    ring

/-- The ends of an arc are the start and the end of a step along it. -/
theorem ind_ends (G : DirectedMultigraph W A) (d : A × Bool) (v : W) :
    ind (G.src d.1) v + ind (G.tgt d.1) v = ind (start G d) v + ind (finish G d) v := by
  unfold start finish
  cases d.2
  · exact add_comm _ _
  · rfl

/-- After a walk from `x` to `y` the unused arcs have even degrees, up to `x` and `y`. -/
theorem even_deg_sdiff [DecidableEq A] (G : DirectedMultigraph W A) {U : Finset A}
    (hU : ∀ v, Even (deg G U v)) {l : List (A × Bool)} {x y : W} (hw : IsWalk G x l y)
    (hnd : (arcs l).Nodup) (hl : ∀ a ∈ arcs l, a ∈ U) (v : W) :
    Even (deg G (U \ (arcs l).toFinset) v + ind x v + ind y v) := by
  have h1 : deg G (U \ (arcs l).toFinset) v + deg G (arcs l).toFinset v = deg G U v :=
    Finset.sum_sdiff fun a ha => hl a (List.mem_toFinset.1 ha)
  have h2 := even_deg_walk G v l _ _ hw hnd
  have h3 := hU v
  rw [Nat.even_iff] at h2 h3 ⊢
  omega

/-- If the walk has not returned to `x`, then an unused arc touches its end `y`. -/
theorem exists_unused (G : DirectedMultigraph W A) {U : Finset A} {x y : W} (hxy : y ≠ x)
    (hU : ∀ v, Even (deg G U v + ind x v + ind y v)) :
    ∃ d : A × Bool, d.1 ∈ U ∧ start G d = y := by
  by_contra hno
  push Not at hno
  have h0 : deg G U y = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have h1 := hno (a, true) ha
    have h2 := hno (a, false) ha
    simp only [start, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    simp [ind, h1, h2]
  have h1 := hU y
  simp [h0, ind, Ne.symm hxy] at h1

/-- The state of a round: the arcs of `U` are unused, and `δ` is the change of the amounts `M` along the
closed walks so far. `T` is the set of the temporary arcs. -/
structure Part [Fintype A] (G : DirectedMultigraph W A) (T : Finset A) (M : A → ℕ) (U : Finset A)
    (δ : A → ℤ) : Prop where
  /-- The unused arcs have even degrees. -/
  even : ∀ v, Even (deg G U v)
  /-- Unused arcs have odd amounts. -/
  odd : ∀ a ∈ U, Odd (M a)
  /-- Unused arcs did not change. -/
  unused : ∀ a ∈ U, δ a = 0
  /-- Arcs with an even amount do not change. -/
  fixed : ∀ a, ¬ Odd (M a) → δ a = 0
  /-- A used arc changes by one unit. -/
  used : ∀ a, Odd (M a) → a ∉ U → δ a = 1 ∨ δ a = -1
  /-- The net inflows do not change. -/
  net : ∀ v, net G δ v = 0
  /-- The total on the temporary arcs does not grow. -/
  temp : ∑ a ∈ T, δ a ≤ 0

/-- At the beginning of a round all arcs with an odd amount are unused. -/
theorem Part.init [Fintype A] (G : DirectedMultigraph W A) (T : Finset A) (M : A → ℕ)
    (hM : ∀ v, Even (Lemma4_15.net G (fun a => (M a : ℤ)) v)) :
    Part G T M (Finset.univ.filter fun a => Odd (M a)) fun _ => 0 where
  even v := by
    have := even_deg_odd G (fun a => (M a : ℤ)) v (hM v)
    simpa only [Int.odd_natCast] using this
  odd a ha := (Finset.mem_filter.1 ha).2
  unused _ _ := rfl
  fixed _ _ := rfl
  used a h1 h2 := absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, h1⟩) h2
  net v := by simp [Lemma4_15.net]
  temp := by simp

/-- One closed walk: the change `σ · change l` keeps the net inflows, and `σ` is chosen so that the total
on the temporary arcs does not grow. -/
theorem Part.push [Fintype A] [DecidableEq A] {G : DirectedMultigraph W A} {T : Finset A} {M : A → ℕ}
    {U : Finset A} {δ : A → ℤ} (hP : Part G T M U δ) {l : List (A × Bool)} {x : W}
    (hw : IsWalk G x l x) (hnd : (arcs l).Nodup) (hl : ∀ a ∈ arcs l, a ∈ U) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hσT : σ * ∑ a ∈ T, change l a ≤ 0) :
    Part G T M (U \ (arcs l).toFinset) fun a => δ a + σ * change l a where
  even v := by
    have := even_deg_sdiff G hP.even hw hnd hl v
    rw [Nat.even_iff] at this ⊢
    omega
  odd a ha := hP.odd a (Finset.mem_sdiff.1 ha).1
  unused a ha := by
    rw [Finset.mem_sdiff, List.mem_toFinset] at ha
    rw [hP.unused a ha.1, change_eq_zero l ha.2, mul_zero, add_zero]
  fixed a ha := by
    rw [hP.fixed a ha, change_eq_zero l fun h => ha (hP.odd a (hl a h)), mul_zero, add_zero]
  used a ha hU := by
    by_cases h : a ∈ arcs l
    · rw [hP.unused a (hl a h), zero_add]
      rcases hσ with rfl | rfl <;> rcases change_eq_or l hnd h with h | h <;> simp [h]
    · rw [change_eq_zero l h, mul_zero, add_zero]
      exact hP.used a ha fun h' => hU (Finset.mem_sdiff.2 ⟨h', by simpa using h⟩)
  net v := by
    rw [net_add, net_mul, net_change G v l x x hw, hP.net v]
    ring
  temp := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonpos hP.temp hσT

/-- What a round does to the amounts `M`, in units of `2^-(j+1)` before and `2^-j` after the round. -/
structure Rounded [Fintype A] (G : DirectedMultigraph W A) (T : Finset A) (M M' : A → ℕ) : Prop where
  /-- An amount goes to one of the two nearest even multiples. -/
  near : ∀ a, 2 * M' a = M a ∨ 2 * M' a = M a + 1 ∨ 2 * M' a + 1 = M a
  /-- The net inflows are the same. -/
  net : ∀ v, 2 * Lemma4_15.net G (fun a => (M' a : ℤ)) v = Lemma4_15.net G (fun a => (M a : ℤ)) v
  /-- The total on the temporary arcs does not grow. -/
  temp : 2 * ∑ a ∈ T, M' a ≤ ∑ a ∈ T, M a

/-- The end of a round. -/
theorem Part.rounded [Fintype A] {G : DirectedMultigraph W A} {T : Finset A} {M M' : A → ℕ}
    {δ : A → ℤ} (hP : Part G T M ∅ δ) (hM : ∀ a, (M' a : ℤ) = (M a + δ a) / 2) :
    Rounded G T M M' := by
  have h2 : ∀ a, 2 * (M' a : ℤ) = M a + δ a := fun a => by
    rw [hM a]
    by_cases ho : Odd (M a)
    · obtain ⟨t, ht⟩ := ho
      rcases hP.used a ⟨t, ht⟩ (Finset.notMem_empty a) with h | h <;> omega
    · have h := hP.fixed a ho
      rw [Nat.not_odd_iff] at ho
      omega
  refine ⟨fun a => ?_, fun v => ?_, ?_⟩
  · have h := h2 a
    by_cases ho : Odd (M a)
    · rcases hP.used a ho (Finset.notMem_empty a) with h | h <;> omega
    · have h := hP.fixed a ho
      omega
  · rw [← net_mul]
    simp only [h2]
    rw [net_add, hP.net v, add_zero]
  · have h3 : (2 : ℤ) * ∑ a ∈ T, (M' a : ℤ) = ∑ a ∈ T, (M a : ℤ) + ∑ a ∈ T, δ a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => h2 a
    have h4 := hP.temp
    have h5 : (2 : ℤ) * ∑ a ∈ T, (M' a : ℤ) ≤ ∑ a ∈ T, (M a : ℤ) := by omega
    exact_mod_cast h5

end EulerProgram

end MinCostFlowRandomizedNearLinear
