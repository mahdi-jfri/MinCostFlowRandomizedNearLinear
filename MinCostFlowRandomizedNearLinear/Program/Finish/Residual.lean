module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_20
public import MinCostFlowRandomizedNearLinear.Program.Check.Access
public import MinCostFlowRandomizedNearLinear.Program.Finish.SearchLoop

/-!
# The set `A` of Lemma 4.20(b)

The program lists the residual steps along the grouped arcs, and a step from the root `n` to every vertex
`v` with `f_{vr} > 0`. The vertices that a graph search from the root reaches are the set `A`. An arc that
gives no step is replaced by a loop, which does not change what is reached.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace ReachProgram

open Cslib.WordRAM BoxProgram FinishProgram CheckProgram SearchProgram

/-- The input: the stored instance and the amounts. -/
abbrev In : Type := StoredInstance × List ℕ

/-- How the input is stored. -/
abbrev inL : Layout In := StoredInstance.layout.prod Layout.nat.list

/-- The step along arc `i`, if it is a grouped arc with room. -/
def fwd (x : In) (i : ℕ) : ℕ × ℕ :=
  if decide ((arcAt x.1 i).1 < x.1.n) && (decide ((arcAt x.1 i).2.1 < x.1.n) &&
    decide (x.2.getD i 0 < (arcAt x.1 i).2.2.1))
  then ((arcAt x.1 i).1, (arcAt x.1 i).2.1) else ((arcAt x.1 i).1, (arcAt x.1 i).1)

/-- The step back along arc `i`, if the arc does not start at the root and has positive flow. -/
def bwd (x : In) (i : ℕ) : ℕ × ℕ :=
  if decide ((arcAt x.1 i).1 < x.1.n) && decide (0 < x.2.getD i 0)
  then ((arcAt x.1 i).2.1, (arcAt x.1 i).1) else ((arcAt x.1 i).1, (arcAt x.1 i).1)

/-- The graph of the search. -/
def graph (x : In) : Gr :=
  (x.1.n + 1, (List.range x.1.k).map (fwd x) ++ (List.range x.1.k).map (bwd x))

theorem edge_iff (x : In) (a b : ℕ) :
    Edge (graph x) a b ↔ ∃ i < x.1.k, fwd x i = (a, b) ∨ bwd x i = (a, b) := by
  have h1 : Edge (graph x) a b ↔ (a, b) ∈ (graph x).2 := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      refine ⟨e, he, ?_⟩
      rw [← h1, ← h2, tl, hd, List.getD_eq_getElem _ _ he]
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, by rw [tl, List.getD_eq_getElem _ _ he, h],
        by rw [hd, List.getD_eq_getElem _ _ he, h]⟩
  rw [h1]
  simp only [graph, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, .inl h⟩
    · exact ⟨i, hi, .inr h⟩
  · rintro ⟨i, hi, h | h⟩
    · exact .inl ⟨i, hi, h⟩
    · exact .inr ⟨i, hi, h⟩

theorem ok_graph {x : In} (hx : Good x.1) : Ok (graph x) := by
  have key : ∀ e ∈ (graph x).2, e.1 < x.1.n + 1 ∧ e.2 < x.1.n + 1 := by
    intro e he
    simp only [graph, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    · have h1 := hx.src_le i hi
      have h2 := hx.tgt_le i hi
      simp only [fwd, bwd]
      split_ifs <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨Nat.succ_pos _, fun e he => ?_, fun e he => ?_⟩
  · rw [tl, List.getD_eq_getElem _ _ he]; exact (key _ (List.getElem_mem he)).1
  · rw [hd, List.getD_eq_getElem _ _ he]; exact (key _ (List.getElem_mem he)).2

/-! ### Correctness -/

section Correct

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} (hS : A.Stores J num) (f : List ℕ)

include hS

/-- The edges of the search are residual steps along grouped arcs, steps from the root to a vertex `v` with
`f_{vr} > 0`, and loops. -/
theorem edge_sound {a b : ℕ} (h : Edge (graph (A, f)) a b) : a = b ∨
    (∃ v : Fin n, a = n ∧ b = v ∧ 0 < flowVector num f (.inr (v, false))) ∨
    ∃ (v w : Fin n) (κ : ℤ), a = v ∧ b = w ∧
      J.grouped.ResidualStep (fun g => flowVector num f (.inl g)) v w κ := by
  obtain ⟨i, hi, h⟩ := (edge_iff _ _ _).1 h
  obtain ⟨j, rfl⟩ := exists_num num hi
  simp only [fwd, bwd, arcAt_num hS, hS.n_eq] at h
  rcases h with h | h
  · split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      rcases j with g | ⟨v, _ | _⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inr (.inr ⟨_, _, _, rfl, rfl, .forward (I := J.grouped) g (Nat.cast_lt.mpr h3)⟩)
      · exact absurd h2 (lt_irrefl n)
      · exact absurd h1 (lt_irrefl n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inl rfl
  · split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨h1, h3⟩ := hc
      rcases j with g | ⟨v, _ | _⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inr (.inr ⟨_, _, _, rfl, rfl, .backward (I := J.grouped) g (Nat.cast_pos.mpr h3)⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inr (.inl ⟨v, rfl, rfl, Nat.cast_pos.mpr h3⟩)
      · exact absurd h1 (lt_irrefl n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inl rfl

theorem edge_root {v : Fin n} (h : 0 < flowVector num f (.inr (v, false))) :
    Edge (graph (A, f)) n v := by
  refine (edge_iff _ _ _).2 ⟨num (.inr (v, false)), Fin.isLt _, .inr ?_⟩
  have h1 : 0 < f.getD (num (.inr (v, false))) 0 := Nat.cast_pos.mp h
  have h2 : arcAt A (num (.inr (v, false))) = ((v : ℕ), n, J.augmented.capacity (.inr (v, false)),
    J.augmented.cost (.inr (v, false))) := arcAt_num hS _
  simp only [bwd, h2, hS.n_eq, v.isLt, h1, decide_true, Bool.and_self, ite_true]

theorem edge_step {v w : Fin n} {κ : ℤ}
    (h : J.grouped.ResidualStep (fun g => flowVector num f (.inl g)) v w κ) :
    Edge (graph (A, f)) v w := by
  have h2 : ∀ g : J.groups, arcAt A (num (.inl g)) = ((g.1.1 : ℕ), (g.1.2.1 : ℕ),
    J.grouped.capacity g, J.grouped.cost g) := fun g => arcAt_num hS _
  cases h with
  | forward g h =>
    have h1 : f.getD (num (.inl g)) 0 < J.grouped.capacity g := Nat.cast_lt.mp h
    refine (edge_iff _ _ _).2 ⟨num (.inl g), Fin.isLt _, .inl ?_⟩
    simp only [fwd, h2, hS.n_eq, Fin.isLt, h1, decide_true, Bool.and_self, ite_true]
    rfl
  | backward g h =>
    have h1 : 0 < f.getD (num (.inl g)) 0 := Nat.cast_pos.mp h
    refine (edge_iff _ _ _).2 ⟨num (.inl g), Fin.isLt _, .inr ?_⟩
    simp only [bwd, h2, hS.n_eq, Fin.isLt, h1, decide_true, Bool.and_self, ite_true]
    rfl

/-- The search from the root reaches the set `A`. -/
theorem reach_iff (v : Fin n) : Relation.TransGen (Edge (graph (A, f))) n v ↔
    v ∈ J.reachedSet (flowVector num f) := by
  constructor
  · intro h
    have key : ∀ z, Relation.TransGen (Edge (graph (A, f))) n z →
        z = n ∨ ∃ w ∈ J.reachedSet (flowVector num f), (w : ℕ) = z := by
      have hstep : ∀ a b, (a = n ∨ ∃ w ∈ J.reachedSet (flowVector num f), (w : ℕ) = a) →
          Edge (graph (A, f)) a b → b = n ∨ ∃ w ∈ J.reachedSet (flowVector num f), (w : ℕ) = b := by
        intro a b ha hab
        rcases edge_sound hS f hab with rfl | ⟨v, -, rfl, hv⟩ | ⟨v, w, κ, rfl, rfl, hs⟩
        · exact ha
        · exact .inr ⟨v, Lemma4_20.mem_reachedSet_of_pos J hv, rfl⟩
        · rcases ha with ha | ⟨u, hu, huv⟩
          · exact absurd ha v.isLt.ne
          · obtain rfl : u = v := Fin.ext huv
            exact .inr ⟨w, Lemma4_20.mem_reachedSet_of_step J hu hs, rfl⟩
      intro z hz
      induction hz with
      | single h => exact hstep _ _ (.inl rfl) h
      | tail _ h ih => exact hstep _ _ ih h
    rcases key v h with h | ⟨w, hw, h⟩
    · exact absurd h v.isLt.ne
    · rwa [← Fin.ext h]
  · intro h
    obtain ⟨u, hu, hp⟩ := (Lemma4_20.mem_reachedSet J).1 h
    clear h
    induction hp with
    | refl => exact .single (edge_root hS f hu)
    | tail _ h ih =>
      obtain ⟨κ, h⟩ := h
      exact .tail ih (edge_step hS f h)

end Correct

/-! ### The program -/

/-- The inputs of the program. -/
def Dom (x : In) : Prop := Good x.1 ∧ x.2.length = x.1.k

theorem computes_graph : Computes inL grL graph Dom (fun x => x.1.h) fun x => x.1.k := by
  let d : In × ℕ → Prop := fun y => Dom y.1 ∧ y.2 < y.1.1.k
  have g0 := ident (inL.prod .nat) d (fun y => y.1.1.h) (fun _ => 0)
  have E : Env (inL.prod .nat) (fun y => y.1.1) d (fun y => y.1.1.h) (fun _ => 0) :=
    ⟨fst (fst g0), fun _ h => h.1.1, fun _ _ => rfl⟩
  have hi := snd g0
  have hlt : ∀ y, d y → y.2 < y.1.1.k := fun _ h => h.2
  have hs := E.src hi hlt
  have ht := E.tgt hi hlt
  have hf : Computes (inL.prod .nat) .nat (fun y => y.1.2.getD y.2 0) d (fun y => y.1.1.h)
      (fun _ => 0) := entry 0 (snd (fst g0)) hi fun y hy => by rw [hy.1.2]; exact hy.2
  have hsn := natLt hs E.n
  have h1 : Computes (inL.prod .nat) (Layout.nat.prod .nat) (fun y => fwd y.1 y.2) d
      (fun y => y.1.1.h) (fun _ => 0) :=
    BoxProgram.ite (CheckProgram.and hsn (CheckProgram.and (natLt ht E.n) (natLt hf (E.cap hi hlt))))
      (pair hs ht) (pair hs hs)
  have h2 : Computes (inL.prod .nat) (Layout.nat.prod .nat) (fun y => bwd y.1 y.2) d
      (fun y => y.1.1.h) (fun _ => 0) :=
    BoxProgram.ite (CheckProgram.and hsn (natLt (natConst 0 _ _ _) hf)) (pair ht hs) (pair hs hs)
  have h0 := ident inL Dom (fun x => x.1.h) (fun x => x.1.k)
  have E₀ : Env inL (fun x => x.1) Dom (fun x => x.1.h) (fun x => x.1.k) :=
    ⟨fst h0, fun _ h => h.1, fun _ _ => rfl⟩
  have l1 := tabulate E₀.k h1 (fun _ => 0) (fun _ _ _ => le_rfl) 1 fun x _ => by omega
  have l2 := tabulate E₀.k h2 (fun _ => 0) (fun _ _ _ => le_rfl) 1 fun x _ => by omega
  exact pair (E₀.succ_n 1 (by omega)) (comp (Computes.append (Layout.nat.prod .nat) fun _ => 0)
    (pair l1 l2) 2 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun x _ => by simp; omega)

/-- The marks of the vertices without the root, as truth values. -/
theorem computes_marks : Computes (Layout.nat.prod Layout.nat.list) Layout.bool.list
    (fun z => (List.range z.1).map fun i => decide (0 < z.2.getD i 0)) (fun z => z.1 ≤ z.2.length)
    (fun _ => 0) fun z => z.1 := by
  have h0 := ident (Layout.nat.prod Layout.nat.list) (fun z => z.1 ≤ z.2.length) (fun _ => 0)
    fun z => z.1
  have g0 := ident ((Layout.nat.prod Layout.nat.list).prod .nat)
    (fun y => y.1.1 ≤ y.1.2.length ∧ y.2 < y.1.1) (fun _ => 0) (fun _ => 0)
  exact tabulate (fst h0) (natLt (natConst 0 _ _ _) (entry 0 (snd (fst g0)) (snd g0) fun y hy =>
    hy.2.trans_le hy.1)) (fun _ => 0) (fun _ _ _ => le_rfl) 1 fun x _ => by omega

theorem graph_length (x : In) : (graph x).2.length = 2 * x.1.k := by
  simp [graph]; omega

theorem exists_program : ∃ F : In → List Bool, (∀ x, Dom x → (F x).length = x.1.n ∧
      ∀ v < x.1.n, (F x).getD v false = true ↔ Relation.TransGen (Edge (graph x)) x.1.n v) ∧
    Computes inL Layout.bool.list F Dom (fun x => x.1.h) fun x => x.1.k := by
  obtain ⟨M, hM, hc⟩ := exists_reach
  refine ⟨fun x => (List.range x.1.n).map fun i => decide (0 < (M (graph x)).getD i 0),
    fun x hx => ⟨by simp, fun v hv => ?_⟩, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by simpa using hv)]
    simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq, Nat.pos_iff_ne_zero]
    exact (hM _ (ok_graph hx.1)).2 v (Nat.lt_succ_of_lt hv)
  · have h0 := ident inL Dom (fun x => x.1.h) (fun x => x.1.k)
    have E₀ : Env inL (fun x => x.1) Dom (fun x => x.1.h) (fun x => x.1.k) :=
      ⟨fst h0, fun _ h => h.1, fun _ _ => rfl⟩
    have h1 := comp hc computes_graph 6 (fun x hx => ok_graph hx.1) (fun x hx => by
      have h1 := E₀.size_n 1 (by omega) x hx
      have h2 := E₀.size_k x hx
      have h3 := size_mul_le 2 x.1.k
      have h4 := size_le_self 2
      rw [bitsOf, graph_length]
      change Nat.size (x.1.n + 1) + _ ≤ _
      omega) fun x hx => by
        have h1 := hx.1.n_le_k
        rw [graph_length]
        change x.1.n + 1 + _ ≤ _
        omega
    exact comp (F := fun x => (x.1.n, M (graph x))) computes_marks
      (pair (F := fun x : In => x.1.n) (G := fun x => M (graph x)) E₀.n h1) 1 (fun x hx => by
      change x.1.n ≤ (M (graph x)).length
      rw [(hM _ (ok_graph hx.1)).1]
      exact Nat.le_succ _) (fun _ _ => Nat.zero_le _) fun x hx => by
        have := hx.1.n_le_k; dsimp only; omega

end ReachProgram

end MinCostFlowRandomizedNearLinear
