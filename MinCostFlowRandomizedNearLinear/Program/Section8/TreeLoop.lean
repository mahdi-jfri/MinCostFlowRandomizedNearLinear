module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_23
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeStageProgram
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeTransition

/-!
# Helpers for Lemma 8.29: the main loop

Algorithm 6 makes transitions until the partition has one block. By Lemma 8.19 there are at most `κ` of them. The
program makes `κ` passes, and a pass does nothing when the last partition has one block.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

variable {Out : Type} (B : Subroutines Out)

/-- The list has only zeros. -/
def allZero (l : List ℕ) : Bool := decide ((l.filter fun k => !decide (k = 0)).length = 0)

theorem allZero_labels {n : ℕ} (P : Setoid (Fin n)) : allZero (labels P) = true ↔ P = ⊤ := by
  rw [← labels_all_zero, allZero, decide_eq_true_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff,
    List.all_eq_true]
  simp

/-- One pass of the main loop. -/
def stepL (x : TransIn) : List (List ℕ) :=
  if allZero (lastL x.2.2) then x.2.2 else x.2.2 ++ [nextL B (x.1, x.2.2, candL B x)]

/-- The partitions after `k` passes. -/
def loopL (c : Ctx) (β : List Bool) (k : ℕ) : List (List ℕ) :=
  (List.range k).foldl (fun pl _ => stepL B (c, β, pl)) [List.range c.n]

/-- The random numbers in the list of bits. -/
def outcome (c : Ctx) (β : List Bool) : Outcome c.graph := fun i r => ⟨numAt c β i r, numAt_lt c β i r⟩

section Semantics

variable (c : Ctx) (hc : c.Ok) (h0 : 0 < c.n) (β : List Bool)

theorem outcome_value {i r : ℕ} (hi : i < c.graph.κ₀) (hr : r < c.rounds) :
    (outcome c β).value i r = (numAt c β i r : ℝ) / 2 ^ (128 * c.κ) := by
  unfold Outcome.value
  rw [dite_eq_left ⟨hi, hr⟩]
  rfl

include hc in
/-- The candidates of the transition from `𝒫_i`. -/
theorem candL_eq {P : ℕ → Setoid (Fin c.n)} {i : ℕ} (hP : IsSequence c.graph P i) (hi : i < c.graph.κ₀) :
    candL B (c, β, (seq P i).map labels) =
      labels ((rules B c h0).candidates P i ((outcome c β).value i)) := by
  have h1 := (rounds_facts hc).2.1
  exact stagesL_eq B c hc h0 β hP (ω := (outcome c β).value i) (c.rounds / (64 * c.κ)) fun r hr =>
    outcome_value c β hi (by omega)

theorem seq_succ (P P' : ℕ → Setoid (Fin c.n)) (i : ℕ) (h : ∀ j, 1 ≤ j → j ≤ i → P' j = P j) :
    seq P' (i + 1) = seq P i ++ [P' (i + 1)] := by
  unfold seq
  rw [List.range_succ, List.map_append]
  congr 1
  refine List.map_congr_left fun j hj => h _ (by omega) ?_
  have := List.mem_range.mp hj
  omega

/-- The stored partitions are `𝒫_1, …, 𝒫_i`, and only the last one can have one block. -/
def IsLoopState (k : ℕ) (pl : List (List ℕ)) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ c.graph.κ₀ ∧ pl = (seq ((rules B c h0).partsOf (outcome c β) i) i).map labels ∧
    (∀ j, 1 ≤ j → j < i → (rules B c h0).partsOf (outcome c β) j j ≠ ⊤) ∧
    (i = k + 1 ∨ (rules B c h0).partsOf (outcome c β) i i = ⊤)

include hc in
/-- The index stays below `κ₀` as long as no partition has one block. -/
theorem index_le_of {i : ℕ} (h : ∀ j, 1 ≤ j → j < i → (rules B c h0).partsOf (outcome c β) j j ≠ ⊤) :
    i ≤ c.graph.κ₀ :=
  Lemma8_23.index_le hc.valid (rules_isValid B c hc h0) (outcome c β) fun j h1 h2 => by
    rw [Lemma8_23.partsOf_eq _ h1 h2.le]
    exact h j h1 h2

include hc in
theorem isSequence_of {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ c.graph.κ₀) :
    IsSequence c.graph ((rules B c h0).partsOf (outcome c β) i) i :=
  Lemma8_19_transitions.parts_isSequence _ h1 (h2.trans hc.valid.κ₀_le)

include hc in
/-- **The main loop.** -/
theorem loopL_spec (k : ℕ) : ∃ i, IsLoopState B c h0 β k (loopL B c β k) i := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, Lemma8_23.κ₀_pos hc.valid, ?_, fun j h1 h2 => by omega, .inl rfl⟩
    have h1 : (rules B c h0).partsOf (outcome c β) 1 1 = ⊥ := rfl
    change [List.range c.n] = [labels ((rules B c h0).partsOf (outcome c β) 1 1)]
    rw [h1, labels_bot]
  | succ k ih =>
    obtain ⟨i, h1, h2, h3, h4, h5⟩ := ih
    have hP := isSequence_of B c hc h0 β h1 h2
    have hs : loopL B c β (k + 1) = stepL B (c, β, loopL B c β k) := by
      unfold loopL
      rw [List.range_succ, List.foldl_append]
      rfl
    have hlast : lastL (loopL B c β k) = labels ((rules B c h0).partsOf (outcome c β) i i) := by
      rw [h3]
      exact last_seq c h1
    rw [hs, stepL]
    dsimp only
    rw [hlast]
    by_cases htop : (rules B c h0).partsOf (outcome c β) i i = ⊤
    · rw [ite_eq_left ((allZero_labels _).mpr htop)]
      exact ⟨i, h1, h2, h3, h4, .inr htop⟩
    · rw [ite_eq_right (mt (allZero_labels _).mp htop)]
      have h6 : ∀ j, 1 ≤ j → j < i + 1 → (rules B c h0).partsOf (outcome c β) j j ≠ ⊤ := fun j hj hji => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hji with h | rfl
        · exact h4 j hj h
        · exact htop
      have h7 := index_le_of B c hc h0 β h6
      refine ⟨i + 1, by omega, h7, ?_, h6, .inl ?_⟩
      · rw [seq_succ c ((rules B c h0).partsOf (outcome c β) i)
          ((rules B c h0).partsOf (outcome c β) (i + 1)) i fun j _ hj =>
          Lemma8_19_transitions.parts_succ_of_le _ h1 hj, List.map_append, ← h3]
        congr 1
        rw [h3, candL_eq B c hc h0 β hP (by omega), nextL_eq B c hc h0 hP htop]
        have h8 : (rules B c h0).partsOf (outcome c β) (i + 1) (i + 1) =
            (rules B c h0).next ((rules B c h0).partsOf (outcome c β) i) i ((outcome c β).value i) :=
          Lemma8_19_transitions.parts_succ_self _ h1
        rw [← h8]
        rfl
      · rcases h5 with h5 | h5
        · omega
        · exact absurd h5 htop

include hc in
/-- After `κ` passes the last partition has one block. -/
theorem loopL_top : ∃ i, 1 ≤ i ∧ i ≤ c.graph.κ₀ ∧
    loopL B c β c.κ = (seq ((rules B c h0).partsOf (outcome c β) i) i).map labels ∧
    (∀ j, 1 ≤ j → j < i → (rules B c h0).partsOf (outcome c β) j j ≠ ⊤) ∧
    (rules B c h0).partsOf (outcome c β) i i = ⊤ := by
  obtain ⟨i, h1, h2, h3, h4, h5⟩ := loopL_spec B c hc h0 β c.κ
  refine ⟨i, h1, h2, h3, h4, h5.resolve_left ?_⟩
  have : c.graph.κ₀ ≤ c.κ := hc.valid.κ₀_le
  omega

end Semantics

/-! ## The program -/

/-- The inputs on which one pass works. -/
def StepDom (x : TransIn) : Prop :=
  x.1.Ok ∧ x.2.1.length = 128 * x.1.rounds * x.1.κ ^ 2 ∧ ∃ (P : ℕ → Setoid (Fin x.1.n)) (i : ℕ),
    IsSequence x.1.graph P i ∧ (P i ≠ ⊤ → i < x.1.κ) ∧ x.2.2 = (seq P i).map labels

theorem budget_le {c : Ctx} (hc : c.Ok) : budget c ≤ c.rounds * budget c :=
  Nat.le_mul_of_pos_left _ (rounds_facts hc).1

theorem computes_stepL : Computes transLayout Layout.nat.list.list (stepL B) StepDom (fun x => x.1.κ)
    fun x => x.1.rounds * budget x.1 := by
  have hlen : ∀ x, StepDom x → 0 < x.2.2.length ∧ x.2.2.length ≤ x.1.κ := fun x hx => by
    obtain ⟨-, -, P, i, hP, -, h⟩ := hx
    rw [h, List.length_map, length_seq]
    exact ⟨hP.i_range.1, hP.i_range.2⟩
  have hb : ∀ x : TransIn, x.1.Ok → x.1.base ≤ x.1.rounds * budget x.1 := fun x hx =>
    (base_le_budget hx).trans (budget_le hx)
  have hlast : Computes transLayout Layout.nat.list (fun x => lastL x.2.2) StepDom (fun x => x.1.κ)
      fun x => x.1.rounds * budget x.1 := computes_lastL (snd (snd self)) hlen
  have hlast' : ∀ x, StepDom x → (lastL x.2.2).length = x.1.n := fun x hx => by
    obtain ⟨-, -, P, i, hP, -, h⟩ := hx
    rw [h, show lastL ((seq P i).map labels) = labels (P i) from last_seq x.1 hP.i_range.1, length_labels]
  have hzero : Computes transLayout .bool (fun x => allZero (lastL x.2.2)) StepDom (fun x => x.1.κ)
      fun x => x.1.rounds * budget x.1 :=
    eq (length (filter (c := fun p : TransIn × ℕ => !decide (p.2 = 0)) (u := fun _ => 0) 1 hlast
      (not (eq (snd self) (natConst 0))) fun x hx => by
        have h1 := hx.1.n_le_base
        have h2 := hb x hx.1
        rw [hlast' x hx]
        omega)) (natConst 0)
  have htrans : ∀ x, StepDom x ∧ allZero (lastL x.2.2) = false → TransDom x := fun x hx => by
    obtain ⟨⟨hc, hβ, P, i, hP, hi, h⟩, hz⟩ := hx
    refine ⟨hc, hβ, P, i, hP, hi fun htop => ?_, h⟩
    rw [h, show lastL ((seq P i).map labels) = labels (P i) from last_seq x.1 hP.i_range.1,
      (allZero_labels _).mpr htop] at hz
    exact absurd hz (by simp)
  have hnext : Computes transLayout Layout.nat.list (fun x => nextL B (x.1, x.2.2, candL B x)) TransDom
      (fun x => x.1.κ) fun x => x.1.rounds * budget x.1 :=
    app (F := fun x : TransIn => (x.1, x.2.2, candL B x)) 1 (computes_nextL B)
      (pair (fst self) (pair (snd (snd self)) (computes_candL B))) (fun x hx => by
        obtain ⟨hc, -, P, i, hP, -, h⟩ := hx
        have h0 : 0 < x.1.n := by have := hc.two_le; omega
        have h1 := stagesL_eq B x.1 hc h0 x.2.1 hP
          (ω := fun r => (numAt x.1 x.2.1 i r : ℝ) / 2 ^ (128 * x.1.κ)) (x.1.rounds / (64 * x.1.κ))
          fun _ _ => rfl
        rw [← h] at h1
        exact ⟨hc, P, i, _, hP, h, h1⟩) (fun _ _ => le_mul_succ _ le_rfl) fun x hx => by
          have := budget_le hx.1
          dsimp only
          omega
  refine ite hzero (congr (snd (snd self)) (fun _ h => h.1) fun _ _ => rfl)
    (append 2 (snd (snd self)) (single (congr hnext htrans fun _ _ => rfl)) fun x hx => ?_)
  have h1 := (hlen x hx.1).2
  have h2 := hx.1.1.κ_le_base
  have h3 := hb x hx.1.1
  simp only [List.length_cons, List.length_nil]
  omega

/-- The inputs of Algorithm 6. -/
def TreeDom (x : Ctx × List Bool) : Prop := x.1.Ok ∧ x.2.length = 128 * x.1.rounds * x.1.κ ^ 2

theorem computes_loop : Computes (Ctx.layout.prod Layout.bool.list) Layout.nat.list.list
    (fun x : Ctx × List Bool => loopL B x.1 x.2 x.1.κ) TreeDom (fun x => x.1.κ)
    fun x => x.1.κ * (x.1.rounds * budget x.1) := by
  have hb : ∀ x : Ctx × List Bool, TreeDom x → x.1.base ≤ x.1.κ * (x.1.rounds * budget x.1) ∧
      0 < x.1.rounds * budget x.1 := fun x hx => by
    have h1 := hx.1.κ_ge
    have h2 := (base_le_budget hx.1).trans (budget_le hx.1)
    exact ⟨h2.trans (Nat.le_mul_of_pos_left _ (by omega)), Nat.mul_pos (rounds_facts hx.1).1 (budget_pos hx.1)⟩
  have hn : ∀ x : Ctx × List Bool, TreeDom x → x.1.n ≤ 1 * (x.1.κ * (x.1.rounds * budget x.1) + 1) :=
    fun x hx => by
      have h1 := hx.1.n_le_base
      have h2 := (hb x hx).1
      omega
  refine fold (S := Layout.nat.list.list) (B := .nat) (l := fun x : Ctx × List Bool => List.range x.1.κ)
    (i := fun x => [List.range x.1.n]) (f := fun p => stepL B (p.1.1, p.1.2, p.2.1))
    (d := fun p => StepDom (p.1.1, p.1.2, p.2.1)) (u := fun x => x.1.rounds * budget x.1) 2
    (range 1 (ctx_κ (fst self)) fun x hx => by
      have h1 := hx.1.κ_le_base
      have h2 := (hb x hx).1
      omega) (single (range 1 (ctx_n (fst self)) hn)) ?_ ?_ fun x hx => ?_
  · exact app (F := fun p : (Ctx × List Bool) × List (List ℕ) × ℕ => (p.1.1, p.1.2, p.2.1)) 1
      (computes_stepL B) (pair (fst (fst self)) (pair (snd (fst self)) (fst (snd self)))) (fun _ h => h)
      (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl
  · intro x hx l₁ y l₂ hl
    obtain ⟨rfl, hy⟩ := range_split hl
    have h0 : 0 < x.1.n := by have := hx.1.two_le; omega
    obtain ⟨i, h1, h2, h3, h4, h5⟩ := loopL_spec B x.1 hx.1 h0 x.2 y
    refine ⟨hx.1, hx.2, (rules B x.1 h0).partsOf (outcome x.1 x.2) i, i,
      isSequence_of B x.1 hx.1 h0 x.2 h1 h2, fun htop => ?_, h3⟩
    have h6 := h5.resolve_right htop
    have h7 : i + 1 ≤ x.1.graph.κ₀ := index_le_of B x.1 hx.1 h0 x.2 fun j hj hji => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hji with h | rfl
      · exact h4 j hj h
      · exact htop
    have h8 : x.1.graph.κ₀ ≤ x.1.κ := hx.1.valid.κ₀_le
    dsimp only
    omega
  · have h1 := (hb x hx).2
    have h2 := Nat.le_mul_of_pos_right x.1.κ h1
    rw [List.length_range, Nat.mul_add]
    omega

end TreeProgram

end MinCostFlowRandomizedNearLinear
