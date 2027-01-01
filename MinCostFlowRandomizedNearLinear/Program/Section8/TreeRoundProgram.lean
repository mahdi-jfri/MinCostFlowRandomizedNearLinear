module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeRows

/-!
# Helpers for Lemma 8.29: the program for one round
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-- The input of a round: the graph, the partitions, the random number, and the state. -/
abbrev RoundIn : Type := Ctx × List (List ℕ) × ℕ × List ℕ × List ℕ × ℕ

/-- How the state of a stage is stored. -/
def stLayout : Layout (List ℕ × List ℕ × ℕ) := Layout.nat.list.prod (Layout.nat.list.prod .nat)

/-- How the input of a round is stored. -/
def roundLayout : Layout RoundIn := Ctx.layout.prod (Layout.nat.list.list.prod (Layout.nat.prod stLayout))

/-- The state `st` is the stored form of a state of a stage. The names are vertices. -/
def IsState (c : Ctx) (st : List ℕ × List ℕ × ℕ) (s : StageState (Fin c.n)) : Prop :=
  st = stCode s ∧ (∀ v, s.name v < c.n) ∧ s.bit < c.κ

/-- The inputs on which the program for a round works. -/
def RoundDom (x : RoundIn) : Prop :=
  x.1.Ok ∧ x.2.2.1 < 2 ^ (128 * x.1.κ) ∧ ∃ (P : ℕ → Setoid (Fin x.1.n)) (i : ℕ) (s : StageState (Fin x.1.n)),
    IsSequence x.1.graph P i ∧ x.2.1 = (seq P i).map labels ∧ IsState x.1 x.2.2.2 s

section Round

variable {Out : Type} (B : Subroutines Out)

/-- The degrees. -/
def degreesOf (x : RoundIn) : List ℕ := degrees x.1 (x.2.1.getD (x.2.1.length - 1) [])

/-- The input of the split. -/
def splitOf (x : RoundIn) : SplitIn :=
  (x.1, x.2.1, x.2.2.2.1, 512 * x.1.rounds,
    halfWeights x.1.n (degreesOf x) (sideList x.2.2.2.2.1 x.2.2.2.2.2) true,
    halfWeights x.1.n (degreesOf x) (sideList x.2.2.2.2.1 x.2.2.2.2.2) false)

/-- What is known about the parts of a round. -/
theorem RoundDom.facts {x : RoundIn} (h : RoundDom x) :
    ∃ (P : ℕ → Setoid (Fin x.1.n)) (i : ℕ) (s : StageState (Fin x.1.n)), IsSequence x.1.graph P i ∧
      x.2.1 = (seq P i).map labels ∧ IsState x.1 x.2.2.2 s ∧ degreesOf x = degrees x.1 (labels (P i)) ∧
      sideList x.2.2.2.2.1 x.2.2.2.2.2 = List.ofFn (TreeRules.side s) ∧
      splitOf x = code x.1 (roundData x.1.graph P i s.cand (TreeRules.side s)) := by
  obtain ⟨hc, -, P, i, s, hP, hpl, hst, hn, hb⟩ := h
  have h1 : degreesOf x = degrees x.1 (labels (P i)) := by
    unfold degreesOf
    rw [hpl, last_seq x.1 hP.i_range.1]
  have h2 : sideList x.2.2.2.2.1 x.2.2.2.2.2 = List.ofFn (TreeRules.side s) := by
    rw [hst]
    exact sideList_eq x.1 s
  refine ⟨P, i, s, hP, hpl, ⟨hst, hn, hb⟩, h1, h2, ?_⟩
  unfold splitOf
  rw [h1, h2, code_round x.1 s, hpl, hst]
  rfl

theorem base_le_budget {c : Ctx} (hc : c.Ok) : c.base ≤ budget c :=
  Nat.le_mul_of_pos_right _ (Lemma8_17.Q₀_pos hc.valid)

theorem toBudget {X Y : Type*} {A : Layout X} {C : Layout Y} {F : X → Y} {dom : X → Prop} {size : X → ℕ}
    {c : X → Ctx} (h : Computes A C F dom size fun x => (c x).base) (hd : ∀ x, dom x → (c x).Ok) :
    Computes A C F dom size fun x => budget (c x) :=
  mono 1 h fun x hx => by have := base_le_budget (hd x hx); omega

theorem name_lt_pow {x : RoundIn} (h : RoundDom x) : ∀ k ∈ x.2.2.2.2.1, k < x.1.n := by
  obtain ⟨-, -, P, i, s, -, -, hst, hn, -⟩ := h
  rw [hst]
  intro k hk
  obtain ⟨v, rfl⟩ := (List.mem_ofFn' _ _).mp hk
  exact hn v

theorem state_lengths {x : RoundIn} (h : RoundDom x) : x.2.2.2.1.length = x.1.n ∧
    x.2.2.2.2.1.length = x.1.n ∧ x.2.2.2.2.2 < x.1.κ ∧ ∀ k ∈ x.2.2.2.1, k < x.1.n := by
  obtain ⟨-, -, P, i, s, -, -, hst, hn, hb⟩ := h
  rw [hst]
  refine ⟨length_labels _, by simp [stCode], hb, fun k hk => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hk
  have hv' : v < x.1.n := by
    have := length_labels s.cand
    simp only [stCode] at hv
    omega
  have := labels_lt s.cand ⟨v, hv'⟩
  simp only [stCode] at hv ⊢
  simpa [List.getD_eq_getElem?_getD, hv] using this

theorem computes_degreesOf : Computes roundLayout Layout.nat.list degreesOf RoundDom (fun x => x.1.κ)
    fun x => x.1.base := by
  have h1 : ∀ x, RoundDom x → x.2.1.length - 1 < x.2.1.length := fun x hx => by
    obtain ⟨P, i, s, hP, h, -⟩ := hx.facts
    have := hP.i_range.1
    rw [h, List.length_map, length_seq]
    omega
  have hlen : Computes roundLayout .nat (fun x : RoundIn => x.2.1.length - 1) RoundDom (fun x => x.1.κ)
      fun x => x.1.base :=
    sub 1 (length (fst (snd self))) (natConst 1) (fun x hx => by
      obtain ⟨P, i, s, hP, h, -⟩ := hx.facts
      have := hP.i_range.2
      change i ≤ x.1.κ at this
      rw [h, List.length_map, length_seq]
      exact Nat.size_le.1 ((Arith.size_le_self _).trans (by omega))) fun x _ => Nat.one_lt_two_pow (by omega)
  refine app (F := fun x : RoundIn => (x.1, x.2.1.getD (x.2.1.length - 1) [])) 1 computes_degrees
    (pair (fst self) (get [] (fst (snd self)) hlen h1)) (fun x hx => ⟨hx.1, ?_⟩) (fun _ _ => le_mul_succ _ le_rfl)
    fun _ _ => le_mul_succ _ le_rfl
  obtain ⟨P, i, s, hP, h, -⟩ := hx.facts
  dsimp only
  rw [h, last_seq x.1 hP.i_range.1, length_labels]

theorem computes_sideOf : Computes roundLayout Layout.bool.list
    (fun x : RoundIn => sideList x.2.2.2.2.1 x.2.2.2.2.2) RoundDom (fun x => x.1.κ) fun x => x.1.base :=
  app (F := fun x : RoundIn => (x.1, x.2.2.2.2.1, x.2.2.2.2.2)) 1 computes_side
    (pair (fst self) (snd (snd (snd (snd self))))) (fun x hx =>
      ⟨hx.1, (state_lengths hx).2.1, fun k hk => (name_lt_pow hx k hk).trans (hx.1.lt_pow (by omega)),
        (state_lengths hx).2.2.1⟩) (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl

theorem computes_splitOf : Computes roundLayout splitLayout splitOf RoundDom (fun x => x.1.κ)
    fun x => x.1.base := by
  have hhalf : ∀ b, Computes roundLayout Layout.nat.list
      (fun x => halfWeights x.1.n (degreesOf x) (sideList x.2.2.2.2.1 x.2.2.2.2.2) b) RoundDom
      (fun x => x.1.κ) fun x => x.1.base := fun b =>
    app (F := fun x : RoundIn => (x.1, degreesOf x, sideList x.2.2.2.2.1 x.2.2.2.2.2)) 1 (computes_half b)
      (pair (fst self) (pair computes_degreesOf computes_sideOf))
      (fun x hx => ⟨hx.1, length_degrees _ _, by
        dsimp only
        rw [sideList, List.length_map]
        exact (state_lengths hx).2.1⟩) (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl
  have hτ : Computes roundLayout .nat (fun x : RoundIn => 512 * x.1.rounds) RoundDom (fun x => x.1.κ)
      fun x => x.1.base := by
    refine congr (shl 128 (ctx_rounds (fst self)) (natConst 9) (fun x hx => ?_) fun x _ => by omega)
      (fun _ h => h) fun x _ => Nat.mul_comm 512 _
    refine small_of_lt 128 128 le_rfl (lt_of_le_of_lt ?_ hx.1.scale_lt)
    rw [scale_formula, Nat.mul_right_comm]
    have := hx.1.κ_ge
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (Nat.two_pow_pos _))
  exact pair (fst self) (pair (fst (snd self)) (pair (fst (snd (snd (snd self)))) (pair hτ
    (pair (hhalf true) (hhalf false)))))

/-- The low vertices of a round. -/
def lowOf (x : RoundIn) : List Bool := B.low (B.split (splitOf x))

/-- The matrix of a round. -/
def matrixOf (x : RoundIn) : List (List (ℕ × ℕ)) :=
  B.pair (x.1, x.2.1, x.2.2.2.1, sideList x.2.2.2.2.1 x.2.2.2.2.2, B.split (splitOf x))

theorem low_length {x : RoundIn} (h : RoundDom x) : x.1.n ≤ (lowOf B x).length := by
  obtain ⟨P, i, s, hP, -, -, -, -, h1⟩ := h.facts
  rw [lowOf, h1]
  exact (low_iff B x.1 h.1 (Lemma8_17.roundData_isValid hP s.cand (TreeRules.side s))).1

theorem computes_flow : Computes roundLayout B.outLayout (fun x => B.split (splitOf x)) RoundDom
    (fun x => x.1.κ) fun x => budget x.1 :=
  app 1 B.computes_split (toBudget computes_splitOf fun _ h => h.1) (fun x hx => by
    obtain ⟨P, i, s, hP, -, -, -, -, h1⟩ := hx.facts
    rw [h1]
    exact code_dom x.1 hx.1 (Lemma8_17.roundData_isValid hP s.cand (TreeRules.side s)))
    (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl

theorem computes_lowOf : Computes roundLayout Layout.bool.list (lowOf B) RoundDom (fun x => x.1.κ)
    fun x => budget x.1 :=
  app (F := fun x => B.split (splitOf x)) (G := B.low) 0 B.computes_low (computes_flow B) (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

theorem computes_matrixOf : Computes roundLayout (Layout.nat.prod .nat).list.list (matrixOf B) RoundDom
    (fun x => x.1.κ) fun x => budget x.1 := by
  refine app (F := fun x : RoundIn => (x.1, x.2.1, x.2.2.2.1, sideList x.2.2.2.2.1 x.2.2.2.2.2,
    B.split (splitOf x))) 1 B.computes_pair (pair (fst self) (pair (fst (snd self)) (pair
      (fst (snd (snd (snd self)))) (pair (toBudget computes_sideOf fun _ h => h.1) (computes_flow B)))))
    (fun x hx => ?_) (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl
  obtain ⟨P, i, s, hP, h1, h2, h3, h4, h5⟩ := hx.facts
  have hi := hP.i_range.1
  obtain ⟨g1, g2⟩ := flowOf_spec B x.1 hx.1 (Lemma8_17.roundData_isValid hP s.cand (TreeRules.side s))
  refine ⟨hx.1, seq P i, s.cand, h1, by rw [h2.1]; rfl, ?_, ?_,
    flowOf B x.1 (roundData x.1.graph P i s.cand (TreeRules.side s)), ?_, ?_⟩
  · rw [length_seq]
    exact ⟨by rw [partAt_seq _ le_rfl hi, hP.bot], hP.i_range⟩
  · dsimp only
    rw [h4, List.length_ofFn]
  · dsimp only
    rw [h4, trim_roundData x.1 hi]
    exact g1
  · dsimp only
    rw [h4, h5, trim_roundData x.1 hi]
    exact g2

theorem computes_round : Computes roundLayout stLayout (fun x => roundL B x.1 x.2.1 x.2.2.1 x.2.2.2) RoundDom
    (fun x => x.1.κ) fun x => budget x.1 := by
  have hB : ∀ x : RoundIn, RoundDom x → x.1.base ≤ 1 * (budget x.1 + 1) := fun x hx => by
    have := base_le_budget hx.1
    omega
  have h1 := app (F := fun x : RoundIn => (x.1, x.2.2.2.1, lowOf B x)) 1 computes_newCand
    (pair (fst self) (pair (fst (snd (snd (snd self)))) (computes_lowOf B)))
    (fun x hx => ⟨hx.1, (state_lengths hx).1, (state_lengths hx).2.2.2, low_length B hx⟩)
    (fun _ _ => le_mul_succ _ le_rfl) hB
  have h2 := app (F := fun x : RoundIn => ((x.1, x.2.2.1, degreesOf x, sideList x.2.2.2.2.1 x.2.2.2.2.2,
      lowOf B x, matrixOf B x, x.2.2.2.2.1) : NamesIn)) 1 (computes_newNames B.C)
    (pair (fst self) (pair (fst (snd (snd self))) (pair (toBudget computes_degreesOf fun _ h => h.1)
      (pair (toBudget computes_sideOf fun _ h => h.1) (pair (computes_lowOf B) (pair (computes_matrixOf B)
        (fst (snd (snd (snd (snd self))))))))))) (fun x hx => ?_) (fun _ _ => le_mul_succ _ le_rfl) hB
  · have h3 := app (A := roundLayout) (F := fun x : RoundIn => (x.1, x.2.2.1, x.2.2.2.2.2)) 1 computes_newBit
      (pair (fst self) (pair (fst (snd (snd self))) (snd (snd (snd (snd (snd self)))))))
      (fun x hx => ⟨hx.1, hx.2.1, (state_lengths hx).2.2.1⟩) (fun _ _ => le_mul_succ _ le_rfl) hB
    exact pair h1 (pair h2 h3)
  · obtain ⟨P, i, s, hP, g1, g2, g3, g4, g5⟩ := hx.facts
    have hrows : matrixOf B x = rowsOf B x.1 P i s.cand (TreeRules.side s) := by
      rw [matrixOf, g5, g4, g1, g2.1]
      rfl
    obtain ⟨-, r1, r2, r3⟩ := rowsOf_spec B x.1 hx.1 hP s.cand (TreeRules.side s)
    rw [← hrows] at r1 r2 r3
    refine ⟨hx.1, hx.2.1, length_degrees _ _, fun k hk => ?_, ?_, low_length B hx, r1, fun row hrow =>
      ⟨fun a ha => ((r2 row hrow).2 a ha).1, sum_row_lt B x.1 hx.1 hP _ _ row (hrows ▸ hrow)⟩, r3,
      (state_lengths hx).2.1⟩
    · dsimp only at hk ⊢
      rw [g3] at hk
      obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hk
      have hv' : v < x.1.n := by rwa [length_degrees] at hv
      have := degrees_getD x.1 (P i) ⟨v, hv'⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some] at this
      rw [this]
      exact crossing_lt x.1 hx.1 _ _
    · dsimp only
      rw [g4, List.length_ofFn]

end Round

end TreeProgram

end MinCostFlowRandomizedNearLinear
