module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_19_transitions.Parts
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeStage

/-!
# Helpers for Lemma 8.29: the last split and the next partition
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

variable {Out : Type} (B : Subroutines Out)

/-- The last list. -/
def lastL (pl : List (List ℕ)) : List ℕ := pl.getD (pl.length - 1) []

/-- The input of the last split. -/
def lastSplitOf (x : Ctx × List (List ℕ) × List ℕ) : SplitIn :=
  (x.1, x.2.1, x.2.2, 16, (degrees x.1 x.2.2).map fun d => d * 2 ^ 4, degrees x.1 (lastL x.2.1))

/-- The low vertices of the last split. -/
def lastLow (x : Ctx × List (List ℕ) × List ℕ) : List Bool := B.low (B.split (lastSplitOf x))

/-- The next partition: the high vertices of every candidate, and the low vertices of every block. -/
def nextOf (n : ℕ) (last cand : List ℕ) (low : List Bool) : List ℕ :=
  canon ((List.range n).map fun v =>
    if low.getD v false then last.getD v 0 + last.getD v 0 else cand.getD v 0 + cand.getD v 0 + 1)

/-- The next partition, from the partitions and the candidates before the last split. -/
def nextL (x : Ctx × List (List ℕ) × List ℕ) : List ℕ :=
  nextOf x.1.n (lastL x.2.1) x.2.2 (lastLow B x)

section Semantics

variable (c : Ctx) (hc : c.Ok) (h0 : 0 < c.n) {P : ℕ → Setoid (Fin c.n)} {i : ℕ}
  (hP : IsSequence c.graph P i)

include hP in
theorem lastSplitOf_eq (cand : Setoid (Fin c.n)) : lastSplitOf (c, (seq P i).map labels, labels cand) =
    code c (lastData c.graph P i cand) := by
  have h1 : ((degrees c (labels cand)).map fun d => d * 2 ^ 4) =
      List.ofFn (lastData c.graph P i cand).νL := by
    rw [degrees, List.map_map]
    refine (ofFn_eq_range_map _ _ fun v => ?_).symm
    rw [Function.comp_apply, weightAt_crossPairs]
    exact Nat.mul_comm _ _
  have h2 : degrees c (labels (P i)) = List.ofFn (lastData c.graph P i cand).νR :=
    (ofFn_eq_range_map _ _ fun v => (weightAt_crossPairs c (P i) v).symm).symm
  unfold lastSplitOf lastL
  dsimp only
  rw [last_seq c hP.i_range.1, h1, h2]
  rfl

include hc hP in
theorem lastLow_spec (cand : Setoid (Fin c.n)) :
    c.n ≤ (lastLow B (c, (seq P i).map labels, labels cand)).length ∧ ∀ v : Fin c.n,
      (flowOf B c (lastData c.graph P i cand)).low {v} ↔
        (lastLow B (c, (seq P i).map labels, labels cand)).getD v false = true := by
  rw [lastLow, lastSplitOf_eq c hP]
  exact low_iff B c hc (Lemma8_19_transitions.lastData_isValid hc.valid hP cand)

include hc hP in
/-- **The next partition.** -/
theorem nextL_eq (htop : P i ≠ ⊤) (ω : ℕ → ℝ) :
    nextL B (c, (seq P i).map labels, labels ((rules B c h0).candidates P i ω)) =
      labels ((rules B c h0).next P i ω) := by
  obtain ⟨-, hlow⟩ := lastLow_spec B c hc hP ((rules B c h0).candidates P i ω)
  unfold nextL
  dsimp only
  generalize lastLow B (c, (seq P i).map labels, labels ((rules B c h0).candidates P i ω)) = low at hlow ⊢
  refine canon_eq _ _ fun v u => ?_
  rw [Lemma8_19_transitions.next_isNextPartition htop ω v u]
  change _ ↔ (¬(flowOf B c (lastData c.graph P i ((rules B c h0).candidates P i ω))).low {v} ∧
    ¬(flowOf B c (lastData c.graph P i ((rules B c h0).candidates P i ω))).low {u} ∧ _) ∨
    ((flowOf B c (lastData c.graph P i ((rules B c h0).candidates P i ω))).low {v} ∧
    (flowOf B c (lastData c.graph P i ((rules B c h0).candidates P i ω))).low {u} ∧ _)
  have hlast : lastL ((seq P i).map labels) = labels (P i) := last_seq c hP.i_range.1
  rw [hlast, hlow, hlow, ← labels_eq_iff, ← labels_eq_iff]
  cases low.getD v false <;> cases low.getD u false <;> simp <;> omega

end Semantics

/-! ## The program -/

/-- The inputs on which the program for the next partition works. -/
def NextDom (x : Ctx × List (List ℕ) × List ℕ) : Prop :=
  x.1.Ok ∧ ∃ (P : ℕ → Setoid (Fin x.1.n)) (i : ℕ) (cand : Setoid (Fin x.1.n)),
    IsSequence x.1.graph P i ∧ x.2.1 = (seq P i).map labels ∧ x.2.2 = labels cand

/-- How the input is stored. -/
def nextLayout : Layout (Ctx × List (List ℕ) × List ℕ) :=
  Ctx.layout.prod (Layout.nat.list.list.prod Layout.nat.list)

theorem mem_labels_lt {n : ℕ} (P : Setoid (Fin n)) : ∀ k ∈ labels P, k < n := fun k hk => by
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hk
  have hv' : v < n := by rwa [length_labels] at hv
  have := labels_lt P ⟨v, hv'⟩
  simpa [List.getD_eq_getElem?_getD, hv] using this

theorem NextDom.last {x : Ctx × List (List ℕ) × List ℕ} (h : NextDom x) : x.2.1.length - 1 < x.2.1.length ∧
    x.2.1.length ≤ x.1.κ ∧ (lastL x.2.1).length = x.1.n ∧ (∀ k ∈ lastL x.2.1, k < x.1.n) ∧
    x.2.2.length = x.1.n ∧ (∀ k ∈ x.2.2, k < x.1.n) := by
  obtain ⟨-, P, i, cand, hP, h1, h2⟩ := h
  have hi := hP.i_range.1
  have hi' : i ≤ x.1.κ := hP.i_range.2
  have hl : x.2.1.length = i := by rw [h1, List.length_map, length_seq]
  have h3 : lastL x.2.1 = labels (P i) := by rw [h1]; exact last_seq x.1 hi
  rw [h3, h2]
  exact ⟨by omega, by omega, length_labels _, mem_labels_lt _, length_labels _, mem_labels_lt _⟩

theorem computes_lastL {X : Type*} {A : Layout X} {dom : X → Prop} {size T : X → ℕ}
    {pl : X → List (List ℕ)} (h : Computes A Layout.nat.list.list pl dom size T)
    (h1 : ∀ x, dom x → 0 < (pl x).length ∧ (pl x).length ≤ size x) :
    Computes A Layout.nat.list (fun x => lastL (pl x)) dom size T :=
  get [] h (sub 1 (length h) (natConst 1)
    (fun x hx => Nat.size_le.1 ((Arith.size_le_self _).trans (by have := h1 x hx; omega)))
    fun x _ => Nat.one_lt_two_pow (by omega)) fun x hx => by have := h1 x hx; omega

theorem computes_nextOf : Computes (Ctx.layout.prod (Layout.nat.list.prod (Layout.nat.list.prod
    Layout.bool.list))) Layout.nat.list
    (fun x : Ctx × List ℕ × List ℕ × List Bool => nextOf x.1.n x.2.1 x.2.2.1 x.2.2.2)
    (fun x => x.1.Ok ∧ (x.2.1.length = x.1.n ∧ ∀ k ∈ x.2.1, k < x.1.n) ∧
      (x.2.2.1.length = x.1.n ∧ ∀ k ∈ x.2.2.1, k < x.1.n) ∧ x.1.n ≤ x.2.2.2.length)
    (fun x => x.1.κ) fun x => x.1.base := by
  have hs : ∀ x : Ctx × List ℕ × List ℕ × List Bool, x.1.Ok → Nat.size x.1.n ≤ x.1.κ := fun x hx =>
    hx.size_bits (by omega)
  let L := (Ctx.layout.prod (Layout.nat.list.prod (Layout.nat.list.prod Layout.bool.list))).prod .nat
  let dom : (Ctx × List ℕ × List ℕ × List Bool) × ℕ → Prop := fun p =>
    (p.1.1.Ok ∧ (p.1.2.1.length = p.1.1.n ∧ ∀ k ∈ p.1.2.1, k < p.1.1.n) ∧
      (p.1.2.2.1.length = p.1.1.n ∧ ∀ k ∈ p.1.2.2.1, k < p.1.1.n) ∧ p.1.1.n ≤ p.1.2.2.2.length) ∧
      p.2 ∈ List.range p.1.1.n
  have h1 : Computes L .nat (fun p => p.1.2.1.getD p.2 0) dom (fun p => p.1.1.κ) fun _ => 0 :=
    get 0 (fst (snd (fst self))) (snd self) fun p hp => by
      rw [hp.1.2.1.1]; exact List.mem_range.mp hp.2
  have h2 : Computes L .nat (fun p => p.1.2.2.1.getD p.2 0) dom (fun p => p.1.1.κ) fun _ => 0 :=
    get 0 (fst (snd (snd (fst self)))) (snd self) fun p hp => by
      rw [hp.1.2.2.1.1]; exact List.mem_range.mp hp.2
  have h3 : Computes L .bool (fun p => p.1.2.2.2.getD p.2 false) dom (fun p => p.1.1.κ) fun _ => 0 :=
    get false (snd (snd (snd (fst self)))) (snd self) fun p hp =>
      (List.mem_range.mp hp.2).trans_le hp.1.2.2.2
  have hb : ∀ p, dom p → ∀ a, a ≤ 2 * p.1.1.n → a < 2 ^ (1 * (p.1.1.κ + 1)) := fun p hp a ha =>
    small_of_lt 1 1 le_rfl (by rw [Nat.one_mul]; exact hp.1.1.lt_pow (by omega))
  have hn : ∀ p, dom p → 0 < p.1.1.n := fun p hp => by have := hp.1.1.two_le; omega
  have b1 : ∀ p, dom p → p.1.2.1.getD p.2 0 < p.1.1.n := fun p hp => getD_lt (hn p hp) hp.1.2.1.2 _
  have b2 : ∀ p, dom p → p.1.2.2.1.getD p.2 0 < p.1.1.n := fun p hp => getD_lt (hn p hp) hp.1.2.2.1.2 _
  have hkey : Computes L .nat (fun p => if p.1.2.2.2.getD p.2 false then
      p.1.2.1.getD p.2 0 + p.1.2.1.getD p.2 0 else p.1.2.2.1.getD p.2 0 + p.1.2.2.1.getD p.2 0 + 1) dom
      (fun p => p.1.1.κ) fun _ => 0 :=
    ite' h3 (add 1 h1 h1 (fun p hp => hb p hp _ (by have := b1 p hp; omega))
        fun p hp => hb p hp _ (by have := b1 p hp; omega))
      (add 1 (add 1 h2 h2 (fun p hp => hb p hp _ (by have := b2 p hp; omega))
        fun p hp => hb p hp _ (by have := b2 p hp; omega)) (natConst 1)
        (fun p hp => hb p hp _ (by have := b2 p hp; omega)) fun p hp => hb p hp _ (by have := hn p hp; omega))
  have hr : Computes (Ctx.layout.prod (Layout.nat.list.prod (Layout.nat.list.prod Layout.bool.list)))
      Layout.nat.list (fun x : Ctx × List ℕ × List ℕ × List Bool => List.range x.1.n)
      (fun x => x.1.Ok ∧ (x.2.1.length = x.1.n ∧ ∀ k ∈ x.2.1, k < x.1.n) ∧
        (x.2.2.1.length = x.1.n ∧ ∀ k ∈ x.2.2.1, k < x.1.n) ∧ x.1.n ≤ x.2.2.2.length)
      (fun x => x.1.κ) fun x => x.1.base :=
    range 1 (ctx_n (fst self)) fun x hx => by have := hx.1.n_le_base; omega
  refine computes_canon 2 (map' (u := fun _ => 0) 1 hr hkey fun x hx => ?_)
    (fun x hx => ?_) fun x hx => ?_
  · have := hx.1.n_le_base
    rw [List.length_range]
    omega
  · have := hs x hx.1
    simp only [List.length_map, List.length_range]
    omega
  · have := hs x hx.1
    simp only [List.length_map, List.length_range]
    exact hx.1.n_mul 1 (by omega)

theorem computes_lastSplitOf : Computes nextLayout splitLayout lastSplitOf NextDom (fun x => x.1.κ)
    fun x => x.1.base := by
  have hdeg : Computes nextLayout Layout.nat.list (fun x => degrees x.1 x.2.2) NextDom (fun x => x.1.κ)
      fun x => x.1.base :=
    app (F := fun x : Ctx × List (List ℕ) × List ℕ => (x.1, x.2.2)) 1 computes_degrees
      (pair (fst self) (snd (snd self))) (fun x hx => ⟨hx.1, hx.last.2.2.2.2.1⟩)
      (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl
  have hd : Computes nextLayout Layout.nat.list (fun x => degrees x.1 (lastL x.2.1)) NextDom
      (fun x => x.1.κ) fun x => x.1.base :=
    app (F := fun x : Ctx × List (List ℕ) × List ℕ => (x.1, lastL x.2.1)) 1 computes_degrees
      (pair (fst self) (computes_lastL (fst (snd self)) fun x hx => by
        have := hx.last.1
        exact ⟨by omega, hx.last.2.1⟩)) (fun x hx => ⟨hx.1, hx.last.2.2.1⟩)
      (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl
  have hmul : Computes nextLayout Layout.nat.list (fun x => (degrees x.1 x.2.2).map fun d => d * 2 ^ 4)
      NextDom (fun x => x.1.κ) fun x => x.1.base := by
    refine map' (f := fun p : (Ctx × List (List ℕ) × List ℕ) × ℕ => p.2 * 2 ^ 4) (u := fun _ => 0) 1 hdeg
      (shl 4 (snd self) (natConst 4) (fun p hp => ?_) fun p _ => by omega) fun x hx => ?_
    · obtain ⟨⟨hc, P, i, cand, hP, h1, h2⟩, hmem⟩ := hp
      rw [h2] at hmem
      obtain ⟨v, hv, h3⟩ := List.getElem_of_mem hmem
      have hv' : v < p.1.1.n := by rwa [length_degrees] at hv
      have h4 := degrees_getD p.1.1 cand ⟨v, hv'⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some, h3] at h4
      rw [h4]
      exact small_of_lt 1 4 (by norm_num) (by rw [Nat.one_mul]; exact crossing_lt p.1.1 hc _ _)
    · have := hx.1.n_le_base
      rw [length_degrees]
      omega
  exact pair (fst self) (pair (fst (snd self)) (pair (snd (snd self)) (pair (natConst 16) (pair hmul hd))))

theorem computes_nextL : Computes nextLayout Layout.nat.list (nextL B) NextDom (fun x => x.1.κ)
    fun x => budget x.1 := by
  have hflow : Computes nextLayout B.outLayout (fun x => B.split (lastSplitOf x)) NextDom (fun x => x.1.κ)
      fun x => budget x.1 :=
    app 1 B.computes_split (toBudget computes_lastSplitOf fun _ h => h.1) (fun x hx => by
      obtain ⟨hc, P, i, cand, hP, h1, h2⟩ := hx
      have h3 : lastSplitOf x = code x.1 (lastData x.1.graph P i cand) := by
        rw [← lastSplitOf_eq x.1 hP, ← h1, ← h2]
      rw [h3]
      exact code_dom x.1 hc (Lemma8_19_transitions.lastData_isValid hc.valid hP cand))
      (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl
  have hlow : Computes nextLayout Layout.bool.list (lastLow B) NextDom (fun x => x.1.κ)
      fun x => budget x.1 :=
    app (F := fun x => B.split (lastSplitOf x)) (G := B.low) 0 B.computes_low hflow (fun _ _ => trivial)
      (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  refine app (F := fun x : Ctx × List (List ℕ) × List ℕ => (x.1, lastL x.2.1, x.2.2, lastLow B x)) 1
    computes_nextOf (pair (fst self) (pair (computes_lastL (fst (snd self)) fun x hx => by
        have := hx.last.1
        exact ⟨by omega, hx.last.2.1⟩) (pair (snd (snd self)) hlow)))
    (fun x hx => ⟨hx.1, ⟨hx.last.2.2.1, hx.last.2.2.2.1⟩, hx.last.2.2.2.2, ?_⟩)
    (fun _ _ => le_mul_succ _ le_rfl) fun x hx => ?_
  · obtain ⟨hc, P, i, cand, hP, h1, h2⟩ := hx
    have := (lastLow_spec B x.1 hc hP cand).1
    rw [← h1, ← h2] at this
    exact this
  · have := base_le_budget hx.1
    dsimp only
    omega

end TreeProgram

end MinCostFlowRandomizedNearLinear
