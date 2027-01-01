module

public import MinCostFlowRandomizedNearLinear.Paper.Notation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Eliminating the nodes of a flow one by one

The elimination in the proof of Lemma 8.15. A state is a multiset of records `(x, x', α)`, each meaning
that an amount `α > 0` goes from `x` to `x'`. `PairStep x` is one pairing at the node `x`, and
`eliminate_node` is the elimination of one node.

The records here have no walks, as in the program. `Lemma8_15/Walks.lean` gives every record its walk. It proves
that every sequence of pairings of records is a sequence of pairings of records with walks. The relation
`Rel` between the two ends of a record is `True` during the elimination. What holds for the two ends of the
records at the end comes from their walks, in `Lemma8_15/Terminals.lean`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open scoped Classical

/-- A record: the amount `amount` goes from `tail` to `head`. -/
structure FlowRecord (N : Type*) where
  /-- Where the amount comes from. -/
  tail : N
  /-- Where the amount goes. -/
  head : N
  /-- The amount. -/
  amount : ℝ

namespace FlowRecord

variable {N : Type*}

/-- `∑ α w(x, x')` over all records `(x, x', α)`. -/
noncomputable def total (w : N → N → ℝ) : Multiset (FlowRecord N) →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun r => r.amount * w r.tail r.head)

theorem total_apply (w : N → N → ℝ) (L : Multiset (FlowRecord N)) :
    total w L = (L.map fun r => r.amount * w r.tail r.head).sum := rfl

theorem total_singleton (w : N → N → ℝ) (r : FlowRecord N) :
    total w {r} = r.amount * w r.tail r.head := by
  simp [total_apply]

theorem total_cons (w : N → N → ℝ) (r : FlowRecord N) (L : Multiset (FlowRecord N)) :
    total w (r ::ₘ L) = r.amount * w r.tail r.head + total w L := by
  simp [total_apply]

/-- All records have a positive amount on the grid `Δ` and two different ends, related by `Rel`. -/
def IsRecords (Δ : ℝ) (Rel : N → N → Prop) (L : Multiset (FlowRecord N)) : Prop :=
  ∀ r ∈ L, 0 < r.amount ∧ r.tail ≠ r.head ∧ OnGrid Δ r.amount ∧ Rel r.tail r.head

theorem total_congr {w w' : N → N → ℝ} {L : Multiset (FlowRecord N)}
    (h : ∀ r ∈ L, w r.tail r.head = w' r.tail r.head) : total w L = total w' L := by
  rw [total_apply, total_apply]
  exact congrArg _ (Multiset.map_congr rfl fun r hr => by rw [h r hr])

theorem total_mono {Δ : ℝ} {Rel : N → N → Prop} {w w' : N → N → ℝ} {L : Multiset (FlowRecord N)}
    (hL : IsRecords Δ Rel L) (h : ∀ r ∈ L, w r.tail r.head ≤ w' r.tail r.head) :
    total w L ≤ total w' L := by
  rw [total_apply, total_apply]
  exact Multiset.sum_map_le_sum_map _ _ fun r hr => mul_le_mul_of_nonneg_left (h r hr) (hL r hr).1.le

theorem total_add_weight (w w' : N → N → ℝ) (L : Multiset (FlowRecord N)) :
    total (fun a b => w a b + w' a b) L = total w L + total w' L := by
  simp only [total_apply, mul_add, Multiset.sum_map_add]

theorem total_zero_weight (L : Multiset (FlowRecord N)) : total (fun _ _ => 0) L = 0 := by
  simp [total_apply]

theorem total_mul_weight (w : N → N → ℝ) (c : ℝ) (L : Multiset (FlowRecord N)) :
    total (fun a b => w a b * c) L = total w L * c := by
  simp only [total_apply, ← mul_assoc, Multiset.sum_map_mul_right]

theorem total_neg_weight (w : N → N → ℝ) (L : Multiset (FlowRecord N)) :
    total (fun a b => -w a b) L = -total w L := by
  simpa using total_mul_weight w (-1) L

theorem total_sum_weight {ι : Type*} (s : Finset ι) (w : ι → N → N → ℝ)
    (L : Multiset (FlowRecord N)) :
    total (fun a b => ∑ i ∈ s, w i a b) L = ∑ i ∈ s, total (w i) L := by
  induction s using Finset.induction_on with
  | empty => simpa using total_zero_weight L
  | insert i s hi ih => simp only [Finset.sum_insert hi, total_add_weight, ih]

/-! ## One pairing -/

/-- What remains of the record `r` when `α` is subtracted. A record that becomes zero is removed. -/
noncomputable def rest (r : FlowRecord N) (α : ℝ) : Multiset (FlowRecord N) :=
  if r.amount = α then 0 else {⟨r.tail, r.head, r.amount - α⟩}

/-- The new record `(x₁, x₂, α)`, unless `x₁ = x₂`. -/
noncomputable def shortcut (x₁ x₂ : N) (α : ℝ) : Multiset (FlowRecord N) :=
  if x₁ = x₂ then 0 else {⟨x₁, x₂, α⟩}

/-- One pairing at `x`: take an incoming record `r₁` and an outgoing record `r₂`, subtract the smaller
amount from both, and add a record from the tail of `r₁` to the head of `r₂`. -/
def PairStep (x : N) (L L' : Multiset (FlowRecord N)) : Prop :=
  ∃ r₁ r₂ M, r₁.head = x ∧ r₂.tail = x ∧ L = r₁ ::ₘ r₂ ::ₘ M ∧
    L' = rest r₁ (min r₁.amount r₂.amount) + rest r₂ (min r₁.amount r₂.amount) +
      shortcut r₁.tail r₂.head (min r₁.amount r₂.amount) + M

theorem total_rest (w : N → N → ℝ) (r : FlowRecord N) (α : ℝ) :
    total w (rest r α) = (r.amount - α) * w r.tail r.head := by
  unfold rest
  split_ifs with h
  · simp [h]
  · rw [total_singleton]

theorem total_shortcut (w : N → N → ℝ) (a b : N) (α : ℝ) :
    total w (shortcut a b α) = if a = b then 0 else α * w a b := by
  unfold shortcut
  split_ifs
  · simp
  · rw [total_singleton]

/-- The number of records at `x`. -/
noncomputable def countAt (x : N) (L : Multiset (FlowRecord N)) : ℕ :=
  L.countP fun r => r.tail = x ∨ r.head = x

namespace PairStep

variable {x : N} {L L' : Multiset (FlowRecord N)} {Δ : ℝ} {Rel : N → N → Prop}

/-- Every end of a record was an end of a record before the step. -/
theorem ends (h : PairStep x L L') {r : FlowRecord N} (hr : r ∈ L') :
    (∃ r' ∈ L, r'.tail = r.tail) ∧ ∃ r' ∈ L, r'.head = r.head := by
  obtain ⟨r₁, r₂, M, _, _, rfl, rfl⟩ := h
  have m1 : r₁ ∈ r₁ ::ₘ r₂ ::ₘ M := by simp
  have m2 : r₂ ∈ r₁ ::ₘ r₂ ::ₘ M := by simp
  simp only [Multiset.mem_add, or_assoc] at hr
  rcases hr with hr | hr | hr | hr
  · unfold rest at hr
    split_ifs at hr
    · simp at hr
    · rw [Multiset.mem_singleton] at hr; subst hr; exact ⟨⟨r₁, m1, rfl⟩, r₁, m1, rfl⟩
  · unfold rest at hr
    split_ifs at hr
    · simp at hr
    · rw [Multiset.mem_singleton] at hr; subst hr; exact ⟨⟨r₂, m2, rfl⟩, r₂, m2, rfl⟩
  · unfold shortcut at hr
    split_ifs at hr
    · simp at hr
    · rw [Multiset.mem_singleton] at hr; subst hr; exact ⟨⟨r₁, m1, rfl⟩, r₂, m2, rfl⟩
  · have : r ∈ r₁ ::ₘ r₂ ::ₘ M := by simp [hr]
    exact ⟨⟨r, this, rfl⟩, r, this, rfl⟩

/-- A step keeps the properties of the records, for a transitive relation `Rel`. -/
theorem isRecords (h : PairStep x L L') (hRel : ∀ a b c, Rel a b → Rel b c → Rel a c)
    (hL : IsRecords Δ Rel L) : IsRecords Δ Rel L' := by
  obtain ⟨r₁, r₂, M, h1, h2, rfl, rfl⟩ := h
  obtain ⟨p1, n1, g1, q1⟩ := hL r₁ (by simp)
  obtain ⟨p2, n2, g2, q2⟩ := hL r₂ (by simp)
  have hg : OnGrid Δ (min r₁.amount r₂.amount) := by
    rcases min_choice r₁.amount r₂.amount with h | h <;> rw [h] <;> assumption
  have hsub : ∀ {a b : ℝ}, OnGrid Δ a → OnGrid Δ b → OnGrid Δ (a - b) := by
    rintro a b ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k - l, by push_cast; ring⟩
  intro r hr
  simp only [Multiset.mem_add, or_assoc] at hr
  rcases hr with hr | hr | hr | hr
  · unfold rest at hr
    split_ifs at hr with h
    · simp at hr
    · rw [Multiset.mem_singleton] at hr; subst hr
      exact ⟨sub_pos.2 (lt_of_le_of_ne (min_le_left _ _) (Ne.symm h)), n1, hsub g1 hg, q1⟩
  · unfold rest at hr
    split_ifs at hr with h
    · simp at hr
    · rw [Multiset.mem_singleton] at hr; subst hr
      exact ⟨sub_pos.2 (lt_of_le_of_ne (min_le_right _ _) (Ne.symm h)), n2, hsub g2 hg, q2⟩
  · unfold shortcut at hr
    split_ifs at hr with h
    · simp at hr
    · rw [Multiset.mem_singleton] at hr; subst hr
      exact ⟨lt_min p1 p2, h, hg, hRel _ x _ (h1 ▸ q1) (h2 ▸ q2)⟩
  · exact hL r (by simp [hr])

/-- How a step changes `∑ α w`. -/
theorem total_eq (h : PairStep x L L') (hL : IsRecords Δ Rel L) (w : N → N → ℝ) :
    ∃ α a b, 0 ≤ α ∧
      total w L' = total w L + α * ((if a = b then 0 else w a b) - w a x - w x b) := by
  obtain ⟨r₁, r₂, M, h1, h2, rfl, rfl⟩ := h
  refine ⟨min r₁.amount r₂.amount, r₁.tail, r₂.head,
    le_min (hL r₁ (by simp)).1.le (hL r₂ (by simp)).1.le, ?_⟩
  rw [map_add, map_add, map_add, total_rest, total_rest, total_shortcut, total_cons, total_cons, h1, h2]
  split_ifs <;> ring

/-- A step keeps the net inflow, also when it is weighted by numbers `g`. -/
theorem total_net (h : PairStep x L L') (hL : IsRecords Δ Rel L) (g : N → ℝ) :
    total (fun a b => g b - g a) L' = total (fun a b => g b - g a) L := by
  obtain ⟨α, a, b, _, h⟩ := h.total_eq hL fun a b => g b - g a
  rw [h]
  have : (if a = b then 0 else g b - g a) = g b - g a := by
    split_ifs with hab
    · rw [hab, sub_self]
    · rfl
  rw [this]
  ring

theorem card_rest_add (r₁ r₂ : FlowRecord N) :
    (rest r₁ (min r₁.amount r₂.amount)).card + (rest r₂ (min r₁.amount r₂.amount)).card ≤ 1 := by
  unfold rest
  rcases min_choice r₁.amount r₂.amount with h | h <;> rw [h] <;> split_ifs <;> simp_all

/-- "Each pairing removes at least one record and adds at most one." -/
theorem card_le (h : PairStep x L L') : L'.card ≤ L.card := by
  obtain ⟨r₁, r₂, M, _, _, rfl, rfl⟩ := h
  have h1 := card_rest_add r₁ r₂
  have h2 : (shortcut r₁.tail r₂.head (min r₁.amount r₂.amount)).card ≤ 1 := by
    unfold shortcut; split_ifs <;> simp
  simp only [Multiset.card_add, Multiset.card_cons]
  omega

/-- Each pairing at `x` lowers the number of records at `x`. So a node with `g` records needs at most
`g` pairings. -/
theorem countAt_lt (h : PairStep x L L') (hL : IsRecords Δ Rel L) : countAt x L' < countAt x L := by
  obtain ⟨r₁, r₂, M, h1, h2, rfl, rfl⟩ := h
  have n1 := (hL r₁ (by simp)).2.1
  have n2 := (hL r₂ (by simp)).2.1
  have h3 := card_rest_add r₁ r₂
  have h4 : countAt x (shortcut r₁.tail r₂.head (min r₁.amount r₂.amount)) = 0 := by
    unfold countAt shortcut
    split_ifs
    · simp
    · rw [Multiset.countP_eq_zero]
      intro r hr
      rw [Multiset.mem_singleton] at hr
      subst hr
      rintro (h | h)
      · exact n1 (h.trans h1.symm)
      · exact n2 (h2.trans h.symm)
  have h5 := Multiset.countP_le_card (fun r : FlowRecord N => r.tail = x ∨ r.head = x)
    (rest r₁ (min r₁.amount r₂.amount))
  have h6 := Multiset.countP_le_card (fun r : FlowRecord N => r.tail = x ∨ r.head = x)
    (rest r₂ (min r₁.amount r₂.amount))
  unfold countAt at h4 ⊢
  rw [Multiset.countP_add, Multiset.countP_add, Multiset.countP_add,
    Multiset.countP_cons_of_pos (p := fun r : FlowRecord N => r.tail = x ∨ r.head = x) _ (Or.inr h1),
    Multiset.countP_cons_of_pos (p := fun r : FlowRecord N => r.tail = x ∨ r.head = x) _ (Or.inl h2),
    h4]
  omega

end PairStep

/-! ## Eliminating nodes -/

section Eliminate

variable {L : Multiset (FlowRecord N)} {Δ : ℝ} {Rel : N → N → Prop}

/-- The inflow of `x` minus its outflow. -/
noncomputable def netInflow (x : N) (L : Multiset (FlowRecord N)) : ℝ :=
  total (fun a b => (if b = x then 1 else 0) - if a = x then 1 else 0) L

/-- If inflow equals outflow at `x` and `x` has a record, then a pairing at `x` is possible. -/
theorem exists_pairStep {x : N} (hL : IsRecords Δ Rel L) (hx : netInflow x L = 0)
    (h : ∃ r ∈ L, r.tail = x ∨ r.head = x) : ∃ L', PairStep x L L' := by
  have hin : ∃ r ∈ L, r.head = x := by
    by_contra hno
    push Not at hno
    obtain ⟨r, hr, h⟩ := h
    have ht : r.tail = x := h.resolve_right (hno r hr)
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hr
    have h1 : total (fun a b => (if b = x then 1 else 0) - if a = x then (1 : ℝ) else 0) M ≤
        total (fun _ _ => 0) M :=
      total_mono (Δ := Δ) (Rel := Rel) (fun r' hr' => hL r' (Multiset.mem_cons_of_mem hr'))
        fun r' hr' => by
          rw [ite_eq_right (hno r' (Multiset.mem_cons_of_mem hr'))]
          split_ifs <;> norm_num
    rw [total_zero_weight] at h1
    have h2 := (hL r hr).1
    rw [netInflow, total_cons, ite_eq_right (hno r hr), ite_eq_left ht] at hx
    linarith
  have hout : ∃ r ∈ L, r.tail = x := by
    by_contra hno
    push Not at hno
    obtain ⟨r, hr, h⟩ := h
    have ht : r.head = x := h.resolve_left (hno r hr)
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hr
    have h1 : total (fun _ _ => 0) M ≤
        total (fun a b => (if b = x then 1 else 0) - if a = x then (1 : ℝ) else 0) M :=
      total_mono (Δ := Δ) (Rel := Rel) (fun r' hr' => hL r' (Multiset.mem_cons_of_mem hr'))
        fun r' hr' => by
          rw [ite_eq_right (hno r' (Multiset.mem_cons_of_mem hr'))]
          split_ifs <;> norm_num
    rw [total_zero_weight] at h1
    have h2 := (hL r hr).1
    rw [netInflow, total_cons, ite_eq_right (hno r hr), ite_eq_left ht] at hx
    linarith
  obtain ⟨r₁, hr₁, h1⟩ := hin
  obtain ⟨r₂, hr₂, h2⟩ := hout
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hr₁
  have hne : r₂ ≠ r₁ := by
    rintro rfl
    exact (hL r₂ hr₂).2.1 (h2.trans h1.symm)
  obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 hr₂).resolve_left hne)
  exact ⟨_, r₁, r₂, M', h1, h2, rfl, rfl⟩

/-- **Elimination of one node.** If inflow equals outflow at `x`, then pairings at `x` lead to a state
without records at `x`. -/
theorem eliminate_node (x : N) (hRel : ∀ a b c, Rel a b → Rel b c → Rel a c)
    (hL : IsRecords Δ Rel L) (hx : netInflow x L = 0) :
    ∃ L', Relation.ReflTransGen (PairStep x) L L' ∧ ∀ r ∈ L', r.tail ≠ x ∧ r.head ≠ x := by
  induction h : countAt x L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases hr : ∃ r ∈ L, r.tail = x ∨ r.head = x
    · obtain ⟨L₁, h1⟩ := exists_pairStep hL hx hr
      obtain ⟨L', h2, h3⟩ := ih _ (h ▸ h1.countAt_lt hL) (h1.isRecords hRel hL)
        ((h1.total_net hL fun a => if a = x then 1 else 0).trans hx) rfl
      exact ⟨L', .head h1 h2, h3⟩
    · push Not at hr
      exact ⟨L, .refl, hr⟩

/-- What a sequence of pairings keeps: the properties of the records and the net inflows. "The number of
records never grows", and no new ends appear. -/
theorem steps_keep {S : Multiset (FlowRecord N) → Multiset (FlowRecord N) → Prop}
    (hS : ∀ L L', S L L' → ∃ x, PairStep x L L') (hRel : ∀ a b c, Rel a b → Rel b c → Rel a c)
    {L' : Multiset (FlowRecord N)} (hL : IsRecords Δ Rel L) (h : Relation.ReflTransGen S L L') :
    IsRecords Δ Rel L' ∧
      (∀ g : N → ℝ, total (fun a b => g b - g a) L' = total (fun a b => g b - g a) L) ∧
      L'.card ≤ L.card ∧
      ∀ y, (∀ r ∈ L, r.tail ≠ y ∧ r.head ≠ y) → ∀ r ∈ L', r.tail ≠ y ∧ r.head ≠ y := by
  induction h with
  | refl => exact ⟨hL, fun _ => rfl, le_rfl, fun _ h => h⟩
  | tail _ h ih =>
    obtain ⟨x, h⟩ := hS _ _ h
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨h.isRecords hRel i1, fun g => (h.total_net i1 g).trans (i2 g),
      h.card_le.trans i3, fun y hy r hr => ?_⟩
    obtain ⟨⟨r₁, m1, e1⟩, r₂, m2, e2⟩ := h.ends hr
    exact ⟨e1 ▸ (i4 y hy r₁ m1).1, e2 ▸ (i4 y hy r₂ m2).2⟩

/-- Eliminate the nodes of `s` one by one. -/
theorem eliminate_nodes (s : Finset N) (hRel : ∀ a b c, Rel a b → Rel b c → Rel a c)
    (hL : IsRecords Δ Rel L) (hs : ∀ x ∈ s, netInflow x L = 0) :
    ∃ L', Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) L L' ∧
      ∀ x ∈ s, ∀ r ∈ L', r.tail ≠ x ∧ r.head ≠ x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨L, .refl, by simp⟩
  | insert x s _ ih =>
    obtain ⟨L₁, h1, h2⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨k1, k2, _, _⟩ := steps_keep (fun _ _ h => h) hRel hL h1
    obtain ⟨L', h3, h4⟩ := eliminate_node x hRel k1
      ((k2 fun a => if a = x then 1 else 0).trans (hs x (Finset.mem_insert_self x s)))
    refine ⟨L', h1.trans (h3.lift id fun _ _ h => ⟨x, h⟩), fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact h4
    · exact (steps_keep (fun _ _ h => ⟨x, h⟩) hRel k1 h3).2.2.2 y (h2 y hy)

end Eliminate

/-! ## The first records -/

/-- The record of an edge from `a` to `b` with the signed amount `α`, in the direction of the flow. -/
noncomputable def ofArc (a b : N) (α : ℝ) : Multiset (FlowRecord N) :=
  if 0 < α then {⟨a, b, α⟩} else if α < 0 then {⟨b, a, -α⟩} else 0

theorem mem_ofArc {a b : N} {α : ℝ} {r : FlowRecord N} (h : r ∈ ofArc a b α) :
    (0 < α ∧ r = ⟨a, b, α⟩) ∨ (α < 0 ∧ r = ⟨b, a, -α⟩) := by
  unfold ofArc at h
  split_ifs at h with h1 h2
  · exact .inl ⟨h1, Multiset.mem_singleton.1 h⟩
  · exact .inr ⟨h2, Multiset.mem_singleton.1 h⟩
  · simp at h

theorem total_ofArc_net (g : N → ℝ) (a b : N) (α : ℝ) :
    total (fun a b => g b - g a) (ofArc a b α) = α * (g b - g a) := by
  unfold ofArc
  split_ifs with h1 h2
  · rw [total_singleton]
  · rw [total_singleton]; ring
  · rw [show α = 0 by linarith]; simp

end FlowRecord

end MinCostFlowRandomizedNearLinear
