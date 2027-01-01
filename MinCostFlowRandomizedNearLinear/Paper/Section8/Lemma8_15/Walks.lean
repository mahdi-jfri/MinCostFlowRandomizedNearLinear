module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_15.Elimination

/-!
# The walks of the records

"Every record stands for a walk in the network along the direction of the flow, and at all times the total
amount of all walks through an edge or link is at most the amount of `f` on it."

A `WalkRecord` is a record together with its walk, which is a list of arcs. An arc is an edge, a link or a
spoke. `WalkStep` is a pairing that joins the two walks. `WalkStep.standsForWalks` is the sentence above as
an invariant. The program keeps only the records, without walks. `exists_walkSteps` gives the walks back: every
sequence of pairings of records comes from a sequence of pairings of records with walks.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma8_15

open scoped Classical
open FlowRecord

/-- A graph with arcs `ι` and a signed amount on every arc. -/
structure FlowGraph (N ι : Type*) where
  /-- One end of the arc. -/
  src : ι → N
  /-- The other end. -/
  tgt : ι → N
  /-- The amount from `src` to `tgt`. -/
  amount : ι → ℝ

/-- A record and the walk for which it stands. -/
structure WalkRecord (N ι : Type*) extends FlowRecord N where
  /-- The arcs of the walk, in order. -/
  walk : List ι

variable {N ι : Type*}

namespace FlowGraph

variable (A : FlowGraph N ι)

/-- The end where the flow enters the arc `a`. -/
noncomputable def start (a : ι) : N :=
  if 0 < A.amount a then A.src a else A.tgt a

/-- The end where the flow leaves the arc `a`. -/
noncomputable def stop (a : ι) : N :=
  if 0 < A.amount a then A.tgt a else A.src a

/-- The list is a walk from `x` to `y`. Every arc has a nonzero amount and is used in the direction of the
flow. -/
def IsWalk : N → List ι → N → Prop
  | x, [], y => x = y
  | x, a :: l, y => A.amount a ≠ 0 ∧ A.start a = x ∧ IsWalk (A.stop a) l y

variable {A}

/-- A property of the two ends of an arc in the direction of the flow. -/
theorem start_stop {p : N → N → Prop} {a : ι} (h0 : A.amount a ≠ 0)
    (h1 : 0 < A.amount a → p (A.src a) (A.tgt a)) (h2 : A.amount a < 0 → p (A.tgt a) (A.src a)) :
    p (A.start a) (A.stop a) := by
  unfold start stop
  rcases lt_or_gt_of_ne h0 with h | h
  · simpa only [h.not_gt, ite_false] using h2 h
  · simpa only [h, ite_true] using h1 h

/-- Two walks can be joined. -/
theorem IsWalk.append {x y z : N} {l l' : List ι} (h : A.IsWalk x l y) (h' : A.IsWalk y l' z) :
    A.IsWalk x (l ++ l') z := by
  induction l generalizing x with
  | nil => exact (show x = y from h) ▸ h'
  | cons a l ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- A walk between two different ends leaves its first end along the flow of an arc. -/
theorem IsWalk.exists_start {x y : N} {l : List ι} (h : A.IsWalk x l y) (hne : x ≠ y) :
    ∃ a ∈ l, A.amount a ≠ 0 ∧ A.start a = x := by
  cases l with
  | nil => exact absurd h hne
  | cons a l => exact ⟨a, List.mem_cons_self, h.1, h.2.1⟩

/-- A walk between two different ends reaches its last end along the flow of an arc. -/
theorem IsWalk.exists_stop {x y : N} {l : List ι} (h : A.IsWalk x l y) (hne : x ≠ y) :
    ∃ a ∈ l, A.amount a ≠ 0 ∧ A.stop a = y := by
  induction l generalizing x with
  | nil => exact absurd h hne
  | cons a l ih =>
    by_cases hs : A.stop a = y
    · exact ⟨a, List.mem_cons_self, h.1, hs⟩
    · obtain ⟨b, hb, h'⟩ := ih h.2.2 hs
      exact ⟨b, List.mem_cons_of_mem a hb, h'⟩

/-- The triangle inequality along a walk. -/
theorem IsWalk.abs_sub_le {x y : N} {l : List ι} (h : A.IsWalk x l y) (q : N → ℝ) :
    |q x - q y| ≤ (l.map fun a => |q (A.src a) - q (A.tgt a)|).sum := by
  induction l generalizing x with
  | nil => simp [show x = y from h]
  | cons a l ih =>
    have h1 : |q x - q (A.stop a)| = |q (A.src a) - q (A.tgt a)| := by
      rw [← h.2.1]
      unfold start stop
      split_ifs
      · rfl
      · exact abs_sub_comm _ _
    rw [List.map_cons, List.sum_cons, ← h1]
    exact (_root_.abs_sub_le _ _ _).trans (add_le_add le_rfl (ih h.2.2))

end FlowGraph

/-- The total amount of all walks through the arc `a`. A walk that uses `a` twice counts twice. -/
noncomputable def load (a : ι) : Multiset (WalkRecord N ι) →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun r => r.amount * r.walk.count a)

theorem load_singleton (a : ι) (r : WalkRecord N ι) : load a {r} = r.amount * r.walk.count a := by
  simp [load]

theorem load_cons (a : ι) (r : WalkRecord N ι) (W : Multiset (WalkRecord N ι)) :
    load a (r ::ₘ W) = r.amount * r.walk.count a + load a W := by
  simp [load]

/-- "Every record stands for a walk in the network along the direction of the flow, and at all times the
total amount of all walks through an edge or link is at most the amount of `f` on it." -/
structure StandsForWalks (A : FlowGraph N ι) (W : Multiset (WalkRecord N ι)) : Prop where
  /-- The amounts are positive. -/
  pos : ∀ r ∈ W, 0 < r.amount
  /-- The list of a record is a walk from its tail to its head. -/
  walk : ∀ r ∈ W, A.IsWalk r.tail r.walk r.head
  /-- The total amount of all walks through an arc. -/
  load_le : ∀ a, load a W ≤ |A.amount a|

/-! ## One pairing -/

/-- The records without their walks. -/
def forget (W : Multiset (WalkRecord N ι)) : Multiset (FlowRecord N) :=
  W.map WalkRecord.toFlowRecord

/-- What remains of `r` when `α` is subtracted. It keeps its walk. -/
noncomputable def restWalk (r : WalkRecord N ι) (α : ℝ) : Multiset (WalkRecord N ι) :=
  if r.amount = α then 0 else {⟨⟨r.tail, r.head, r.amount - α⟩, r.walk⟩}

/-- The new record gets the two walks, one after the other. It is discarded if its ends are equal. -/
noncomputable def joinWalk (r₁ r₂ : WalkRecord N ι) (α : ℝ) : Multiset (WalkRecord N ι) :=
  if r₁.tail = r₂.head then 0 else {⟨⟨r₁.tail, r₂.head, α⟩, r₁.walk ++ r₂.walk⟩}

/-- One pairing at `x` of records with walks, as in `PairStep`. -/
def WalkStep (x : N) (W W' : Multiset (WalkRecord N ι)) : Prop :=
  ∃ r₁ r₂ M, r₁.head = x ∧ r₂.tail = x ∧ W = r₁ ::ₘ r₂ ::ₘ M ∧
    W' = restWalk r₁ (min r₁.amount r₂.amount) + restWalk r₂ (min r₁.amount r₂.amount) +
      joinWalk r₁ r₂ (min r₁.amount r₂.amount) + M

theorem forget_rest (r : WalkRecord N ι) (α : ℝ) :
    forget (restWalk r α) = rest r.toFlowRecord α := by
  unfold forget restWalk rest
  split_ifs <;> simp

theorem forget_join (r₁ r₂ : WalkRecord N ι) (α : ℝ) :
    forget (joinWalk r₁ r₂ α) = shortcut r₁.tail r₂.head α := by
  unfold forget joinWalk shortcut
  split_ifs <;> simp

/-- Without the walks, the step is a pairing of records. -/
theorem WalkStep.pairStep {x : N} {W W' : Multiset (WalkRecord N ι)} (h : WalkStep x W W') :
    PairStep x (forget W) (forget W') := by
  obtain ⟨r₁, r₂, M, h1, h2, rfl, rfl⟩ := h
  refine ⟨r₁.toFlowRecord, r₂.toFlowRecord, forget M, h1, h2, by simp [forget], ?_⟩
  rw [← forget_rest, ← forget_rest, ← forget_join]
  simp only [forget, Multiset.map_add]

/-- Every pairing of records comes from a pairing of the records with their walks. -/
theorem exists_walkStep {x : N} {W : Multiset (WalkRecord N ι)} {L' : Multiset (FlowRecord N)}
    (h : PairStep x (forget W) L') : ∃ W', WalkStep x W W' ∧ forget W' = L' := by
  obtain ⟨r₁, r₂, M, h1, h2, h3, rfl⟩ := h
  obtain ⟨w₁, m1, rfl, h4⟩ := (Multiset.map_eq_cons _ _ _ _).2 h3
  obtain ⟨w₂, m2, rfl, rfl⟩ := (Multiset.map_eq_cons _ _ _ _).2 h4
  refine ⟨_, ⟨w₁, w₂, (W.erase w₁).erase w₂, h1, h2, ?_, rfl⟩, ?_⟩
  · rw [Multiset.cons_erase m2, Multiset.cons_erase m1]
  · rw [← forget_rest, ← forget_rest, ← forget_join]
    simp only [forget, Multiset.map_add]

theorem load_rest (a : ι) (r : WalkRecord N ι) (α : ℝ) :
    load a (restWalk r α) = (r.amount - α) * r.walk.count a := by
  unfold restWalk
  split_ifs with h
  · simp [h]
  · rw [load_singleton]

theorem load_join_le (a : ι) (r₁ r₂ : WalkRecord N ι) {α : ℝ} (hα : 0 ≤ α) :
    load a (joinWalk r₁ r₂ α) ≤ α * (r₁.walk.count a + r₂.walk.count a) := by
  unfold joinWalk
  split_ifs
  · rw [map_zero]; positivity
  · rw [load_singleton, List.count_append, Nat.cast_add]

/-- **The invariant of the elimination.** A pairing keeps the property that every record stands for a walk,
and that the walks through an arc have at most the amount of the flow on it. -/
theorem WalkStep.standsForWalks {A : FlowGraph N ι} {x : N} {W W' : Multiset (WalkRecord N ι)}
    (h : WalkStep x W W') (hW : StandsForWalks A W) : StandsForWalks A W' := by
  obtain ⟨r₁, r₂, M, h1, h2, rfl, rfl⟩ := h
  have p1 := hW.pos r₁ (by simp)
  have p2 := hW.pos r₂ (by simp)
  have w1 := hW.walk r₁ (by simp)
  have w2 := hW.walk r₂ (by simp)
  have hmem : ∀ r ∈ restWalk r₁ (min r₁.amount r₂.amount) + restWalk r₂ (min r₁.amount r₂.amount) +
      joinWalk r₁ r₂ (min r₁.amount r₂.amount) + M, 0 < r.amount ∧ A.IsWalk r.tail r.walk r.head := by
    intro r hr
    simp only [Multiset.mem_add, or_assoc] at hr
    rcases hr with hr | hr | hr | hr
    · unfold restWalk at hr
      split_ifs at hr with h
      · simp at hr
      · rw [Multiset.mem_singleton] at hr; subst hr
        exact ⟨sub_pos.2 (lt_of_le_of_ne (min_le_left _ _) (Ne.symm h)), w1⟩
    · unfold restWalk at hr
      split_ifs at hr with h
      · simp at hr
      · rw [Multiset.mem_singleton] at hr; subst hr
        exact ⟨sub_pos.2 (lt_of_le_of_ne (min_le_right _ _) (Ne.symm h)), w2⟩
    · unfold joinWalk at hr
      split_ifs at hr with h
      · simp at hr
      · rw [Multiset.mem_singleton] at hr; subst hr
        exact ⟨lt_min p1 p2, (h1 ▸ w1).append (h2 ▸ w2)⟩
    · have hr' : r ∈ r₁ ::ₘ r₂ ::ₘ M := by simp [hr]
      exact ⟨hW.pos r hr', hW.walk r hr'⟩
  refine ⟨fun r hr => (hmem r hr).1, fun r hr => (hmem r hr).2, fun a => ?_⟩
  have h3 := hW.load_le a
  have h4 := load_join_le a r₁ r₂ (lt_min p1 p2).le
  rw [load_cons, load_cons] at h3
  rw [map_add, map_add, map_add, load_rest, load_rest]
  linarith

/-- The walks of a sequence of pairings. If the first records stand for walks, then so do the records
after any pairings of records. -/
theorem exists_walkSteps {A : FlowGraph N ι} {W : Multiset (WalkRecord N ι)}
    (hW : StandsForWalks A W) {L : Multiset (FlowRecord N)}
    (h : Relation.ReflTransGen (fun B B' => ∃ x, PairStep x B B') (forget W) L) :
    ∃ W', Relation.ReflTransGen (fun B B' => ∃ x, WalkStep x B B') W W' ∧ forget W' = L ∧
      StandsForWalks A W' := by
  induction h with
  | refl => exact ⟨W, .refl, rfl, hW⟩
  | tail _ h ih =>
    obtain ⟨W₁, h1, rfl, h2⟩ := ih
    obtain ⟨x, h⟩ := h
    obtain ⟨W', h3, h4⟩ := exists_walkStep h
    exact ⟨W', h1.tail ⟨x, h3⟩, h4, h3.standsForWalks h2⟩

/-! ## The first records -/

/-- The first record of the arc `a`, in the direction of the flow. Its walk is `a` alone. -/
noncomputable def firstWalk (A : FlowGraph N ι) (a : ι) : Multiset (WalkRecord N ι) :=
  if A.amount a = 0 then 0 else {⟨⟨A.start a, A.stop a, |A.amount a|⟩, [a]⟩}

theorem forget_firstWalk (A : FlowGraph N ι) (a : ι) :
    forget (firstWalk A a) = ofArc (A.src a) (A.tgt a) (A.amount a) := by
  unfold forget firstWalk ofArc FlowGraph.start FlowGraph.stop
  rcases lt_trichotomy (A.amount a) 0 with h | h | h
  · simp [h.ne, h.not_gt, h, abs_of_neg h]
  · simp [h]
  · simp [h.ne', h, abs_of_pos h]

theorem load_firstWalk (A : FlowGraph N ι) (a b : ι) :
    load b (firstWalk A a) = if a = b then |A.amount b| else 0 := by
  unfold firstWalk
  by_cases h : a = b
  · subst h
    rw [ite_eq_left (rfl : a = a)]
    split_ifs with h0
    · rw [map_zero, h0, abs_zero]
    · rw [load_singleton, List.count_singleton_self, Nat.cast_one, mul_one]
  · rw [ite_eq_right h]
    split_ifs
    · rw [map_zero]
    · rw [load_singleton, List.count_eq_zero.2 (by simpa using Ne.symm h), Nat.cast_zero, mul_zero]

variable [Fintype ι]

/-- "At the start there is one record for every edge, link, and spoke with a positive amount in the
direction of the flow." -/
noncomputable def firstWalks (A : FlowGraph N ι) : Multiset (WalkRecord N ι) :=
  ∑ a, firstWalk A a

theorem forget_firstWalks (A : FlowGraph N ι) :
    forget (firstWalks A) = ∑ a, ofArc (A.src a) (A.tgt a) (A.amount a) := by
  simp_rw [← forget_firstWalk]
  exact map_sum (Multiset.mapAddMonoidHom (WalkRecord.toFlowRecord (N := N) (ι := ι))) _ _

theorem firstWalks_standsForWalks (A : FlowGraph N ι) : StandsForWalks A (firstWalks A) := by
  have hmem : ∀ r ∈ firstWalks A, 0 < r.amount ∧ A.IsWalk r.tail r.walk r.head := by
    intro r hr
    obtain ⟨a, _, hr⟩ := Multiset.mem_sum.1 hr
    unfold firstWalk at hr
    split_ifs at hr with h
    · simp at hr
    · rw [Multiset.mem_singleton] at hr; subst hr
      exact ⟨abs_pos.2 h, h, rfl, rfl⟩
  refine ⟨fun r hr => (hmem r hr).1, fun r hr => (hmem r hr).2, fun b => le_of_eq ?_⟩
  rw [firstWalks, map_sum]
  simp only [load_firstWalk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ## The cost of the walks -/

/-- A sum over the arcs of a list, by arcs. -/
theorem sum_map_eq_sum_count (l : List ι) (g : ι → ℝ) :
    (l.map g).sum = ∑ a, (l.count a : ℝ) * g a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h : ∀ a, ((b :: l).count a : ℝ) * g a = l.count a * g a + if b = a then g a else 0 := by
      intro a
      rw [List.count_cons]
      by_cases h : b = a
      · simp [h]; ring
      · simp [h]
    simp_rw [h]
    rw [Finset.sum_add_distrib, List.map_cons, List.sum_cons, ih]
    simp [add_comm]

/-- "By the triangle inequality along every walk": the cost `∑ α |q(x) - q(x')|` of the records is at most
the cost of the flow. First every record pays for the arcs of its walk. Then every arc is paid at most
`|f|` times. -/
theorem StandsForWalks.total_le {A : FlowGraph N ι} {W : Multiset (WalkRecord N ι)}
    (hW : StandsForWalks A W) (q : N → ℝ) :
    total (fun a b => |q a - q b|) (forget W) ≤
      ∑ a, |A.amount a| * |q (A.src a) - q (A.tgt a)| := by
  have h1 : total (fun a b => |q a - q b|) (forget W) ≤
      ∑ a, load a W * |q (A.src a) - q (A.tgt a)| := by
    have hpos := hW.pos
    have hwalk := hW.walk
    clear hW
    induction W using Multiset.induction_on with
    | empty => simp [forget]
    | cons r W ih =>
      have h2 := ih (fun r' h => hpos r' (Multiset.mem_cons_of_mem h))
        fun r' h => hwalk r' (Multiset.mem_cons_of_mem h)
      have h3 := mul_le_mul_of_nonneg_left
        ((hwalk r (Multiset.mem_cons_self r W)).abs_sub_le q) (hpos r (Multiset.mem_cons_self r W)).le
      rw [sum_map_eq_sum_count, Finset.mul_sum] at h3
      simp_rw [load_cons, add_mul, Finset.sum_add_distrib, mul_assoc]
      rw [show forget (r ::ₘ W) = r.toFlowRecord ::ₘ forget W from Multiset.map_cons _ _ _, total_cons]
      exact add_le_add h3 h2
  exact h1.trans (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (hW.load_le a) (abs_nonneg _))

end Lemma8_15

end MinCostFlowRandomizedNearLinear
