module

public import Mathlib.Logic.Relation
public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Bucket

/-!
# Search in a graph (for Lemma 8.7)

`search n adj st c` says whether the vertex `c` can be reached from a vertex in `st`. The vertices are
`0, …, n - 1`, and `adj c` lists the heads of the arcs at `c`. The search keeps two search trees: the
vertices that wait, and the vertices that were seen.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

/-- The vertices that wait, and the vertices that were seen. -/
abbrev Marks : Type := List (ℕ × Unit) × List (ℕ × Unit)

/-- See a vertex. -/
def push (s : Marks) (d : ℕ) : Marks :=
  (keyedFind s.2 d).elim (keyedInsert s.1 d (), keyedInsert s.2 d ()) fun _ => s

/-- Take a vertex that waits, and see its neighbors. -/
def sstep (adj : ℕ → List ℕ) (s : Marks) : Marks :=
  s.1.head?.elim s fun a => (adj a.1).foldl push (keyedErase s.1 a.1, s.2)

/-- The marks after all passes. -/
def marks (n : ℕ) (adj : ℕ → List ℕ) (st : List ℕ) : Marks :=
  (List.range n).foldl (fun s _ => sstep adj s) (st.foldl push ([], []))

/-- Whether `c` can be reached. -/
def search (n : ℕ) (adj : ℕ → List ℕ) (st : List ℕ) (c : ℕ) : Bool :=
  (keyedFind (marks n adj st).2 c).isSome

/-! ## The marks -/

/-- Both sets are keyed. -/
def Marks.Keyed (s : Marks) : Prop := IsKeyed s.1 ∧ IsKeyed s.2

theorem isSome_find {T : List (ℕ × Unit)} (h : IsKeyed T) (c : ℕ) : (keyedFind T c).isSome = true ↔ (c, ()) ∈ T := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, hv⟩; exact (keyedFind_eq_some h).1 hv
  · intro hc; exact ⟨(), (keyedFind_eq_some h).2 hc⟩

theorem push_spec {s : Marks} (h : s.Keyed) (d : ℕ) : (push s d).Keyed ∧
    (∀ c, (c, ()) ∈ (push s d).2 ↔ (c, ()) ∈ s.2 ∨ c = d) ∧
    ∀ c, (c, ()) ∈ (push s d).1 ↔ (c, ()) ∈ s.1 ∨ c = d ∧ (c, ()) ∉ s.2 := by
  unfold push
  have hs := isSome_find h.2 d
  cases hf : keyedFind s.2 d with
  | none =>
    rw [hf] at hs
    have hd : (d, ()) ∉ s.2 := fun h => by simpa using hs.2 h
    refine ⟨⟨isKeyed_insert h.1 _ _, isKeyed_insert h.2 _ _⟩, fun c => ?_, fun c => ?_⟩
    · change (c, ()) ∈ keyedInsert s.2 d () ↔ _
      rw [mem_insert]
      by_cases hc : c = d
      · simp [hc]
      · simp [hc]
    · change (c, ()) ∈ keyedInsert s.1 d () ↔ _
      rw [mem_insert]
      by_cases hc : c = d
      · subst hc; simp [hd]
      · simp [hc]
  | some u =>
    rw [hf] at hs
    have hd : (d, ()) ∈ s.2 := hs.1 rfl
    refine ⟨h, fun c => ?_, fun c => ?_⟩
    · exact ⟨.inl, by rintro (h | rfl); exacts [h, hd]⟩
    · exact ⟨.inl, by rintro (h | ⟨rfl, h⟩); exacts [h, absurd hd h]⟩

theorem foldl_push_spec (l : List ℕ) {s : Marks} (h : s.Keyed) : (l.foldl push s).Keyed ∧
    (∀ c, (c, ()) ∈ (l.foldl push s).2 ↔ (c, ()) ∈ s.2 ∨ c ∈ l) ∧
    ∀ c, (c, ()) ∈ (l.foldl push s).1 ↔ (c, ()) ∈ s.1 ∨ c ∈ l ∧ (c, ()) ∉ s.2 := by
  induction l generalizing s with
  | nil => exact ⟨h, by simp, by simp⟩
  | cons d l ih =>
    obtain ⟨h1, h2, h3⟩ := push_spec h d
    obtain ⟨g1, g2, g3⟩ := ih h1
    rw [List.foldl_cons]
    refine ⟨g1, fun c => ?_, fun c => ?_⟩
    · rw [g2, h2, List.mem_cons, or_assoc]
    · rw [g3, h3, h2, List.mem_cons]
      tauto

theorem head_mem {T : List (ℕ × Unit)} {a : ℕ × Unit} (h : T.head? = some a) : (a.1, ()) ∈ T :=
  List.mem_of_head? h

/-- A vertex is done if it was seen and does not wait. -/
def Marks.Done (s : Marks) (c : ℕ) : Prop := (c, ()) ∈ s.2 ∧ (c, ()) ∉ s.1

/-- What is true during the search. -/
structure SearchInv (n : ℕ) (adj : ℕ → List ℕ) (st : List ℕ) (s : Marks) : Prop where
  keyed : s.Keyed
  sub : ∀ c, (c, ()) ∈ s.1 → (c, ()) ∈ s.2
  lt : ∀ c, (c, ()) ∈ s.2 → c < n
  start : ∀ c ∈ st, (c, ()) ∈ s.2
  sound : ∀ c, (c, ()) ∈ s.2 → ∃ a ∈ st, Relation.ReflTransGen (fun a b => b ∈ adj a) a c
  closed : ∀ c, s.Done c → ∀ d ∈ adj c, (d, ()) ∈ s.2

variable {n : ℕ} {adj : ℕ → List ℕ} {st : List ℕ}

theorem searchInv_start (hst : ∀ c ∈ st, c < n) : SearchInv n adj st (st.foldl push ([], [])) := by
  obtain ⟨h1, h2, h3⟩ := foldl_push_spec st (s := ([], [])) ⟨isKeyed_nil, isKeyed_nil⟩
  simp only [List.not_mem_nil, false_or, not_false_eq_true, and_true] at h2 h3
  exact ⟨h1, fun c hc => (h2 c).2 ((h3 c).1 hc), fun c hc => hst c ((h2 c).1 hc), fun c hc => (h2 c).2 hc,
    fun c hc => ⟨c, (h2 c).1 hc, .refl⟩, fun c hc => absurd ((h3 c).2 ((h2 c).1 hc.1)) hc.2⟩

theorem searchInv_step (hadj : ∀ c < n, ∀ d ∈ adj c, d < n) {s : Marks} (h : SearchInv n adj st s) :
    SearchInv n adj st (sstep adj s) ∧
    ∀ a, s.1.head? = some a → ¬s.Done a.1 ∧ a.1 < n ∧ ∀ c, (sstep adj s).Done c ↔ s.Done c ∨ c = a.1 := by
  unfold sstep
  cases hh : s.1.head? with
  | none => exact ⟨h, by simp⟩
  | some a =>
    have ha := head_mem hh
    have ha2 := h.sub _ ha
    have hk : Marks.Keyed (keyedErase s.1 a.1, s.2) := ⟨isKeyed_erase h.keyed.1 _, h.keyed.2⟩
    obtain ⟨h1, h2, h3⟩ := foldl_push_spec (adj a.1) hk
    have he : ∀ c, (c, ()) ∈ keyedErase s.1 a.1 ↔ (c, ()) ∈ s.1 ∧ c ≠ a.1 := fun c => by
      unfold keyedErase; rw [List.mem_filter]; simp
    simp only [he] at h3
    rw [Option.elim_some]
    generalize (adj a.1).foldl push (keyedErase s.1 a.1, s.2) = s' at h1 h2 h3
    dsimp only at h2 h3
    have hdone : ∀ c, s'.Done c ↔ s.Done c ∨ c = a.1 := fun c => by
      unfold Marks.Done
      rw [h2, h3]
      by_cases hc : c = a.1
      · subst hc; simp [ha2]
      · simp only [hc, or_false, ne_eq, not_false_eq_true, and_true]
        tauto
    refine ⟨⟨h1, fun c hc => ?_, fun c hc => ?_, fun c hc => (h2 c).2 (.inl (h.start c hc)), fun c hc => ?_,
      fun c hc d hd => ?_⟩, ?_⟩
    · rcases (h3 c).1 hc with h4 | h4
      · exact (h2 c).2 (.inl (h.sub c h4.1))
      · exact (h2 c).2 (.inr h4.1)
    · rcases (h2 c).1 hc with h4 | h4
      · exact h.lt c h4
      · exact hadj a.1 (h.lt _ ha2) c h4
    · rcases (h2 c).1 hc with h4 | h4
      · exact h.sound c h4
      · obtain ⟨b, hb, hr⟩ := h.sound a.1 ha2
        exact ⟨b, hb, hr.tail h4⟩
    · rcases (hdone c).1 hc with h4 | rfl
      · exact (h2 d).2 (.inl (h.closed c h4 d hd))
      · exact (h2 d).2 (.inr hd)
    · intro b hb
      obtain rfl := Option.some.inj hb
      exact ⟨fun h => h.2 ha, h.lt _ ha2, hdone⟩

/-- The marks after `t` passes. -/
def marksAt (adj : ℕ → List ℕ) (st : List ℕ) (t : ℕ) : Marks :=
  (List.range t).foldl (fun s _ => sstep adj s) (st.foldl push ([], []))

theorem marksAt_succ (t : ℕ) : marksAt adj st (t + 1) = sstep adj (marksAt adj st t) := by
  unfold marksAt; rw [List.range_succ, List.foldl_append]; rfl

theorem marksAt_inv (hst : ∀ c ∈ st, c < n) (hadj : ∀ c < n, ∀ d ∈ adj c, d < n) (t : ℕ) :
    SearchInv n adj st (marksAt adj st t) := by
  induction t with
  | zero => exact searchInv_start hst
  | succ t ih => rw [marksAt_succ]; exact (searchInv_step hadj ih).1

open scoped Classical in
/-- After `t` passes either no vertex waits, or `t` vertices are done. -/
theorem marksAt_progress (hst : ∀ c ∈ st, c < n) (hadj : ∀ c < n, ∀ d ∈ adj c, d < n) (t : ℕ) :
    (marksAt adj st t).1 = [] ∨ t ≤ ((Finset.range n).filter fun c => (marksAt adj st t).Done c).card := by
  induction t with
  | zero => exact .inr (Nat.zero_le _)
  | succ t ih =>
    rw [marksAt_succ]
    have hinv := marksAt_inv (adj := adj) hst hadj t
    generalize marksAt adj st t = s at *
    cases hh : s.1.head? with
    | none =>
      left
      unfold sstep
      rw [hh]
      exact List.head?_eq_none_iff.1 hh
    | some a =>
      right
      obtain ⟨h1, h2, h3⟩ := (searchInv_step hadj hinv).2 a hh
      have h4 : t ≤ ((Finset.range n).filter fun c => s.Done c).card := by
        rcases ih with h | h
        · rw [h] at hh; cases hh
        · exact h
      have h5 : ((Finset.range n).filter fun c => (sstep adj s).Done c) =
          insert a.1 ((Finset.range n).filter fun c => s.Done c) := by
        ext c
        rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, h3, Finset.mem_range]
        constructor
        · rintro ⟨h6, h7 | h7⟩
          · exact .inr ⟨h6, h7⟩
          · exact .inl h7
        · rintro (rfl | h6)
          · exact ⟨h2, .inr rfl⟩
          · exact ⟨h6.1, .inl h6.2⟩
      rw [h5, Finset.card_insert_of_notMem fun h => h1 (Finset.mem_filter.1 h).2]
      exact Nat.succ_le_succ h4

/-- **The search is correct.** -/
theorem search_iff (hst : ∀ c ∈ st, c < n) (hadj : ∀ c < n, ∀ d ∈ adj c, d < n) (c : ℕ) :
    search n adj st c = true ↔ ∃ a ∈ st, Relation.ReflTransGen (fun a b => b ∈ adj a) a c := by
  classical
  have hinv := marksAt_inv (adj := adj) hst hadj n
  have hempty : (marksAt adj st n).1 = [] := by
    rcases marksAt_progress (adj := adj) hst hadj n with h | h
    · exact h
    · rw [List.eq_nil_iff_forall_not_mem]
      rintro ⟨d, u⟩ hd
      have h1 : ((Finset.range n).filter fun c => (marksAt adj st n).Done c) = Finset.range n :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range]; exact h)
      have h2 := Finset.mem_range.2 (hinv.lt d (hinv.sub d hd))
      rw [← h1] at h2
      exact (Finset.mem_filter.1 h2).2.2 hd
  change (keyedFind (marksAt adj st n).2 c).isSome = true ↔ _
  rw [isSome_find hinv.keyed.2]
  refine ⟨hinv.sound c, ?_⟩
  rintro ⟨a, ha, hr⟩
  induction hr with
  | refl => exact hinv.start a ha
  | tail _ hbc ih => exact hinv.closed _ ⟨ih, by rw [hempty]; exact List.not_mem_nil⟩ _ hbc

/-! ## The program -/

theorem keyed_length_le {V : Type*} {T : List (ℕ × V)} (h : IsKeyed T) {n : ℕ} (hlt : ∀ a ∈ T, a.1 < n) :
    T.length ≤ n := by
  have h1 : (T.map Prod.fst).Nodup := (List.pairwise_map.2 h).imp fun h => ne_of_lt h
  have h2 := (h1.subperm (l₂ := List.range n) fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact List.mem_range.2 (hlt b hb)).length_le
  simpa using h2

theorem SearchInv.length_le {s : Marks} (h : SearchInv n adj st s) : s.1.length ≤ n ∧ s.2.length ≤ n :=
  ⟨keyed_length_le h.keyed.1 fun a ha => h.lt _ (h.sub a.1 ha), keyed_length_le h.keyed.2 fun a ha => h.lt a.1 ha⟩

open scoped Classical in
/-- The cost of the vertices that are not done. -/
noncomputable def openCost (n : ℕ) (adj : ℕ → List ℕ) (s : Marks) : ℕ :=
  ∑ c ∈ (Finset.range n).filter fun c => ¬s.Done c, ((adj c).length + 1)

/-- The cost of a pass. -/
def passCost (adj : ℕ → List ℕ) (s : Marks) : ℕ := s.1.head?.elim 0 fun a => (adj a.1).length

theorem openCost_step (hadj : ∀ c < n, ∀ d ∈ adj c, d < n) {s : Marks} (h : SearchInv n adj st s) :
    passCost adj s + 1 + openCost n adj (sstep adj s) ≤ openCost n adj s + 1 := by
  classical
  have h1 := (searchInv_step hadj h).2
  unfold passCost
  cases hh : s.1.head? with
  | none =>
    have : sstep adj s = s := by unfold sstep; rw [hh]; rfl
    rw [this, Option.elim_none]; omega
  | some a =>
    obtain ⟨h2, h3, h4⟩ := h1 a hh
    rw [Option.elim_some]
    have h5 : ((Finset.range n).filter fun c => ¬s.Done c) =
        insert a.1 ((Finset.range n).filter fun c => ¬(sstep adj s).Done c) := by
      ext c
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, h4, Finset.mem_range]
      by_cases hc : c = a.1
      · subst hc; simp [h2, h3]
      · simp [hc]
    have h6 : a.1 ∉ (Finset.range n).filter fun c => ¬(sstep adj s).Done c := by
      rw [Finset.mem_filter, h4]; simp
    unfold openCost
    rw [h5, Finset.sum_insert h6]
    omega

theorem openCost_le (s : Marks) : openCost n adj s ≤ ((tab n adj).map List.length).sum + n := by
  classical
  refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  congr 1
  unfold tab
  rw [List.map_map]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem range_split {n y : ℕ} {p q : List ℕ} (h : List.range n = p ++ y :: q) :
    p = List.range p.length ∧ y = p.length ∧ p.length < n := by
  have h0 : p.length < n := by
    have := congrArg List.length h
    simp at this; omega
  have h1 := congrArg (List.take p.length) h
  rw [List.take_range, List.take_left, min_eq_left h0.le] at h1
  have h2 := congrArg (fun l => l[p.length]?) h
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h2
  rw [List.getElem?_range h0] at h2
  exact ⟨h1.symm, (Option.some.inj h2).symm, h0⟩

section Program

variable {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ}

/-- **The search.** -/
theorem Lin.searched {n : X → ℕ} {adj : X → ℕ → List ℕ} {st : X → List ℕ}
    (hn : Lin A .nat n dom ℓ N (k + 1))
    (hadj : Lin A Layout.nat.list.list (fun x => tab (n x) (adj x)) dom ℓ N (k + 1))
    (hst : Lin A Layout.nat.list st dom ℓ N (k + 1)) (K : ℕ) (hnN : ∀ x, dom x → n x ≤ K * (N x + 1))
    (hadjN : ∀ x, dom x → ((tab (n x) (adj x)).map List.length).sum ≤ K * (N x + 1))
    (hstN : ∀ x, dom x → (st x).length ≤ K * (N x + 1)) (hnb : Bnd dom ℓ n)
    (hadjlt : ∀ x, dom x → ∀ c < n x, ∀ d ∈ adj x c, d < n x) (hstlt : ∀ x, dom x → ∀ c ∈ st x, c < n x) :
    Lin A Layout.bool.list (fun x => tab (n x) (search (n x) (adj x) (st x))) dom ℓ N (k + 1) := by
  obtain ⟨D, tnil, tfind, tins, tera, thead, -⟩ := exists_tree Layout.unit
  -- one vertex
  have hpush : ∀ {Y : Type} {A' : Layout Y} {dom' : Y → Prop} {ℓ' : Y → ℕ} {s : Y → Marks} {d : Y → ℕ},
      Lin A' (D.prod D) s dom' ℓ' (fun _ => 0) (k + 1) → Lin A' .nat d dom' ℓ' (fun _ => 0) (k + 1) →
      (∀ y, dom' y → (s y).Keyed) → Bnd dom' ℓ' (fun y => (s y).1.length) →
      Bnd dom' ℓ' (fun y => (s y).2.length) →
      Lin A' (D.prod D) (fun y => push (s y) (d y)) dom' ℓ' (fun _ => 0) (k + 1) := by
    intro Y A' dom' ℓ' s d hs hd hk h1 h2
    have hu : Lin A' Layout.unit (fun _ => ()) dom' ℓ' (fun _ => 0) (k + 1) :=
      Lin.of_zero (Computes.rewire (B := .unit) ℓ' Fin.elim0 fun _ _ _ _ _ => trivial)
    refine Lin.cases (H := fun p => s p.1) () (tfind hs.snd hd (fun y hy => (hk y hy).2) h2) (Lin.sub (Lin.pair
      (tins hs.fst hd hu (fun y hy => (hk y hy).1) h1) (tins hs.snd hd hu (fun y hy => (hk y hy).2) h2))
      fun _ h => h.1) ?_
    exact hs.lift₀ fun _ h => h.1
  -- a list of vertices
  have hfold : ∀ {Y : Type} {A' : Layout Y} {dom' : Y → Prop} {ℓ' N' n' : Y → ℕ} {s : Y → Marks} {l : Y → List ℕ},
      Lin A' (D.prod D) s dom' ℓ' N' (k + 1) → Lin A' Layout.nat.list l dom' ℓ' N' (k + 1) →
      Bnd dom' ℓ' n' → (∀ y, dom' y → (s y).Keyed) → (∀ y, dom' y → ∀ c, (c, ()) ∈ (s y).1 → c < n' y) →
      (∀ y, dom' y → ∀ c, (c, ()) ∈ (s y).2 → c < n' y) → (∀ y, dom' y → ∀ c ∈ l y, c < n' y) → ∀ K,
      (∀ y, dom' y → (l y).length ≤ K * (N' y + 1)) →
      Lin A' (D.prod D) (fun y => (l y).foldl push (s y)) dom' ℓ' N' (k + 1) := by
    intro Y A' dom' ℓ' N' n' s l hs hl hb hk h1 h2 h3 K hK
    let dom₂ : Y × Marks × ℕ → Prop := fun p => dom' p.1 ∧ p.2.1.Keyed ∧ p.2.1.1.length ≤ n' p.1 ∧
      p.2.1.2.length ≤ n' p.1
    have hb' : Bnd dom₂ (fun p => ℓ' p.1) fun p => n' p.1 := hb.lift (p := Prod.fst) fun _ h => h.1
    refine Lin.fold' (S := D.prod D) (B := .nat) (dom' := dom₂) (f := fun p => push p.2.1 p.2.2) hs hl
      (hpush Lin.arg.fst Lin.arg.snd (fun _ h => h.2.1) (hb'.of_le fun _ h => h.2.2.1)
        (hb'.of_le fun _ h => h.2.2.2)) K (fun y hy p d q e => ?_) hK
    obtain ⟨g1, g2, g3⟩ := foldl_push_spec p (hk y hy)
    have hp : ∀ c ∈ p, c < n' y := fun c hc => h3 y hy c (by rw [e]; exact List.mem_append_left _ hc)
    refine ⟨hy, g1, keyed_length_le g1.1 fun a ha => ?_, keyed_length_le g1.2 fun a ha => ?_⟩
    · rcases (g3 a.1).1 ha with h | h
      · exact h1 y hy _ h
      · exact hp _ h.1
    · rcases (g2 a.1).1 ha with h | h
      · exact h2 y hy _ h
      · exact hp _ h
  -- the start
  have hstart : Lin A (D.prod D) (fun x => (st x).foldl push ([], [])) dom ℓ N (k + 1) :=
    hfold (s := fun _ => ([], [])) (tnil.pair tnil) hst hnb (fun _ _ => ⟨isKeyed_nil, isKeyed_nil⟩)
      (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ _ _ h => absurd h List.not_mem_nil) hstlt K hstN
  -- all passes
  have hmarks : Lin A (D.prod D) (fun x => marks (n x) (adj x) (st x)) dom ℓ N (k + 1) := by
    refine hn.bring (hadj.left.bring ?_)
    let dom₂ : X × Marks × ℕ → Prop := fun p => dom p.1 ∧ SearchInv (n p.1) (adj p.1) (st p.1) p.2.1
    have hb : Bnd dom₂ (fun p => ℓ p.1) fun p => n p.1 := hnb.lift (p := Prod.fst) fun _ h => h.1
    refine Lin.fold (S := D.prod D) (B := .nat) (dom' := dom₂) (f := fun p => sstep (adj p.1) p.2.1)
      (N' := fun p => passCost (adj p.1) p.2.1) hstart.left.left
      ((hn.range K hnN).left.left) ?_ (fun x => openCost (n x) (adj x)) 1 (3 * K) (fun x hx p y q e => ?_)
      fun x hx => ?_
    · -- one pass
      have hs := (Lin.arg (A := both (both A (Layout.nat.comap n)) (Layout.nat.list.list.comap fun x => tab (n x)
        (adj x))) (B := (D.prod D).prod .nat) (dom' := dom₂) (ℓ' := fun p => ℓ p.1)
        (N' := fun p => passCost (adj p.1) p.2.1) (k := k + 1)).fst
      refine Lin.cases (H := fun p => (adj p.1.1 p.2.1).foldl push (keyedErase p.1.2.1.1 p.2.1, p.1.2.1.2)) (0, ())
        (thead hs.fst (fun _ h => h.2.keyed.1) (hb.of_le fun _ h => h.2.length_le.1)) (hs.sub fun _ h => h.1) ?_
      let dom₃ : (X × Marks × ℕ) × ℕ × Unit → Prop := fun p => dom₂ p.1 ∧ p.1.2.1.1.head? = Option.some p.2
      have hb3 : Bnd dom₃ (fun p => ℓ p.1.1) fun p => n p.1.1 := hb.lift (p := Prod.fst) fun _ h => h.1
      have hs3 := hs.lift (B := Layout.nat.prod .unit) (dom' := dom₃) (N' := fun p => passCost (adj p.1.1) p.1.2.1)
        (fun _ h => h.1) fun _ _ => le_rfl
      have hlt3 : ∀ p, dom₃ p → p.2.1 < n p.1.1 := fun p h => h.1.2.lt _ (h.1.2.sub _ (head_mem h.2))
      refine hfold (n' := fun p => n p.1.1) (s := fun p => (keyedErase p.1.2.1.1 p.2.1, p.1.2.1.2))
        (l := fun p => adj p.1.1 p.2.1) (dom' := dom₃)
        (Lin.pair (tera hs3.fst Lin.arg.fst (fun _ h => h.1.2.keyed.1) (hb3.of_le fun _ h => h.1.2.length_le.1))
          hs3.snd) (Lin.read (n := fun p : (X × Marks × ℕ) × ℕ × Unit => n p.1.1) (f := fun p : (X × Marks × ℕ) × ℕ × Unit => adj p.1.1) [] (by stored) Lin.arg.fst hlt3) hb3
        (fun p h => ⟨isKeyed_erase h.1.2.keyed.1 _, h.1.2.keyed.2⟩)
        (fun p h c hc => h.1.2.lt _ (h.1.2.sub _ (List.mem_filter.1 hc).1)) (fun p h c hc => h.1.2.lt _ hc)
        (fun p h c hc => hadjlt _ h.1.1 _ (hlt3 p h) c hc) 1 fun p h => ?_
      have : passCost (adj p.1.1) p.1.2.1 = (adj p.1.1 p.2.1).length := by
        unfold passCost; rw [h.2]; rfl
      rw [this]; omega
    · obtain ⟨h1, -, -⟩ := range_split e
      have h2 := marksAt_inv (adj := adj x) (hstlt x hx) (hadjlt x hx) p.length
      unfold marksAt at h2
      rw [← h1] at h2
      exact ⟨⟨hx, h2⟩, openCost_step (hadjlt x hx) h2⟩
    · rw [List.length_range]
      have h1 := openCost_le (n := n x) (adj := adj x) ((st x).foldl push ([], []))
      have h2 := hadjN x hx
      have h3 := hnN x hx
      have h4 : 3 * K * (N x + 1) = K * (N x + 1) + K * (N x + 1) + K * (N x + 1) := by ring
      omega
  -- the answers
  refine hmarks.snd.bring (Lin.table' (f := fun x => search (n x) (adj x) (st x)) hn.left ?_ K hnN)
  have h1 : Lin ((both A (D.comap fun x => (marks (n x) (adj x) (st x)).2)).prod .nat) (Layout.unit.option)
      (fun p => keyedFind (marks (n p.1) (adj p.1) (st p.1)).2 p.2) (fun p => dom p.1 ∧ p.2 < n p.1)
      (fun p => ℓ p.1) (fun _ => 0) (k + 1) := by
    refine tfind (by stored) Lin.arg (fun p hp => ?_) ((hnb.lift (p := Prod.fst) fun _ h => h.1).of_le
      fun p hp => ?_)
    · exact (marksAt_inv (adj := adj p.1) (hstlt _ hp.1) (hadjlt _ hp.1) (n p.1)).keyed.2
    · exact (marksAt_inv (adj := adj p.1) (hstlt _ hp.1) (hadjlt _ hp.1) (n p.1)).length_le.2
  exact (Lin.cases (H := fun _ => true) () h1 (Lin.boolConst false) (Lin.boolConst true)).congr (fun _ h => h)
    fun p _ => by
      unfold search
      cases keyedFind (marks (n p.1) (adj p.1) (st p.1)).2 p.2 <;> rfl

end Program

end SplitProgram

end MinCostFlowRandomizedNearLinear
