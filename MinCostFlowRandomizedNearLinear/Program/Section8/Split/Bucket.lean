module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Calculus

/-!
# Grouping by a key (for Lemma 8.7)

`bucket l qs` lists for every key `q` in `qs` the values of `l` with the key `q`, in the order of `l`. The
paper uses bucket sort for this. We sort with a search tree. The groups are slices of one sorted array, so
a query takes only `O(ℓ)`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

variable {X Y Z V : Type*}

/-- For every key in `qs` the values of `l` with this key. -/
def bucket (l : List (ℕ × Y)) (qs : List ℕ) : List (List Y) :=
  qs.map fun q => (l.filter fun a => decide (a.1 = q)).map Prod.snd

/-! ## Lists that are sorted by a key -/

theorem split_sorted (key : Y → ℕ) (q : ℕ) : ∀ l : List Y, (l.Pairwise fun a b => key a ≤ key b) →
    l = (l.filter fun a => decide (key a < q)) ++ ((l.filter fun a => decide (key a = q)) ++
      l.filter fun a => decide (q < key a))
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    have ih := split_sorted key q l h.2
    rcases lt_trichotomy (key a) q with h1 | h1 | h1
    · have h2 : ¬key a = q := by omega
      have h3 : ¬q < key a := by omega
      simp only [List.filter_cons, h1, h2, h3, decide_true, decide_false, ite_true, List.cons_append]
      exact congrArg (a :: ·) (by simpa using ih)
    · have h2 : ¬key a < q := by omega
      have h3 : ¬q < key a := by omega
      have h4 : (l.filter fun a => decide (key a < q)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by have := h.1 b hb; simp; omega
      rw [h4] at ih
      simp only [List.filter_cons, h1, h4, lt_irrefl, decide_true, decide_false, ite_true]
      simpa using ih
    · have h2 : ¬key a < q := by omega
      have h3 : ¬key a = q := by omega
      have h4 : (l.filter fun a => decide (key a < q)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by have := h.1 b hb; simp; omega
      have h5 : (l.filter fun a => decide (key a = q)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by have := h.1 b hb; simp; omega
      rw [h4, h5] at ih
      simp only [List.filter_cons, h1, h2, h3, h4, h5, decide_true, decide_false, ite_true]
      simpa using ih

theorem slice_sorted (key : Y → ℕ) (q : ℕ) (l : List Y) (h : l.Pairwise fun a b => key a ≤ key b) :
    (l.drop (l.countP fun a => decide (key a < q))).take
      ((l.countP fun a => decide (key a ≤ q)) - l.countP fun a => decide (key a < q)) =
      l.filter fun a => decide (key a = q) := by
  have h1 := split_sorted key q l h
  have h2 : (l.countP fun a => decide (key a ≤ q)) = (l.countP fun a => decide (key a < q)) +
      (l.filter fun a => decide (key a = q)).length := by
    rw [← List.countP_eq_length_filter]
    clear h1 h
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.countP_cons, ih]
      rcases lt_trichotomy (key a) q with h1 | h1 | h1
      · simp [h1, h1.le, h1.ne]; omega
      · simp [h1]; omega
      · simp [h1.not_ge, h1.not_gt, h1.ne']
  rw [h2, Nat.add_sub_cancel_left]
  have h3 : l.drop (l.countP fun a => decide (key a < q)) =
      (l.filter fun a => decide (key a = q)) ++ l.filter fun a => decide (q < key a) := by
    conv_lhs => rw [h1]
    exact List.drop_left' (by rw [← h1, List.countP_eq_length_filter])
  rw [h3, List.take_left]

/-! ## Lists with keys -/

theorem isKeyed_insert {T : List (ℕ × V)} (h : IsKeyed T) (k : ℕ) (v : V) : IsKeyed (keyedInsert T k v) := by
  unfold IsKeyed keyedInsert at *
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨fun b hb => ?_, h.filter _⟩, fun a ha b hb => ?_⟩
  · simpa using (List.mem_filter.1 hb).2
  · have h1 : a.1 < k := by simpa using (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · have h2 : k < b.1 := by simpa using (List.mem_filter.1 hb).2
      exact h1.trans h2

theorem isKeyed_erase {T : List (ℕ × V)} (h : IsKeyed T) (k : ℕ) : IsKeyed (keyedErase T k) :=
  List.Pairwise.filter _ h

theorem isKeyed_nil : IsKeyed ([] : List (ℕ × V)) := List.Pairwise.nil

theorem keyedFind_nil (k : ℕ) : keyedFind ([] : List (ℕ × V)) k = none := rfl

theorem mem_insert {T : List (ℕ × V)} {k : ℕ} {v : V} {a : ℕ × V} :
    a ∈ keyedInsert T k v ↔ a = (k, v) ∨ a ∈ T ∧ a.1 ≠ k := by
  unfold keyedInsert
  simp only [List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq]
  constructor
  · rintro (h | h | h)
    · exact .inr ⟨h.1, h.2.ne⟩
    · exact .inl h
    · exact .inr ⟨h.1, h.2.ne'⟩
  · rintro (h | h)
    · exact .inr (.inl h)
    · rcases lt_or_gt_of_ne h.2 with h1 | h1
      · exact .inl ⟨h.1, h1⟩
      · exact .inr (.inr ⟨h.1, h1⟩)

theorem length_insert_le (T : List (ℕ × V)) (k : ℕ) (v : V) : (keyedInsert T k v).length ≤ T.length + 1 := by
  unfold keyedInsert
  rw [List.length_append, List.length_cons]
  have h : ∀ l : List (ℕ × V), (l.filter fun a => decide (a.1 < k)).length +
      (l.filter fun a => decide (k < a.1)).length ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons]
      split_ifs with h1 h2 h2
      · simp at h1 h2; omega
      all_goals simp only [List.length_cons]; omega
  have := h T
  omega

/-- The value of a key. -/
theorem keyedFind_eq_some {T : List (ℕ × V)} (h : IsKeyed T) {k : ℕ} {v : V} :
    keyedFind T k = some v ↔ (k, v) ∈ T := by
  unfold keyedFind
  induction T with
  | nil => simp
  | cons a T ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [List.find?_cons]
    by_cases h3 : a.1 = k
    · subst h3
      simp only [beq_self_eq_true, Option.map_some, Option.some_inj, List.mem_cons]
      constructor
      · rintro rfl; exact .inl rfl
      · rintro (h4 | h4)
        · rw [← h4]
        · exact absurd (h1 _ h4) (lt_irrefl _)
    · have h4 : (a.1 == k) = false := by simpa using h3
      rw [h4]
      simp only [List.mem_cons]
      rw [ih h2]
      constructor
      · exact .inr
      · rintro (h5 | h5)
        · exact absurd (by rw [← h5]) h3
        · exact h5

theorem keyedFind_insert {T : List (ℕ × V)} (h : IsKeyed T) (k : ℕ) (v : V) (k' : ℕ) :
    keyedFind (keyedInsert T k v) k' = if k' = k then some v else keyedFind T k' := by
  ext v'
  rw [keyedFind_eq_some (isKeyed_insert h k v), mem_insert]
  split_ifs with h1
  · subst h1
    simp [eq_comm]
  · rw [keyedFind_eq_some h]
    simp [h1]

theorem keyedFind_erase {T : List (ℕ × V)} (h : IsKeyed T) (k k' : ℕ) :
    keyedFind (keyedErase T k) k' = if k' = k then none else keyedFind T k' := by
  ext v'
  rw [keyedFind_eq_some (isKeyed_erase h k)]
  unfold keyedErase
  rw [List.mem_filter]
  split_ifs with h1
  · simp [h1]
  · rw [keyedFind_eq_some h]
    simp [h1]

theorem keyBits_le {T : List (ℕ × V)} {n : ℕ} (h : T.length ≤ n) : keyBits T ≤ Nat.size n :=
  Nat.size_le_size h

/-! ## Sorting the list -/

/-- One pass of the loop that puts the list into a search tree. The keys are the old key, followed by the
position in `s` binary digits. -/
def sortStep (s : ℕ) (st : ℕ × List (ℕ × Y)) (a : ℕ × Y) : ℕ × List (ℕ × Y) :=
  (st.1 + 1, keyedInsert st.2 (a.1 * 2 ^ s + st.1) a.2)

/-- What the loop has made of the first entries `p`. -/
structure SortInv (s : ℕ) (p : List (ℕ × Y)) (st : ℕ × List (ℕ × Y)) : Prop where
  pos : st.1 = p.length
  keyed : IsKeyed st.2
  low : ∀ a ∈ st.2, a.1 % 2 ^ s < p.length
  length_le : st.2.length ≤ p.length
  group : ∀ q, (st.2.filter fun a => decide (a.1 / 2 ^ s = q)).map Prod.snd =
    (p.filter fun a => decide (a.1 = q)).map Prod.snd

theorem sortInv (s : ℕ) (p : List (ℕ × Y)) (h : p.length < 2 ^ s) :
    SortInv s p (p.foldl (sortStep s) (0, [])) := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨rfl, isKeyed_nil, by simp, le_rfl, by simp⟩
  | append_singleton p a ih =>
    rw [List.length_append, List.length_singleton] at h
    have ih := ih (by omega)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize p.foldl (sortStep s) (0, []) = st at ih
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨i, T⟩ := st
    dsimp only at h1 h2 h3 h4 h5
    subst h1
    have hdiv : (a.1 * 2 ^ s + p.length) / 2 ^ s = a.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (a.1 * 2 ^ s + p.length) % 2 ^ s = p.length := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by simp [sortStep], isKeyed_insert h2 _ _, fun b hb => ?_, ?_, fun q => ?_⟩
    · rw [List.length_append, List.length_singleton]
      rcases mem_insert.1 hb with rfl | hb
      · dsimp only; rw [hmod]; omega
      · have := h3 b hb.1; omega
    · rw [List.length_append, List.length_singleton]
      exact (length_insert_le _ _ _).trans (Nat.succ_le_succ (by assumption))
    · rw [List.filter_append, List.map_append, ← h5 q]
      have hs := split_sorted (fun b : ℕ × Y => b.1) (a.1 * 2 ^ s + p.length) T (h2.imp fun h => h.le)
      change ((keyedInsert T _ a.2).filter _).map _ = _
      unfold keyedInsert
      rw [List.filter_append, List.filter_cons, List.map_append]
      dsimp only
      rw [hdiv]
      by_cases hq : a.1 = q
      · -- all old keys of this group are smaller
        have hlt : ∀ b ∈ T, b.1 / 2 ^ s = q → b.1 < a.1 * 2 ^ s + p.length := fun b hb hbq => by
          have h6 := h3 b hb
          have h7 := Nat.div_add_mod b.1 (2 ^ s)
          rw [hbq, ← hq, Nat.mul_comm] at h7
          omega
        have e1 : ((T.filter fun b => decide (b.1 < a.1 * 2 ^ s + p.length)).filter fun b =>
            decide (b.1 / 2 ^ s = q)) = T.filter fun b => decide (b.1 / 2 ^ s = q) := by
          rw [List.filter_filter]
          refine List.filter_congr fun b hb => ?_
          by_cases h6 : b.1 / 2 ^ s = q
          · simp [h6, hlt b hb h6]
          · simp [h6]
        have e2 : ((T.filter fun b => decide (a.1 * 2 ^ s + p.length < b.1)).filter fun b =>
            decide (b.1 / 2 ^ s = q)) = [] := by
          rw [List.filter_filter]
          refine List.filter_eq_nil_iff.2 fun b hb => ?_
          by_cases h6 : b.1 / 2 ^ s = q
          · have := hlt b hb h6
            simp; omega
          · simp [h6]
        rw [e1, e2]
        simp [hq]
      · have e1 : ((T.filter fun b => decide (b.1 = a.1 * 2 ^ s + p.length)).filter fun b =>
            decide (b.1 / 2 ^ s = q)) = [] := by
          rw [List.filter_filter]
          refine List.filter_eq_nil_iff.2 fun b _ => ?_
          by_cases h6 : b.1 = a.1 * 2 ^ s + p.length
          · rw [h6, hdiv]; simp [hq]
          · simp [h6]
        conv_rhs => rw [hs]
        rw [List.filter_append, List.filter_append, e1]
        simp [hq]

/-! ## The places of the groups -/

/-- One pass of the loop that finds the first and the last place of every key in a sorted list. -/
def placeStep (st : ℕ × List (ℕ × ℕ × ℕ)) (q : ℕ) : ℕ × List (ℕ × ℕ × ℕ) :=
  (st.1 + 1, keyedInsert st.2 q ((keyedFind st.2 q).elim (st.1, st.1 + 1) fun y => (y.1, st.1 + 1)))

/-- What the loop has made of the first keys `p`. -/
structure PlaceInv (p : List ℕ) (st : ℕ × List (ℕ × ℕ × ℕ)) : Prop where
  pos : st.1 = p.length
  keyed : IsKeyed st.2
  length_le : st.2.length ≤ p.length
  find : ∀ q, keyedFind st.2 q = if q ∈ p then
    some (p.countP fun a => decide (a < q), p.countP fun a => decide (a ≤ q)) else none

theorem placeInv (p : List ℕ) (h : p.Pairwise (· ≤ ·)) : PlaceInv p (p.foldl placeStep (0, [])) := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨rfl, isKeyed_nil, le_rfl, fun q => by simp [keyedFind_nil]⟩
  | append_singleton p a ih =>
    rw [List.pairwise_append] at h
    have ih := ih h.1
    have hle : ∀ b ∈ p, b ≤ a := fun b hb => h.2.2 b hb a (List.mem_singleton_self a)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize p.foldl placeStep (0, []) = st at ih
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨i, T⟩ := st
    dsimp only at h1 h2 h3 h4
    subst h1
    refine ⟨by simp [placeStep], isKeyed_insert h2 _ _, ?_, fun q => ?_⟩
    · rw [List.length_append, List.length_singleton]
      exact (length_insert_le _ _ _).trans (Nat.succ_le_succ (by assumption))
    · change keyedFind (keyedInsert T a _) q = _
      rw [keyedFind_insert h2, h4, h4]
      by_cases hq : q = a
      · subst hq
        have e1 : (p.countP fun b => decide (b ≤ q)) = p.length :=
          List.countP_eq_length.2 fun b hb => by simpa using hle b hb
        by_cases hm : q ∈ p
        · simp [hm, List.countP_append, e1]
        · have e2 : (p.countP fun b => decide (b < q)) = p.length :=
            List.countP_eq_length.2 fun b hb => by
              have h5 : b ≠ q := fun h => hm (h ▸ hb)
              have := hle b hb
              simp; omega
          simp [hm, List.countP_append, e1, e2]
      · by_cases hm : q ∈ p
        · have h5 : ¬a < q := (hle q hm).not_gt
          have h6 : ¬a ≤ q := by omega
          simp [hq, hm, List.countP_append, h5, h6]
        · simp [hq, hm]

/-- The groups as slices of the sorted list. -/
theorem slices_eq (l : List (ℕ × Y)) (qs : List ℕ) {s : ℕ} (hs : l.length < 2 ^ s) :
    let S := (l.foldl (sortStep s) (0, [])).2
    let T := ((S.map fun a => a.1 / 2 ^ s).foldl placeStep (0, [])).2
    (qs.map fun q => (keyedFind T q).elim [] fun y => ((S.map Prod.snd).drop y.1).take (y.2 - y.1)) =
      bucket l qs := by
  intro S T
  have h1 := sortInv s l hs
  have hsort : S.Pairwise fun a b => a.1 / 2 ^ s ≤ b.1 / 2 ^ s :=
    h1.keyed.imp fun h => Nat.div_le_div_right h.le
  have h2 := placeInv (S.map fun a => a.1 / 2 ^ s) (List.pairwise_map.2 hsort)
  refine List.map_congr_left fun q _ => ?_
  rw [h2.find q, ← h1.group q]
  have hcount : ∀ P : ℕ → Bool, (S.map fun a => a.1 / 2 ^ s).countP P = S.countP fun a => P (a.1 / 2 ^ s) :=
    fun P => List.countP_map
  split_ifs with hm
  · have h3 := slice_sorted (fun a : ℕ × Y => a.1 / 2 ^ s) q S hsort
    rw [Option.elim_some, hcount, hcount, ← List.map_drop, ← List.map_take, h3]
  · rw [Option.elim_none]
    symm
    rw [List.map_eq_nil_iff]
    refine List.filter_eq_nil_iff.2 fun a ha => ?_
    have : a.1 / 2 ^ s ≠ q := fun h => hm (List.mem_map.2 ⟨a, ha, h⟩)
    simpa using this

/-! ## The program -/

section Program

/-- The operations of a search tree, on words of `Ω(ℓ)` bits. -/
theorem exists_tree (B : Layout V) : ∃ D : Layout (List (ℕ × V)),
    (∀ {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ}, Lin A D (fun _ => []) dom ℓ N k) ∧
    (∀ {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} {T : X → List (ℕ × V)} {q : X → ℕ},
      Lin A D T dom ℓ N (k + 1) → Lin A .nat q dom ℓ N (k + 1) → (∀ x, dom x → IsKeyed (T x)) →
      Bnd dom ℓ (fun x => (T x).length) → Lin A B.option (fun x => keyedFind (T x) (q x)) dom ℓ N (k + 1)) ∧
    (∀ {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} {T : X → List (ℕ × V)} {q : X → ℕ}
      {v : X → V}, Lin A D T dom ℓ N (k + 1) → Lin A .nat q dom ℓ N (k + 1) → Lin A B v dom ℓ N (k + 1) →
      (∀ x, dom x → IsKeyed (T x)) → Bnd dom ℓ (fun x => (T x).length) →
      Lin A D (fun x => keyedInsert (T x) (q x) (v x)) dom ℓ N (k + 1)) ∧
    (∀ {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} {T : X → List (ℕ × V)} {q : X → ℕ},
      Lin A D T dom ℓ N (k + 1) → Lin A .nat q dom ℓ N (k + 1) → (∀ x, dom x → IsKeyed (T x)) →
      Bnd dom ℓ (fun x => (T x).length) → Lin A D (fun x => keyedErase (T x) (q x)) dom ℓ N (k + 1)) ∧
    (∀ {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} {T : X → List (ℕ × V)},
      Lin A D T dom ℓ N (k + 1) → (∀ x, dom x → IsKeyed (T x)) → Bnd dom ℓ (fun x => (T x).length) →
      Lin A (Layout.prod .nat B).option (fun x => (T x).head?) dom ℓ N (k + 1)) ∧
    (∀ {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} {T : X → List (ℕ × V)},
      Lin A D T dom ℓ N (k + 1) → (∀ x, dom x → IsKeyed (T x)) → Bnd dom ℓ (fun x => (T x).length) →
      (∃ K, ∀ x, dom x → (T x).length ≤ K * (N x + 1)) →
      Lin A (Layout.prod .nat B).list T dom ℓ N (k + 1)) := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := exists_searchTree B
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X A dom ℓ N k
    exact Lin.comp₀ (dom' := fun _ => True) h1 (Lin.of_zero (Computes.rewire (B := .unit) (F := fun _ => ()) ℓ
      Fin.elim0 fun _ _ _ _ _ => trivial)) fun _ _ => trivial
  · intro X A dom ℓ N k T q hT hq hk hb
    exact Lin.op (F := fun x => (T x, q x)) h2 (hT.pair hq) hk hb.size_le fun _ _ => le_rfl
  · intro X A dom ℓ N k T q v hT hq hv hk hb
    exact Lin.op (F := fun x => (T x, q x, v x)) h3 (hT.pair (hq.pair hv)) hk hb.size_le fun _ _ => le_rfl
  · intro X A dom ℓ N k T q hT hq hk hb
    exact Lin.op (F := fun x => (T x, q x)) h4 (hT.pair hq) hk hb.size_le fun _ _ => le_rfl
  · intro X A dom ℓ N k T hT hk hb
    exact Lin.op h5 hT hk hb.size_le fun _ _ => le_rfl
  · intro X A dom ℓ N k T hT hk hb hN
    obtain ⟨K, hK⟩ := hN
    obtain ⟨K', hK'⟩ := hb.size_le
    have h7 : Lin D (Layout.prod .nat B).list (fun l => l) IsKeyed keyBits List.length (k + 1) :=
      h6.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun l _ => by
        have : l.length + 1 ≤ (l.length + 1) * (keyBits l + 1) ^ (k + 1) :=
          Nat.le_mul_of_pos_right _ (by positivity)
        omega
    exact Lin.comp (F := T) (G := fun l => l) h7 hT hk (K + K') (fun x hx => (hK' x hx).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
      fun x hx => (hK x hx).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

variable {X Y : Type} {A : Layout X} {B : Layout Y} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ}

theorem Lin.sort {l : X → List (ℕ × Y)} (hl : Lin A (Layout.prod .nat B).list l dom ℓ N (k + 1))
    (K : ℕ) (hlen : ∀ x, dom x → (l x).length ≤ K * (N x + 1)) (hb : Bnd dom ℓ fun x => (l x).length)
    (hkey : Bnd (fun p : X × (ℕ × Y) => dom p.1 ∧ p.2 ∈ l p.1) (fun p => ℓ p.1) fun p => p.2.1) :
    Lin A (Layout.prod .nat B).list
      (fun x => ((l x).foldl (sortStep (Nat.size (l x).length)) (0, [])).2) dom ℓ N (k + 1) := by
  obtain ⟨D, tnil, -, tins, -, -, tlist⟩ := exists_tree B
  have hs : Lin A .nat (fun x => Nat.size (l x).length) dom ℓ N (k + 1) := hl.length.size hb
  have hinv : ∀ x p q, l x = p ++ q →
      SortInv (Nat.size (l x).length) p (p.foldl (sortStep (Nat.size (l x).length)) (0, [])) :=
    fun x p q e => sortInv _ _ (lt_of_le_of_lt (by rw [e]; simp) (Nat.lt_size_self _))
  refine tlist (Lin.snd (B := .nat) ?_) (fun x hx => (hinv x (l x) [] (by simp)).keyed)
    (hb.of_le fun x hx => (hinv x (l x) [] (by simp)).length_le)
    ⟨K, fun x hx => (hinv x (l x) [] (by simp)).length_le.trans (hlen x hx)⟩
  refine Lin.bring hs ?_
  let dom' : X × (ℕ × List (ℕ × Y)) × (ℕ × Y) → Prop := fun p =>
    dom p.1 ∧ p.2.2 ∈ l p.1 ∧ p.2.1.1 ≤ (l p.1).length ∧ IsKeyed p.2.1.2 ∧ p.2.1.2.length ≤ (l p.1).length
  refine Lin.fold' (S := Layout.nat.prod D) (B := Layout.nat.prod B) (dom' := dom')
    (f := fun p => sortStep (Nat.size (l p.1).length) p.2.1 p.2.2)
    ((Lin.natConst 0).pair tnil) hl.left ?_ K ?_ hlen
  · have b1 : Bnd dom' (fun p => ℓ p.1) fun p => (l p.1).length := hb.lift (p := Prod.fst) fun _ h => h.1
    have hst := (Lin.arg (A := both A (Layout.nat.comap fun x => Nat.size (l x).length))
      (B := (Layout.nat.prod D).prod (Layout.nat.prod B)) (dom' := dom') (ℓ' := fun p => ℓ p.1)
      (N' := fun _ => 0) (k := k + 1))
    have hsz : Lin ((both A (Layout.nat.comap fun x => Nat.size (l x).length)).prod
        ((Layout.nat.prod D).prod (Layout.nat.prod B))) .nat (fun p => Nat.size (l p.1).length) dom'
        (fun p => ℓ p.1) (fun _ => 0) (k + 1) :=
      Lin.lift (N := fun _ => 0) (Lin.right Lin.here) (fun _ h => h.1) fun _ _ => le_rfl
    have b2 : Bnd dom' (fun p => ℓ p.1) fun p => p.2.1.1 := b1.of_le fun _ h => h.2.2.1
    have b3 : Bnd dom' (fun p => ℓ p.1) fun p => p.2.2.1 :=
      (hkey.lift (p := fun q : X × (ℕ × List (ℕ × Y)) × (ℕ × Y) => (q.1, q.2.2)) fun _ h => ⟨h.1, h.2.1⟩)
    obtain ⟨K₁, hK₁⟩ := b1.size_le
    have b4 : Bnd dom' (fun p => ℓ p.1) fun p => 2 ^ Nat.size (l p.1).length := .pow K₁ hK₁
    exact (hst.fst.fst.add (Lin.natConst 1) b2 (.const 1)).pair
      (tins hst.fst.snd ((hst.snd.fst.shiftLeft hsz b3 ⟨K₁, hK₁⟩).add hst.fst.fst (b3.mul b4) b2)
        hst.snd.snd (fun _ h => h.2.2.2.1) (b1.of_le fun _ h => h.2.2.2.2))
  · intro x hx p y q e
    have h1 := hinv x p (y :: q) e
    have h2 : p.length ≤ (l x).length := by rw [e]; simp
    exact ⟨hx, by dsimp only; rw [e]; simp, h1.pos.trans_le h2, h1.keyed, h1.length_le.trans h2⟩

theorem Lin.places {l : X → List ℕ} (hl : Lin A Layout.nat.list l dom ℓ N (k + 1))
    (K : ℕ) (hlen : ∀ x, dom x → (l x).length ≤ K * (N x + 1)) (hb : Bnd dom ℓ fun x => (l x).length)
    (hsort : ∀ x, dom x → (l x).Pairwise (· ≤ ·)) {D : Layout (List (ℕ × ℕ × ℕ))}
    (tnil : ∀ {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ},
      Lin A D (fun _ => []) dom ℓ N k)
    (tfind : ∀ {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} {T : X → List (ℕ × ℕ × ℕ)}
      {q : X → ℕ}, Lin A D T dom ℓ N (k + 1) → Lin A .nat q dom ℓ N (k + 1) → (∀ x, dom x → IsKeyed (T x)) →
      Bnd dom ℓ (fun x => (T x).length) →
      Lin A (Layout.nat.prod .nat).option (fun x => keyedFind (T x) (q x)) dom ℓ N (k + 1))
    (tins : ∀ {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} {T : X → List (ℕ × ℕ × ℕ)}
      {q : X → ℕ} {v : X → ℕ × ℕ}, Lin A D T dom ℓ N (k + 1) → Lin A .nat q dom ℓ N (k + 1) →
      Lin A (Layout.nat.prod .nat) v dom ℓ N (k + 1) →
      (∀ x, dom x → IsKeyed (T x)) → Bnd dom ℓ (fun x => (T x).length) →
      Lin A D (fun x => keyedInsert (T x) (q x) (v x)) dom ℓ N (k + 1)) :
    Lin A D (fun x => ((l x).foldl placeStep (0, [])).2) dom ℓ N (k + 1) := by
  have hinv : ∀ x p q, dom x → l x = p ++ q → PlaceInv p (p.foldl placeStep (0, [])) :=
    fun x p q hx e => placeInv _ (by have := hsort x hx; rw [e, List.pairwise_append] at this; exact this.1)
  let dom' : X × (ℕ × List (ℕ × ℕ × ℕ)) × ℕ → Prop := fun p =>
    dom p.1 ∧ p.2.1.1 ≤ (l p.1).length ∧ IsKeyed p.2.1.2 ∧ p.2.1.2.length ≤ (l p.1).length
  refine Lin.snd (Lin.fold' (S := Layout.nat.prod D) (B := .nat) (dom' := dom')
    (f := fun p => placeStep p.2.1 p.2.2) ((Lin.natConst 0).pair tnil) hl ?_ K ?_ hlen)
  · have b1 : Bnd dom' (fun p => ℓ p.1) fun p => (l p.1).length := hb.lift (p := Prod.fst) fun _ h => h.1
    have hst := (Lin.arg (A := A) (B := (Layout.nat.prod D).prod .nat) (dom' := dom') (ℓ' := fun p => ℓ p.1)
      (N' := fun _ => 0) (k := k + 1))
    have b2 : Bnd dom' (fun p => ℓ p.1) fun p => p.2.1.1 := b1.of_le fun _ h => h.2.1
    have b3 : Bnd dom' (fun p => ℓ p.1) fun p => p.2.1.2.length := b1.of_le fun _ h => h.2.2.2
    have hsucc := hst.fst.fst.add (Lin.natConst 1) b2 (.const 1)
    refine hsucc.pair (tins hst.fst.snd hst.snd ?_ (fun _ h => h.2.2.1) b3)
    refine Lin.cases (H := fun p => (p.2.1, p.1.2.1.1 + 1)) (0, 0)
      (tfind hst.fst.snd hst.snd (fun _ h => h.2.2.1) b3)
      ((hst.fst.fst.pair hsucc).sub fun _ h => h.1) ?_
    exact Lin.arg.fst.pair (hsucc.lift (fun _ h => h.1) fun _ _ => le_rfl)
  · intro x hx p y q e
    have h1 := hinv x p (y :: q) hx e
    have h2 : p.length ≤ (l x).length := by rw [e]; simp
    exact ⟨hx, h1.pos.trans_le h2, h1.keyed, h1.length_le.trans h2⟩

/-- **Grouping by a key.** -/
theorem Lin.groups {l : X → List (ℕ × Y)} {qs : X → List ℕ}
    (hl : Lin A (Layout.prod .nat B).list l dom ℓ N (k + 1)) (hq : Lin A Layout.nat.list qs dom ℓ N (k + 1))
    (K : ℕ) (hlen : ∀ x, dom x → (l x).length ≤ K * (N x + 1))
    (hqlen : ∀ x, dom x → (qs x).length ≤ K * (N x + 1)) (hb : Bnd dom ℓ fun x => (l x).length)
    (hkey : Bnd (fun p : X × (ℕ × Y) => dom p.1 ∧ p.2 ∈ l p.1) (fun p => ℓ p.1) fun p => p.2.1) :
    Lin A B.list.list (fun x => SplitProgram.bucket (l x) (qs x)) dom ℓ N (k + 1) := by
  obtain ⟨D, tnil, tfind, tins, -, -, -⟩ := exists_tree (Layout.nat.prod .nat)
  let s : X → ℕ := fun x => Nat.size (l x).length
  let S : X → List (ℕ × Y) := fun x => ((l x).foldl (sortStep (s x)) (0, [])).2
  let T : X → List (ℕ × ℕ × ℕ) := fun x => (((S x).map fun a => a.1 / 2 ^ s x).foldl placeStep (0, [])).2
  have hlt : ∀ x, (l x).length < 2 ^ s x := fun x => Nat.lt_size_self _
  have hinv : ∀ x, SortInv (s x) (l x) ((l x).foldl (sortStep (s x)) (0, [])) := fun x => sortInv _ _ (hlt x)
  have hsort : ∀ x, (S x).Pairwise fun a b => a.1 / 2 ^ s x ≤ b.1 / 2 ^ s x := fun x =>
    (hinv x).keyed.imp fun h => Nat.div_le_div_right h.le
  have hSlen : ∀ x, (S x).length ≤ (l x).length := fun x => (hinv x).length_le
  have hpl : ∀ x, PlaceInv ((S x).map fun a => a.1 / 2 ^ s x)
      (((S x).map fun a => a.1 / 2 ^ s x).foldl placeStep (0, [])) := fun x =>
    placeInv _ (List.pairwise_map.2 (hsort x))
  refine (Lin.congr (F := fun x => (qs x).map fun q => (keyedFind (T x) q).elim [] fun y =>
    (((S x).map Prod.snd).drop y.1).take (y.2 - y.1)) ?_ (fun _ h => h)
      fun x _ => (slices_eq (l x) (qs x) (hlt x)).symm)
  have hS : Lin A (Layout.prod .nat B).list S dom ℓ N (k + 1) := hl.sort K hlen hb hkey
  have hSb : Bnd dom ℓ fun x => (S x).length := hb.of_le fun x _ => hSlen x
  have hSmem : ∀ x, ∀ a ∈ S x, ∃ b ∈ l x, a.1 / 2 ^ s x = b.1 := fun x a ha => by
    have h1 : a.2 ∈ ((S x).filter fun b => decide (b.1 / 2 ^ s x = a.1 / 2 ^ s x)).map Prod.snd :=
      List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp⟩, rfl⟩
    rw [(hinv x).group] at h1
    obtain ⟨b, hb, -⟩ := List.mem_map.1 h1
    exact ⟨b, (List.mem_filter.1 hb).1, (by simpa using (List.mem_filter.1 hb).2 : b.1 = _).symm⟩
  obtain ⟨K₁, hK₁⟩ := hb.size_le
  -- the keys of the sorted list
  have hSkey : Bnd (fun p : X × (ℕ × Y) => dom p.1 ∧ p.2 ∈ S p.1) (fun p => ℓ p.1) fun p => p.2.1 := by
    obtain ⟨K₂, hK₂⟩ := hkey
    have h1 : Bnd (fun p : X × (ℕ × Y) => dom p.1 ∧ p.2 ∈ S p.1) (fun p => ℓ p.1) fun p =>
        2 ^ (K₂ * (ℓ p.1 + 1)) * 2 ^ s p.1 :=
      (Bnd.pow K₂ fun _ _ => le_rfl).mul (.pow K₁ fun p h => hK₁ p.1 h.1)
    refine h1.of_le fun p hp => ?_
    obtain ⟨b, hb1, hb2⟩ := hSmem p.1 p.2 hp.2
    have h2 := hK₂ (p.1, b) ⟨hp.1, hb1⟩
    have h3 : p.2.1 / 2 ^ s p.1 < 2 ^ (K₂ * (ℓ p.1 + 1)) := by rw [hb2]; exact h2
    exact ((Nat.div_lt_iff_lt_mul (by positivity)).1 h3).le
  have hs : Lin A .nat s dom ℓ N (k + 1) := hl.length.size hb
  have hSq : ∀ x, dom x → (S x).length ≤ K * (N x + 1) := fun x hx => (hSlen x).trans (hlen x hx)
  have hkeys : Lin A Layout.nat.list (fun x => (S x).map fun a => a.1 / 2 ^ s x) dom ℓ N (k + 1) := by
    refine hs.bring (Lin.map' (f := fun p => p.2.1 / 2 ^ s p.1) hS.left ?_ K hSq)
    exact Lin.arg.fst.shiftRight (Lin.lift (N := fun _ => 0) (Lin.right Lin.here) (fun _ h => h.1)
      fun _ _ => le_rfl) hSkey (Bnd.of_le (.pow K₁ fun p h => hK₁ p.1 h.1) fun _ _ => Nat.lt_two_pow_self.le)
  have hvals : Lin A B.list (fun x => (S x).map Prod.snd) dom ℓ N (k + 1) :=
    Lin.map' (f := fun p => p.2.2) hS Lin.arg.snd K hSq
  have hT : Lin A D T dom ℓ N (k + 1) := hkeys.places K (fun x hx => by rw [List.length_map]; exact hSq x hx)
    (by simpa using hSb) (fun x _ => List.pairwise_map.2 (hsort x)) tnil tfind tins
  -- the queries
  refine hvals.bring (hT.left.bring (Lin.map' (f := fun p => (keyedFind (T p.1) p.2).elim [] fun y =>
    (((S p.1).map Prod.snd).drop y.1).take (y.2 - y.1)) hq.left.left ?_ K hqlen))
  have hTb : ∀ x, (T x).length ≤ (l x).length := fun x =>
    (hpl x).length_le.trans (by rw [List.length_map]; exact hSlen x)
  have hfind : ∀ x q y, keyedFind (T x) q = Option.some y → y.1 ≤ (S x).length ∧ y.2 ≤ (S x).length := by
    intro x q y h
    rw [(hpl x).find] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    have h1 := List.countP_le_length (p := fun a => decide (a < q)) (l := (S x).map fun a => a.1 / 2 ^ s x)
    have h2 := List.countP_le_length (p := fun a => decide (a ≤ q)) (l := (S x).map fun a => a.1 / 2 ^ s x)
    rw [List.length_map] at h1 h2
    exact ⟨h1, h2⟩
  have ht := ((Lin.here (B := D) (F := T) (dom := dom) (ℓ := ℓ) (N := fun _ => 0) (k := k + 1)).right
    (A := both A (B.list.comap fun x => (S x).map Prod.snd))).lift₀ (B := .nat)
      (dom' := fun p => dom p.1 ∧ p.2 ∈ qs p.1) fun _ h => h.1
  have hbT : Bnd (fun p : X × ℕ => dom p.1 ∧ p.2 ∈ qs p.1) (fun p => ℓ p.1) fun p => (T p.1).length :=
    (hb.lift (p := Prod.fst) fun _ h => h.1).of_le fun p _ => hTb p.1
  refine Lin.cases (H := fun p => (((S p.1.1).map Prod.snd).drop p.2.1).take (p.2.2 - p.2.1)) (0, 0)
    (tfind ht Lin.arg (fun p _ => (hpl p.1).keyed) hbT)
    Lin.nil ?_
  have hSb' : Bnd (fun p : (X × ℕ) × ℕ × ℕ => (dom p.1.1 ∧ p.1.2 ∈ qs p.1.1) ∧
      keyedFind (T p.1.1) p.1.2 = Option.some p.2) (fun p => ℓ p.1.1) fun p => (S p.1.1).length :=
    hSb.lift (p := fun q : (X × ℕ) × ℕ × ℕ => q.1.1) fun _ h => h.1.1
  let dom₂ : (X × ℕ) × ℕ × ℕ → Prop := fun p =>
    (dom p.1.1 ∧ p.1.2 ∈ qs p.1.1) ∧ keyedFind (T p.1.1) p.1.2 = Option.some p.2
  have hv := (((Lin.here (B := B.list) (F := fun x => (S x).map Prod.snd) (dom := dom) (ℓ := ℓ)
    (N := fun _ => 0) (k := k + 1)).right (A := A)).left (A' := D.comap T)).lift₀ (B := .nat)
      (dom' := fun p => dom p.1 ∧ p.2 ∈ qs p.1) fun _ h => h.1
  have hv' := hv.lift₀ (B := Layout.nat.prod .nat) (dom' := dom₂) fun _ h => h.1
  refine (hv'.drop Lin.arg.fst fun p hp => ?_).take (Lin.arg.snd.tsub Lin.arg.fst
    (hSb'.of_le fun p hp => (hfind _ _ _ hp.2).2) (hSb'.of_le fun p hp => (hfind _ _ _ hp.2).1)) fun p hp => ?_
  · rw [List.length_map]; exact (hfind _ _ _ hp.2).1
  · rw [List.length_drop, List.length_map]
    have := (hfind _ _ _ hp.2).2
    omega

end Program

end SplitProgram

end MinCostFlowRandomizedNearLinear
