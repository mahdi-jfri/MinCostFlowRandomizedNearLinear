module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Records

/-!
# The elimination of the nodes

The program of the elimination in the proof of Lemma 8.15, and its running time.

"Suppose `j` nodes with records are left. Until this number drops to `j/2`, there is always a node with at
most `4 M₀ / j` records, because every record has two ends. We keep a list of all nodes with at most this
many records and update it with every change." We keep the nodes in a heap that is sorted by the number of
records, and always eliminate the first node of the heap. It is one of the nodes in the list of the paper.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

open FlowRecord

variable {X : Type*}

/-! ## Records with nodes of any type -/

section Generic

variable {N : Type*} {x : N} {L L' : Multiset (FlowRecord N)} {Δ : ℝ} {Rel : N → N → Prop}

open scoped Classical in
/-- A pairing keeps the net inflow of every node. -/
theorem netInflow_step (h : PairStep x L L') (hL : IsRecords Δ Rel L) (y : N) :
    netInflow y L' = netInflow y L :=
  h.total_net hL fun a => if a = y then 1 else 0

open scoped Classical in
theorem countAt_pos : 0 < countAt x L ↔ ∃ r ∈ L, r.tail = x ∨ r.head = x := Multiset.countP_pos

end Generic

/-! ## The records as a multiset -/

/-- A record as in the proof of Lemma 8.15. -/
noncomputable def toRec (r : Rec) : FlowRecord ℕ := ⟨r.1, r.2.1, r.2.2⟩

/-- The records of a state. -/
noncomputable def toL (l : List (ℕ × Rec)) : Multiset (FlowRecord ℕ) :=
  (l : Multiset (ℕ × Rec)).map fun p => toRec p.2

theorem mem_toL {l : List (ℕ × Rec)} {r : FlowRecord ℕ} (h : r ∈ toL l) : ∃ p ∈ l, toRec p.2 = r := by
  simpa [toL] using h

theorem toL_perm {l l' : List (ℕ × Rec)} (h : l.Perm l') : toL l = toL l' := by
  unfold toL; rw [Multiset.coe_eq_coe.2 h]

theorem toL_cons (p : ℕ × Rec) (l : List (ℕ × Rec)) : toL (p :: l) = toRec p.2 ::ₘ toL l := by
  simp [toL]

theorem card_toL (l : List (ℕ × Rec)) : (toL l).card = l.length := by simp [toL]

theorem Ok.isRecords {st : St} (h : Ok st) : IsRecords 1 (fun _ _ => True) (toL st.2.2) := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := mem_toL hr
  have := h.recs p hp
  exact ⟨Nat.cast_pos.2 this.pos, this.ne, ⟨p.2.2.2, by simp [toRec]⟩, trivial⟩

/-- The number of ids at a node is the number of its records. -/
theorem deg_eq {l : List (ℕ × Rec)} (h : ∀ p ∈ l, p.2.1 ≠ p.2.2.1) (x : ℕ) :
    deg (idsOf l x) = countAt x (toL l) := by
  induction l with
  | nil => simp [deg, idsOf, inIds, outIds, countAt, toL]
  | cons p l ih =>
    have ih := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    unfold countAt at ih ⊢
    simp only [deg, idsOf, inIds, outIds, List.length_map] at ih ⊢
    rw [toL_cons, Multiset.countP_cons, ← ih, List.filter_cons, List.filter_cons]
    by_cases h1 : p.2.1 = x
    · have h2 : p.2.2.1 ≠ x := fun h2 => hp (h1.trans h2.symm)
      simp [h1, h2, toRec]; omega
    · by_cases h2 : p.2.2.1 = x
      · simp [h1, h2, toRec]; omega
      · simp [h1, h2, toRec]

/-! ## One pairing -/

/-- The id of the first incoming record. -/
def firstIn (l : List (ℕ × Rec)) (x : ℕ) : ℕ := ((idsOf l x).1.head?.getD (0, ())).1

/-- The id of the first outgoing record. -/
def firstOut (l : List (ℕ × Rec)) (x : ℕ) : ℕ := ((idsOf l x).2.head?.getD (0, ())).1

/-- The record with the id `i`. -/
def recAt (l : List (ℕ × Rec)) (i : ℕ) : Rec := (keyedFind l i).getD (0, 0, 0)

/-- The smaller one of two amounts. -/
def amt (r₁ r₂ : Rec) : ℕ := if decide (r₁.2.2 < r₂.2.2) then r₁.2.2 else r₂.2.2

/-- Subtract `α` from the record `r` with the id `i`. A record that becomes zero is removed. -/
def lower (l : List (ℕ × Rec)) (i : ℕ) (r : Rec) (α : ℕ) : List (ℕ × Rec) :=
  if decide (r.2.2 = α) then keyedErase l i else keyedInsert l i (r.1, r.2.1, r.2.2 - α)

/-- The id of the new record: the id of a record that was removed. -/
def newId (i₁ i₂ : ℕ) (r₁ : Rec) (α : ℕ) : ℕ := if decide (r₁.2.2 = α) then i₁ else i₂

/-- Both records after the subtraction. -/
def lowered (l : List (ℕ × Rec)) (i₁ i₂ : ℕ) (r₁ r₂ : Rec) : List (ℕ × Rec) :=
  lower (lower l i₁ r₁ (amt r₁ r₂)) i₂ r₂ (amt r₁ r₂)

/-- One pairing with the records `r₁` and `r₂`. -/
def pairRecs (l : List (ℕ × Rec)) (i₁ i₂ : ℕ) (r₁ r₂ : Rec) : List (ℕ × Rec) :=
  if decide (r₁.1 = r₂.2.1) then lowered l i₁ i₂ r₁ r₂
  else keyedInsert (lowered l i₁ i₂ r₁ r₂) (newId i₁ i₂ r₁ (amt r₁ r₂)) (r₁.1, r₂.2.1, amt r₁ r₂)

/-- One pairing at `x`. -/
def pairAt (x : ℕ) (l : List (ℕ × Rec)) : List (ℕ × Rec) :=
  pairRecs l (firstIn l x) (firstOut l x) (recAt l (firstIn l x)) (recAt l (firstOut l x))

theorem amt_eq (r₁ r₂ : Rec) : amt r₁ r₂ = min r₁.2.2 r₂.2.2 := by
  unfold amt; simp only [decide_eq_true_eq]; split_ifs <;> omega

theorem mem_lower {l : List (ℕ × Rec)} {i α : ℕ} {r : Rec} {a : ℕ × Rec} : a ∈ lower l i r α ↔
    (a ∈ l ∧ a.1 ≠ i) ∨ (r.2.2 ≠ α ∧ a = (i, r.1, r.2.1, r.2.2 - α)) := by
  unfold lower
  by_cases h : r.2.2 = α
  · simp [h, mem_erase]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, mem_insert]
    tauto

/-- What we know about the two records of a pairing. -/
structure TwoRecs (st : St) (i₁ i₂ x : ℕ) (r₁ r₂ : Rec) : Prop where
  ok : Ok st
  mem₁ : (i₁, r₁) ∈ st.2.2
  mem₂ : (i₂, r₂) ∈ st.2.2
  head₁ : r₁.2.1 = x
  tail₂ : r₂.1 = x

namespace TwoRecs

variable {st : St} {i₁ i₂ x : ℕ} {r₁ r₂ : Rec}

theorem ids_ne (h : TwoRecs st i₁ i₂ x r₁ r₂) : i₁ ≠ i₂ := by
  rintro e
  have h1 : r₁ = r₂ := keyed_eq_of_mem h.ok.keyed h.mem₁ (e ▸ h.mem₂)
  exact (h.ok.recs _ h.mem₁).ne (by change r₁.1 = r₁.2.1; rw [h.head₁, h1, h.tail₂])

theorem amt_pos (h : TwoRecs st i₁ i₂ x r₁ r₂) : 0 < amt r₁ r₂ := by
  rw [amt_eq]; exact lt_min (h.ok.recs _ h.mem₁).pos (h.ok.recs _ h.mem₂).pos

theorem lower_ok {st : St} (h : Ok st) {i α : ℕ} {r : Rec} (hm : (i, r) ∈ st.2.2) (hα : α ≤ r.2.2) :
    Ok (st.1, st.2.1, lower st.2.2 i r α) := by
  unfold lower
  split_ifs with hc
  · exact h.erase i
  · have hr := h.recs _ hm
    simp only [decide_eq_true_eq] at hc
    exact h.insert ⟨hr.id_lt, hr.tail_lt, hr.head_lt, hr.ne, by change 0 < r.2.2 - α; omega,
      (Nat.sub_le _ _).trans_lt hr.amount_lt⟩

theorem ok₁ (h : TwoRecs st i₁ i₂ x r₁ r₂) : Ok (st.1, st.2.1, lower st.2.2 i₁ r₁ (amt r₁ r₂)) :=
  lower_ok h.ok h.mem₁ (by rw [amt_eq]; exact min_le_left _ _)

theorem mem₂' (h : TwoRecs st i₁ i₂ x r₁ r₂) : (i₂, r₂) ∈ lower st.2.2 i₁ r₁ (amt r₁ r₂) :=
  mem_lower.2 (.inl ⟨h.mem₂, h.ids_ne.symm⟩)

theorem ok₂ (h : TwoRecs st i₁ i₂ x r₁ r₂) : Ok (st.1, st.2.1, lowered st.2.2 i₁ i₂ r₁ r₂) :=
  lower_ok h.ok₁ h.mem₂' (by rw [amt_eq]; exact min_le_right _ _)

/-- The id of the new record is free, since one of the two records was removed. -/
theorem newId_free (h : TwoRecs st i₁ i₂ x r₁ r₂) (r : Rec) :
    (newId i₁ i₂ r₁ (amt r₁ r₂), r) ∉ lowered st.2.2 i₁ i₂ r₁ r₂ := by
  have hne := h.ids_ne
  intro hm
  unfold newId at hm
  rcases mem_lower.1 hm with ⟨hm, h1⟩ | ⟨h1, h2⟩
  · by_cases hc : r₁.2.2 = amt r₁ r₂
    · simp only [← hc, decide_true, ite_true] at hm
      rcases mem_lower.1 hm with ⟨_, h2⟩ | ⟨h2, _⟩
      · exact h2 rfl
      · exact h2 rfl
    · simp [hc] at h1
  · by_cases hc : r₁.2.2 = amt r₁ r₂
    · simp only [← hc, decide_true, ite_true, Prod.mk.injEq] at h2
      exact hne h2.1
    · rw [amt_eq] at h1 hc
      omega

theorem new_ok (h : TwoRecs st i₁ i₂ x r₁ r₂) (hne : r₁.1 ≠ r₂.2.1) :
    RecOk st.1 (newId i₁ i₂ r₁ (amt r₁ r₂), r₁.1, r₂.2.1, amt r₁ r₂) := by
  have h1 := h.ok.recs _ h.mem₁
  have h2 := h.ok.recs _ h.mem₂
  refine ⟨?_, h1.tail_lt, h2.head_lt, hne, h.amt_pos, ?_⟩
  · unfold newId; split_ifs
    · exact h1.id_lt
    · exact h2.id_lt
  · rw [amt_eq]; exact (min_le_left _ _).trans_lt h1.amount_lt

theorem ok_pair (h : TwoRecs st i₁ i₂ x r₁ r₂) : Ok (st.1, st.2.1, pairRecs st.2.2 i₁ i₂ r₁ r₂) := by
  unfold pairRecs
  split_ifs with hc
  · exact h.ok₂
  · exact h.ok₂.insert (h.new_ok (by simpa using hc))

theorem toL_lower {l : List (ℕ × Rec)} (hl : IsKeyed l) {i α : ℕ} {r : Rec} (hα : α ≤ r.2.2) :
    toL (lower l i r α) = rest (toRec r) α + toL (keyedErase l i) := by
  unfold lower rest
  have e : (toRec r).amount = (α : ℝ) ↔ r.2.2 = α := Nat.cast_inj
  by_cases hc : r.2.2 = α
  · simp [e, hc]
  · simp only [e, hc, decide_false, Bool.false_eq_true, ite_false]
    rw [toL_perm (perm_insert hl _ _), toL_cons, Multiset.singleton_add]
    congr 1
    simp [toRec, Nat.cast_sub hα]

/-- The program makes a pairing in the sense of the proof of Lemma 8.15. -/
theorem pairStep (h : TwoRecs st i₁ i₂ x r₁ r₂) :
    PairStep x (toL st.2.2) (toL (pairRecs st.2.2 i₁ i₂ r₁ r₂)) := by
  have hne := h.ids_ne
  have hk := h.ok.keyed
  have hmin : min (toRec r₁).amount (toRec r₂).amount = ((amt r₁ r₂ : ℕ) : ℝ) := by
    rw [amt_eq, Nat.cast_min]; rfl
  have m2 : (i₂, r₂) ∈ keyedErase st.2.2 i₁ := mem_erase.2 ⟨h.mem₂, hne.symm⟩
  refine ⟨toRec r₁, toRec r₂, toL (keyedErase (keyedErase st.2.2 i₁) i₂), h.head₁, h.tail₂, ?_, ?_⟩
  · rw [toL_perm (perm_erase hk h.mem₁), toL_cons, toL_perm (perm_erase (isKeyed_erase hk i₁) m2), toL_cons]
  · rw [hmin]
    -- The two records after the subtraction.
    have e1 : keyedErase (lower st.2.2 i₁ r₁ (amt r₁ r₂)) i₂ =
        lower (keyedErase st.2.2 i₂) i₁ r₁ (amt r₁ r₂) := by
      have k1 : ∀ {l : List (ℕ × Rec)}, IsKeyed l → IsKeyed (lower l i₁ r₁ (amt r₁ r₂)) := fun hl => by
        unfold lower; split_ifs
        · exact isKeyed_erase hl _
        · exact isKeyed_insert hl _ _
      refine keyed_ext (isKeyed_erase (k1 hk) _) (k1 (isKeyed_erase hk _)) fun a => ?_
      rw [mem_erase, mem_lower, mem_lower, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩ | h1, h3⟩
        · exact .inl ⟨⟨h1, h3⟩, h2⟩
        · exact .inr h1
      · rintro (⟨⟨h1, h2⟩, h3⟩ | h1)
        · exact ⟨.inl ⟨h1, h3⟩, h2⟩
        · exact ⟨.inr h1, by rw [h1.2]; exact hne⟩
    have e2 : keyedErase (keyedErase st.2.2 i₂) i₁ = keyedErase (keyedErase st.2.2 i₁) i₂ := by
      refine keyed_ext (isKeyed_erase (isKeyed_erase hk _) _) (isKeyed_erase (isKeyed_erase hk _) _)
        fun a => ?_
      simp only [mem_erase]; tauto
    have e3 : toL (lowered st.2.2 i₁ i₂ r₁ r₂) = rest (toRec r₂) (amt r₁ r₂ : ℕ) +
        (rest (toRec r₁) (amt r₁ r₂ : ℕ) + toL (keyedErase (keyedErase st.2.2 i₁) i₂)) := by
      unfold lowered
      rw [toL_lower h.ok₁.keyed (by rw [amt_eq]; exact min_le_right _ _), e1,
        toL_lower (isKeyed_erase hk _) (by rw [amt_eq]; exact min_le_left _ _), e2]
    unfold pairRecs shortcut
    by_cases hc : r₁.1 = r₂.2.1
    · have hc' : (toRec r₁).tail = (toRec r₂).head := hc
      rw [ite_eq_left (by simpa using hc), ite_eq_left hc', e3]
      abel
    · have hc' : ¬(toRec r₁).tail = (toRec r₂).head := hc
      rw [ite_eq_right (by simpa using hc), ite_eq_right hc', toL_perm (perm_insert h.ok₂.keyed _ _),
        erase_of_not_mem h.newId_free, toL_cons, e3, ← Multiset.singleton_add]
      change {toRec _} + _ = _ + {toRec (r₁.1, r₂.2.1, amt r₁ r₂)} + _
      abel

end TwoRecs

/-! ## The program for one pairing -/

section Programs

variable {A : Layout X} {dom : X → Prop} {size : X → ℕ} {F : X → St}

theorem recTail {r : X → Rec} (h : TreeLog A recL r dom size) :
    TreeLog A .nat (fun x => (r x).1) dom size := fst (B := .nat) (C := .prod .nat .nat) h

theorem recHead {r : X → Rec} (h : TreeLog A recL r dom size) :
    TreeLog A .nat (fun x => (r x).2.1) dom size :=
  fst (B := .nat) (C := .nat) (snd (B := .nat) (C := .prod .nat .nat) h)

theorem recAmt {r : X → Rec} (h : TreeLog A recL r dom size) :
    TreeLog A .nat (fun x => (r x).2.2) dom size :=
  snd (B := .nat) (C := .nat) (snd (B := .nat) (C := .prod .nat .nat) h)

theorem recMk {a b c : X → ℕ} (ha : TreeLog A .nat a dom size) (hb : TreeLog A .nat b dom size)
    (hc : TreeLog A .nat c dom size) : TreeLog A recL (fun x => (a x, b x, c x)) dom size :=
  pair ha (pair hb hc)

theorem amt_log {r₁ r₂ : X → Rec} (h₁ : TreeLog A recL r₁ dom size) (h₂ : TreeLog A recL r₂ dom size) :
    TreeLog A .nat (fun x => amt (r₁ x) (r₂ x)) dom size :=
  ite (lt (recAmt h₁) (recAmt h₂)) ((recAmt h₁).mono (fun _ h => h.1) fun _ _ => rfl)
    ((recAmt h₂).mono (fun _ h => h.1) fun _ _ => rfl)

theorem lower_log {i α : X → ℕ} {r : X → Rec} (hF : TreeLog A stateL F dom size)
    (hi : TreeLog A .nat i dom size) (hr : TreeLog A recL r dom size) (hα : TreeLog A .nat α dom size)
    (hs : ∀ x, dom x → (F x).1 = size x) (hok : ∀ x, dom x → Ok (F x))
    (h : ∀ x, dom x → (i x, r x) ∈ (F x).2.2) (hle : ∀ x, dom x → α x ≤ (r x).2.2) :
    TreeLog A stateL (fun x => ((F x).1, (F x).2.1, lower (F x).2.2 (i x) (r x) (α x))) dom size := by
  have hR := fun x hx => (hok x hx).recs _ (h x hx)
  refine (ite (eq (recAmt hr) hα)
    (stErase (hF.mono (fun _ h => h.1) fun _ _ => rfl) (hi.mono (fun _ h => h.1) fun _ _ => rfl)
      (hr.mono (fun _ h => h.1) fun _ _ => rfl) (fun x hx => hs x hx.1) (fun x hx => hok x hx.1)
      fun x hx => h x hx.1)
    (stSet (r := fun x => ((r x).1, (r x).2.1, (r x).2.2 - α x))
      (hF.mono (fun _ h => h.1) fun _ _ => rfl) (hi.mono (fun _ h => h.1) fun _ _ => rfl)
      (TreeLog.mono (recMk (recTail hr) (recHead hr) (sub 90 (recAmt hr) hα
        (fun x hx => small_of_lt (hs x hx ▸ (hR x hx).amount_lt))
        fun x hx => small_of_lt ((hle x hx).trans_lt (hs x hx ▸ (hR x hx).amount_lt))))
        (fun _ h => h.1) fun _ _ => rfl)
      (fun x hx => hs x hx.1) (fun x hx => hok x hx.1)
      fun x hx => ⟨r x, h x hx.1, rfl, rfl⟩)).mono (fun _ h => h) fun x _ => ?_
  unfold lower
  split_ifs <;> rfl

theorem pairRecs_log {i₁ i₂ k : X → ℕ} {r₁ r₂ : X → Rec} (hF : TreeLog A stateL F dom size)
    (h1 : TreeLog A .nat i₁ dom size) (h2 : TreeLog A .nat i₂ dom size)
    (h3 : TreeLog A recL r₁ dom size) (h4 : TreeLog A recL r₂ dom size)
    (hs : ∀ x, dom x → (F x).1 = size x)
    (h : ∀ x, dom x → TwoRecs (F x) (i₁ x) (i₂ x) (k x) (r₁ x) (r₂ x)) :
    TreeLog A stateL (fun x => ((F x).1, (F x).2.1, pairRecs (F x).2.2 (i₁ x) (i₂ x) (r₁ x) (r₂ x)))
      dom size := by
  have ha := amt_log h3 h4
  have l1 := lower_log hF h1 h3 ha hs (fun x hx => (h x hx).ok) (fun x hx => (h x hx).mem₁)
    fun x _ => by rw [amt_eq]; exact min_le_left _ _
  have l2 := lower_log l1 h2 h4 ha hs (fun x hx => (h x hx).ok₁) (fun x hx => (h x hx).mem₂')
    fun x _ => by rw [amt_eq]; exact min_le_right _ _
  have hn : TreeLog A .nat (fun x => newId (i₁ x) (i₂ x) (r₁ x) (amt (r₁ x) (r₂ x))) dom size :=
    ite (eq (recAmt h3) ha) (h1.mono (fun _ h => h.1) fun _ _ => rfl)
      (h2.mono (fun _ h => h.1) fun _ _ => rfl)
  refine (ite (eq (recTail h3) (recHead h4)) (l2.mono (fun _ h => h.1) fun _ _ => rfl)
    (stNew (r := fun x => ((r₁ x).1, (r₂ x).2.1, amt (r₁ x) (r₂ x)))
      (l2.mono (fun _ h => h.1) fun _ _ => rfl) (hn.mono (fun _ h => h.1) fun _ _ => rfl)
      (TreeLog.mono (recMk (recTail h3) (recHead h4) ha) (fun _ h => h.1) fun _ _ => rfl)
      (fun x hx => hs x hx.1) (fun x hx => (h x hx.1).ok₂) (fun x hx => (h x hx.1).newId_free)
      fun x hx => (h x hx.1).new_ok (by simpa using hx.2))).mono (fun _ h => h) fun x _ => ?_
  unfold pairRecs lowered
  split_ifs <;> rfl

end Programs

/-! ## The elimination of one node -/

theorem mem_of_head {l : Ids} (h : l ≠ []) : l.head?.isSome = true ∧ l.head?.getD (0, ()) ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp

/-- The records that `pairAt` chooses. -/
theorem twoRecs {st : St} (h : Ok st) {x : ℕ} (h1 : (idsOf st.2.2 x).1 ≠ [])
    (h2 : (idsOf st.2.2 x).2 ≠ []) : TwoRecs st (firstIn st.2.2 x) (firstOut st.2.2 x) x
      (recAt st.2.2 (firstIn st.2.2 x)) (recAt st.2.2 (firstOut st.2.2 x)) := by
  obtain ⟨r₁, m1, e1⟩ := mem_inIds.1 (mem_of_head h1).2
  obtain ⟨r₂, m2, e2⟩ := mem_outIds.1 (mem_of_head h2).2
  have g1 : recAt st.2.2 (firstIn st.2.2 x) = r₁ := by
    unfold recAt firstIn; rw [(find_eq_some h.keyed).2 m1]; rfl
  have g2 : recAt st.2.2 (firstOut st.2.2 x) = r₂ := by
    unfold recAt firstOut; rw [(find_eq_some h.keyed).2 m2]; rfl
  rw [g1, g2]
  exact ⟨h, m1, m2, e1, e2⟩

/-- What holds during the elimination of the node `y.1`: inflow equals outflow at this node. -/
def NodeInv (y : ℕ × St) : Prop := Ok y.2 ∧ y.1 < 2 ^ y.2.1 ∧ netInflow y.1 (toL y.2.2.2) = 0

/-- An incoming record is left. -/
def goIn (y : ℕ × St) : Bool := (idsOf y.2.2.2 y.1).1.head?.isSome

/-- One pass of the loop. -/
def passIn (y : ℕ × St) : St := (y.2.1, y.2.2.1, pairAt y.1 y.2.2.2)

theorem in_ne_nil {y : ℕ × St} (h : goIn y = true) : (idsOf y.2.2.2 y.1).1 ≠ [] := by
  intro e; unfold goIn at h; rw [e] at h; simp at h

/-- If inflow equals outflow, then a node with an incoming record also has an outgoing record. -/
theorem out_ne_nil {y : ℕ × St} (hy : NodeInv y) (h : (idsOf y.2.2.2 y.1).1 ≠ []) :
    (idsOf y.2.2.2 y.1).2 ≠ [] := by
  obtain ⟨r, m, e⟩ := mem_inIds.1 (mem_of_head h).2
  have hr : toRec r ∈ toL y.2.2.2 := Multiset.mem_map.2 ⟨_, Multiset.mem_coe.2 m, rfl⟩
  obtain ⟨L', r₁, r₂, M, -, h2, h3, -⟩ := exists_pairStep hy.1.isRecords hy.2.2 ⟨_, hr, .inr e⟩
  have hr₂ : r₂ ∈ toL y.2.2.2 := by rw [h3]; simp
  obtain ⟨p, hp, rfl⟩ := mem_toL hr₂
  have hm : ((p.1, ()) : ℕ × Unit) ∈ outIds y.2.2.2 y.1 := mem_outIds.2 ⟨p.2, hp, h2⟩
  exact List.ne_nil_of_mem hm

/-- One pass is one pairing. -/
theorem passIn_spec {y : ℕ × St} (hy : NodeInv y) (h : goIn y = true) :
    NodeInv (y.1, passIn y) ∧ PairStep y.1 (toL y.2.2.2) (toL (passIn y).2.2) := by
  have h1 := in_ne_nil h
  have h2 := twoRecs hy.1 h1 (out_ne_nil hy h1)
  refine ⟨⟨h2.ok_pair, hy.2.1, ?_⟩, h2.pairStep⟩
  exact (netInflow_step h2.pairStep hy.1.isRecords y.1).trans hy.2.2

theorem Ok.deg_eq {st : St} (h : Ok st) (x : ℕ) : deg (idsOf st.2.2 x) = countAt x (toL st.2.2) :=
  PairProgram.deg_eq (fun p hp => (h.recs p hp).ne) x

theorem nodeLt {y : ℕ × St} (hy : NodeInv y) (h : goIn y = true) :
    deg (idsOf (passIn y).2.2 y.1) < deg (idsOf y.2.2.2 y.1) := by
  obtain ⟨h1, h2⟩ := passIn_spec hy h
  have e : deg (idsOf (passIn y).2.2 y.1) = countAt y.1 (toL (passIn y).2.2) := h1.1.deg_eq _
  rw [e, hy.1.deg_eq]
  exact h2.countAt_lt hy.1.isRecords

/-- The elimination of the node `y.1`. -/
noncomputable def elimNode (y : ℕ × St) : St :=
  iter (fun st => goIn (y.1, st)) (fun st => passIn (y.1, st)) y.2

/-- The elimination of a node is a sequence of pairings, and the node has no records at the end. -/
theorem elimNode_spec {y : ℕ × St} (hy : NodeInv y) :
    Ok (elimNode y) ∧ (elimNode y).1 = y.2.1 ∧ (elimNode y).2.1 = y.2.2.1 ∧
      Relation.ReflTransGen (PairStep y.1) (toL y.2.2.2) (toL (elimNode y).2.2) ∧
      deg (idsOf (elimNode y).2.2 y.1) = 0 := by
  obtain ⟨x, st⟩ := y
  have h := iter_induct (go := fun st => goIn (x, st)) (f := fun st => passIn (x, st))
    (Inv := fun s => NodeInv (x, s) ∧ s.1 = st.1 ∧ s.2.1 = st.2.1 ∧
      Relation.ReflTransGen (PairStep x) (toL st.2.2) (toL s.2.2))
    (μ := fun s => deg (idsOf s.2.2 x)) (fun s hs hg => by
      obtain ⟨h1, h2⟩ := passIn_spec hs.1 hg
      exact ⟨⟨h1, hs.2.1, hs.2.2.1, hs.2.2.2.tail h2⟩, nodeLt hs.1 hg⟩) st ⟨hy, rfl, rfl, .refl⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨h1.1, h2, h3, h4, ?_⟩
  -- No incoming record is left. So the net inflow is zero only if there are no outgoing records.
  by_contra h0
  have hin : (idsOf (elimNode (x, st)).2.2 x).1 = [] := by
    by_contra hne
    have : goIn (x, elimNode (x, st)) = true := (mem_of_head hne).1
    exact absurd (this.symm.trans h5) (by simp)
  have hpos : 0 < countAt x (toL (elimNode (x, st)).2.2) := by
    have e : deg (idsOf (elimNode (x, st)).2.2 x) = countAt x (toL (elimNode (x, st)).2.2) :=
      h1.1.deg_eq x
    rw [← e]; exact Nat.pos_of_ne_zero h0
  obtain ⟨r, hr, hrx⟩ := countAt_pos.1 hpos
  obtain ⟨L', r₁, r₂, M, e1, -, e3, -⟩ := exists_pairStep h1.1.isRecords h1.2.2 ⟨r, hr, hrx⟩
  have hr₁ : r₁ ∈ toL (elimNode (x, st)).2.2 := by
    change r₁ ∈ toL (iter _ _ _ : St).2.2
    rw [e3]; simp
  obtain ⟨p, hp, rfl⟩ := mem_toL hr₁
  have : ((p.1, ()) : ℕ × Unit) ∈ (idsOf (elimNode (x, st)).2.2 x).1 := mem_inIds.2 ⟨p.2, hp, e1⟩
  rw [hin] at this
  simp at this

/-- The program that eliminates one node with `g` records takes `O(g)` steps. -/
theorem elimNode_log : Computes (Layout.nat.prod stateL) stateL elimNode NodeInv (fun y => y.2.1)
    (fun y => (y.2.1 + 1) * (deg (idsOf y.2.2.2 y.1) + 1)) := by
  have base : ∀ D : ℕ × St → Prop, (∀ y, D y → NodeInv y) →
      TreeLog (Layout.nat.prod stateL) nodeL (fun y => idsOf y.2.2.2 y.1) D (fun y => y.2.1) :=
    fun D _ => stNode (F := fun y : ℕ × St => y.2) (snd self) (fst self) fun _ _ => rfl
  have kin : ∀ y, NodeInv y → keyBits (idsOf y.2.2.2 y.1).1 ≤ 1 * (y.2.1 + 1) := fun y hy => by
    rw [Nat.one_mul]; exact keyed_keyBits_le (keyed_inIds hy.1.keyed _) (hy.1.in_lt _)
  have kout : ∀ y, NodeInv y → keyBits (idsOf y.2.2.2 y.1).2 ≤ 1 * (y.2.1 + 1) := fun y hy => by
    rw [Nat.one_mul]; exact keyed_keyBits_le (keyed_outIds hy.1.keyed _) (hy.1.out_lt _)
  have hgo : TreeLog (Layout.nat.prod stateL) .bool goIn NodeInv (fun y => y.2.1) :=
    isSome (treeHead 1 (nodeIn (base _ fun _ h => h)) (fun y hy => keyed_inIds hy.1.keyed _) kin)
  let D : ℕ × St → Prop := fun y => NodeInv y ∧ goIn y = true
  have hb := base D fun _ h => h.1
  have h1 : TreeLog (Layout.nat.prod stateL) .nat (fun y => firstIn y.2.2.2 y.1) D (fun y => y.2.1) :=
    fst (B := .nat) (C := .unit) (getD (0, ()) (treeHead 1 (nodeIn hb)
      (fun y hy => keyed_inIds hy.1.1.keyed _) fun y hy => kin y hy.1) fun y hy => hy.2)
  have h2 : TreeLog (Layout.nat.prod stateL) .nat (fun y => firstOut y.2.2.2 y.1) D (fun y => y.2.1) :=
    fst (B := .nat) (C := .unit) (getD (0, ()) (treeHead 1 (nodeOut hb)
      (fun y hy => keyed_outIds hy.1.1.keyed _) fun y hy => kout y hy.1) fun y hy =>
        (mem_of_head (out_ne_nil hy.1 (in_ne_nil hy.2))).1)
  have h0 : TreeLog (Layout.nat.prod stateL) stateL (fun y => y.2) D (fun y => y.2.1) := snd self
  have htwo : ∀ y, D y → _ := fun y hy =>
    twoRecs hy.1.1 (in_ne_nil hy.2) (out_ne_nil hy.1 (in_ne_nil hy.2))
  have h3 := stFind h0 h1 (fun _ _ => rfl) (fun y hy => hy.1.1) fun y hy => ⟨_, (htwo y hy).mem₁⟩
  have h4 := stFind h0 h2 (fun _ _ => rfl) (fun y hy => hy.1.1) fun y hy => ⟨_, (htwo y hy).mem₂⟩
  have hf : TreeLog (Layout.nat.prod stateL) stateL passIn D (fun y => y.2.1) :=
    pairRecs_log h0 h1 h2 h3 h4 (fun _ _ => rfl) htwo
  refine computes_iter hgo hf (fun y hy => ?_) fun y hy hg => ⟨(passIn_spec hy hg).1, le_rfl, ?_⟩
  · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · have := Nat.mul_le_mul_left (y.2.1 + 1) (Nat.succ_le_of_lt (nodeLt hy hg))
    change y.2.1 + 1 + (y.2.1 + 1) * (deg (idsOf (passIn y).2.2 y.1) + 1) ≤ _
    rw [Nat.mul_add_one (y.2.1 + 1) (deg (idsOf y.2.2.2 y.1))]
    change (y.2.1 + 1) * (deg (idsOf (passIn y).2.2 y.1) + 1) ≤ _ at this
    omega

end PairProgram

end MinCostFlowRandomizedNearLinear
