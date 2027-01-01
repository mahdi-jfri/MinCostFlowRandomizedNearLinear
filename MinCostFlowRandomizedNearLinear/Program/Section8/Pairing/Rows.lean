module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Start

/-!
# The rows of the matrix

The last part of the program for Lemma 8.15: add up the records with the same ends, drop the records
between different children, and add the diagonal. Every row is a search tree with the vertices as keys.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

variable {X : Type*}

/-! ## Rows -/

/-- The entry `k` of a row. -/
def val (l : List (ℕ × ℕ)) (k : ℕ) : ℕ := (keyedFind l k).getD 0

/-- The sum of a row. -/
def rowSum (l : List (ℕ × ℕ)) : ℕ := (l.map Prod.snd).sum

theorem val_insert {l : List (ℕ × ℕ)} (h : IsKeyed l) (k a k' : ℕ) :
    val (keyedInsert l k a) k' = if k' = k then a else val l k' := by
  unfold val
  rw [find_insert h]
  split_ifs <;> rfl

theorem rowSum_insert {l : List (ℕ × ℕ)} (h : IsKeyed l) (k a : ℕ) :
    rowSum (keyedInsert l k (val l k + a)) = rowSum l + a := by
  have h1 : rowSum l = val l k + rowSum (keyedErase l k) := by
    cases hf : keyedFind l k with
    | none =>
      have hno := find_eq_none.1 hf
      rw [erase_of_not_mem hno, val, hf]; simp
    | some v =>
      have hm := (find_eq_some h).1 hf
      unfold rowSum
      rw [((perm_erase h hm).map Prod.snd).sum_eq, val, hf]
      simp
  have h2 : rowSum (keyedInsert l k (val l k + a)) = val l k + a + rowSum (keyedErase l k) := by
    unfold rowSum
    rw [((perm_insert h k _).map Prod.snd).sum_eq]
    simp
  omega

theorem length_insert_le {l : List (ℕ × ℕ)} (h : IsKeyed l) (k a : ℕ) :
    (keyedInsert l k a).length ≤ l.length + 1 := by
  rw [(perm_insert h k a).length_eq, List.length_cons]
  exact Nat.succ_le_succ (List.length_filter_le _ _)

/-- The entry `k` as a sum over the row. -/
theorem val_eq_sum {l : List (ℕ × ℕ)} (h : IsKeyed l) (k : ℕ) :
    ((l.filter fun a => a.1 = k).map Prod.snd).sum = val l k := by
  cases hf : keyedFind l k with
  | none =>
    have hno := find_eq_none.1 hf
    rw [List.filter_eq_nil_iff.2 fun a ha => by
      simp only [decide_eq_true_eq]; exact fun e => hno a.2 (e ▸ ha), val, hf]
    rfl
  | some v =>
    have hm := (find_eq_some h).1 hf
    have e : (l.filter fun a => a.1 = k) = [(k, v)] := by
      refine keyed_ext (h.filter _) (List.pairwise_singleton _ _) fun a => ?_
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext h2 (keyed_eq_of_mem h (k := k) (v := a.2) (h2 ▸ h1) hm)
      · rintro rfl; exact ⟨hm, rfl⟩
    rw [e, val, hf]; simp

/-- The sum of a row is the sum of its entries. -/
theorem rowSum_eq {l : List (ℕ × ℕ)} {n : ℕ} (hn : ∀ a ∈ l, a.1 < n) (h : IsKeyed l) :
    rowSum l = ∑ k ∈ Finset.range n, val l k := by
  induction l with
  | nil => simp [rowSum, val, keyedFind]
  | cons a l ih =>
    have h' := List.pairwise_cons.1 h
    have ih := ih (fun b hb => hn b (List.mem_cons_of_mem _ hb)) h'.2
    have e : ∀ k, val (a :: l) k = (if k = a.1 then a.2 else 0) + val l k := by
      intro k
      unfold val keyedFind
      rw [List.find?_cons]
      by_cases hk : k = a.1
      · subst hk
        have hno : keyedFind l a.1 = none := find_eq_none.2 fun v hv => absurd (h'.1 _ hv) (lt_irrefl _)
        unfold keyedFind at hno
        rw [hno]; simp
      · have : (a.1 == k) = false := by simpa using fun e => hk (Eq.symm e)
        rw [this]; simp [hk]
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.2 (hn a List.mem_cons_self))]
    simp [rowSum]

/-- The rows of a matrix, and the number of bits of the vertices. -/
abbrev RowMap := ℕ × (ℕ → List (ℕ × ℕ))

/-- How the rows are stored. -/
noncomputable def rowsL : Layout RowMap := mapL (treeL .nat) []

/-- Add `a` to the entry `(v, v')`. -/
def addEntry (ρ : RowMap) (v v' a : ℕ) : RowMap :=
  (ρ.1, Function.update ρ.2 v (keyedInsert (ρ.2 v) v' (val (ρ.2 v) v' + a)))

/-- What holds for all rows that occur. -/
structure RowsOk (s n B : ℕ) (ρ : RowMap) : Prop where
  bits : ρ.1 = s
  keyed : ∀ v, IsKeyed (ρ.2 v)
  entry : ∀ v, ∀ a ∈ ρ.2 v, a.1 < n ∧ 0 < a.2
  sum_le : ∀ v, rowSum (ρ.2 v) ≤ B

theorem val_le {l : List (ℕ × ℕ)} (k : ℕ) : val l k ≤ rowSum l := by
  cases hf : keyedFind l k with
  | none => rw [val, hf]; exact Nat.zero_le _
  | some v =>
    unfold keyedFind at hf
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hf
    have : val l k = a.2 := by unfold val keyedFind; rw [ha]; rfl
    rw [this]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.2 ⟨a, List.mem_of_find?_eq_some ha, rfl⟩)

theorem addEntry_ok {s n B : ℕ} {ρ : RowMap} (h : RowsOk s n B ρ) {v v' a : ℕ} (hv' : v' < n)
    (ha : 0 < a) : RowsOk s n (B + a) (addEntry ρ v v' a) := by
  have key : ∀ (P : List (ℕ × ℕ) → Prop), (∀ u, P (ρ.2 u)) →
      P (keyedInsert (ρ.2 v) v' (val (ρ.2 v) v' + a)) → ∀ u, P ((addEntry ρ v v' a).2 u) := by
    intro P h1 h2 u
    change P (Function.update ρ.2 v _ u)
    by_cases hu : u = v
    · subst hu; rw [Function.update_self]; exact h2
    · rw [Function.update_of_ne hu]; exact h1 u
  refine ⟨h.bits, key _ h.keyed (isKeyed_insert (h.keyed v) _ _),
    key (fun l => ∀ b ∈ l, b.1 < n ∧ 0 < b.2) h.entry fun b hb => ?_,
    key (fun l => rowSum l ≤ B + a) (fun u => (h.sum_le u).trans (Nat.le_add_right _ _)) ?_⟩
  · rcases mem_insert.1 hb with rfl | hb
    · exact ⟨hv', Nat.add_pos_right _ ha⟩
    · exact h.entry v b hb.1
  · rw [rowSum_insert (h.keyed v)]; exact Nat.add_le_add_right (h.sum_le v) a

theorem val_addEntry {s n B : ℕ} {ρ : RowMap} (h : RowsOk s n B ρ) (v v' a u u' : ℕ) :
    val ((addEntry ρ v v' a).2 u) u' = val (ρ.2 u) u' + if v = u ∧ v' = u' then a else 0 := by
  change val (Function.update ρ.2 v _ u) u' = _
  by_cases hu : u = v
  · subst hu
    rw [Function.update_self, val_insert (h.keyed u)]
    by_cases hu' : u' = v'
    · subst hu'; simp
    · simp [hu', Ne.symm hu']
  · rw [Function.update_of_ne hu]; simp [Ne.symm hu]

theorem length_addEntry {s n B : ℕ} {ρ : RowMap} (h : RowsOk s n B ρ) (v v' a : ℕ) :
    ∑ u ∈ Finset.range n, ((addEntry ρ v v' a).2 u).length ≤
      ∑ u ∈ Finset.range n, (ρ.2 u).length + 1 := by
  have h1 : ∀ u, ((addEntry ρ v v' a).2 u).length ≤ (ρ.2 u).length + if u = v then 1 else 0 := by
    intro u
    change (Function.update ρ.2 v _ u).length ≤ _
    by_cases hu : u = v
    · subst hu; simpa using length_insert_le (h.keyed u) _ _
    · rw [Function.update_of_ne hu]; simp [hu]
  refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  split_ifs <;> omega

section RowPrograms

variable {A : Layout X} {dom : X → Prop} {size : X → ℕ}

theorem rowGet {F : X → RowMap} {k : X → ℕ} (hF : TreeLog A rowsL F dom size)
    (hk : TreeLog A .nat k dom size) (hs : ∀ x, dom x → (F x).1 = size x) :
    TreeLog A (treeL .nat) (fun x => (F x).2 (k x)) dom size :=
  mapGet hF hk (fun _ => treeEmpty) hs

theorem valGet {l : X → List (ℕ × ℕ)} {k : X → ℕ} (hl : TreeLog A (treeL .nat) l dom size)
    (hk : TreeLog A .nat k dom size) (h : ∀ x, dom x → IsKeyed (l x))
    (hb : ∀ x, dom x → ∀ a ∈ l x, a.1 < 2 ^ size x) :
    TreeLog A .nat (fun x => val (l x) (k x)) dom size := by
  have hf := treeFind 1 hl hk h fun x hx => by
    rw [Nat.one_mul]; exact keyed_keyBits_le (h x hx) (hb x hx)
  refine (ite (isSome hf) (getD 0 (hf.mono (fun _ h => h.1) fun _ _ => rfl) fun _ h => h.2)
    (const 0)).mono (fun _ h => h) fun x _ => ?_
  unfold val
  cases keyedFind (l x) (k x) <;> simp

theorem addEntry_log {F : X → RowMap} {v v' a : X → ℕ} {n B : X → ℕ}
    (hF : TreeLog A rowsL F dom size) (hv : TreeLog A .nat v dom size)
    (hv' : TreeLog A .nat v' dom size) (ha : TreeLog A .nat a dom size)
    (hok : ∀ x, dom x → RowsOk (size x) (n x) (B x) (F x)) (hn : ∀ x, dom x → n x ≤ 2 ^ size x)
    (hB : ∀ x, dom x → B x < 2 ^ (92 * (size x + 1)))
    (hlt : ∀ x, dom x → v x < n x) (haB : ∀ x, dom x → a x < 2 ^ (92 * (size x + 1))) :
    TreeLog A rowsL (fun x => addEntry (F x) (v x) (v' x) (a x)) dom size := by
  have hs := fun x hx => (hok x hx).bits
  have hrow := rowGet hF hv hs
  have hb : ∀ x, dom x → ∀ b ∈ (F x).2 (v x), b.1 < 2 ^ size x := fun x hx b hb =>
    ((hok x hx).entry _ b hb).1.trans_le (hn x hx)
  have h1 := valGet hrow hv' (fun x hx => (hok x hx).keyed _) hb
  exact mapPut hF hv (treeInsert 1 hrow hv' (add 92 h1 ha (fun x hx => small_of_lt
      (((val_le _).trans ((hok x hx).sum_le _)).trans_lt (hB x hx))) fun x hx => small_of_lt (haB x hx))
    (fun x hx => (hok x hx).keyed _) fun x hx => by
      rw [Nat.one_mul]; exact keyed_keyBits_le ((hok x hx).keyed _) (hb x hx)) hs
    fun x hx => (hlt x hx).trans_le (hn x hx)

end RowPrograms

/-! ## Adding up the records -/

/-- Whether both vertices are low or both are high. -/
def Raw.same (R : Raw) (v v' : ℕ) : Bool :=
  if R.low.getD v false then R.low.getD v' false else !R.low.getD v' false

theorem Raw.same_iff (R : Raw) (v v' : ℕ) :
    R.same v v' = true ↔ (R.low.getD v false = true ↔ R.low.getD v' false = true) := by
  unfold Raw.same
  cases R.low.getD v false <;> cases R.low.getD v' false <;> simp

/-- Add the record `p` to the rows of its two ends, if they lie in the same child. -/
def addRec (R : Raw) (ρ : RowMap) (p : ℕ × Rec) : RowMap :=
  if R.same (p.2.1 - (R.n + R.n)) (p.2.2.1 - (R.n + R.n)) then
    addEntry (addEntry ρ (p.2.1 - (R.n + R.n)) (p.2.2.1 - (R.n + R.n)) p.2.2.2)
      (p.2.2.1 - (R.n + R.n)) (p.2.1 - (R.n + R.n)) p.2.2.2
  else ρ

/-- What the record `p` adds to the entry `(v, v')`. -/
def part (R : Raw) (v v' : ℕ) (p : ℕ × Rec) : ℕ :=
  if R.same (p.2.1 - (R.n + R.n)) (p.2.2.1 - (R.n + R.n)) then
    (if p.2.1 - (R.n + R.n) = v ∧ p.2.2.1 - (R.n + R.n) = v' then p.2.2.2 else 0) +
      if p.2.2.1 - (R.n + R.n) = v ∧ p.2.1 - (R.n + R.n) = v' then p.2.2.2 else 0
  else 0

/-- The rows after the records in the list `l`. -/
def rowsOf (x : Raw × St) : RowMap :=
  x.2.2.2.foldl (fun ρ p => addRec x.1 ρ p) (x.1.κ, fun _ => [])

/-- What we know about the records that remain. -/
structure LastOk (x : Raw × St) : Prop where
  good : Good x.1
  ok : Ok x.2
  bits : x.2.1 = x.1.κ
  length_le : x.2.2.2.length ≤ x.1.edges.length + 3 * x.1.n
  ends : ∀ p ∈ x.2.2.2, ∃ v < x.1.n, ∃ v' < x.1.n,
    p.2.1 = x.1.n + x.1.n + v ∧ p.2.2.1 = x.1.n + x.1.n + v'

/-- What holds for the rows after the records in `d`. -/
structure RowInv (R : Raw) (d : List (ℕ × Rec)) (ρ : RowMap) : Prop where
  ok : RowsOk R.κ R.n (d.length * 2 ^ (90 * (R.κ + 1) + 1)) ρ
  val_eq : ∀ v v', val (ρ.2 v) v' = (d.map (part R v v')).sum
  length_le : ∑ u ∈ Finset.range R.n, (ρ.2 u).length ≤ 2 * d.length

theorem LastOk.count_lt {x : Raw × St} (h : LastOk x) {k : ℕ} (hk : k ≤ x.2.2.2.length) :
    k * 2 ^ (90 * (x.1.κ + 1) + 1) < 2 ^ (92 * (x.1.κ + 1)) := by
  have h1 := hk.trans (h.length_le.trans h.good.size_le)
  calc k * 2 ^ (90 * (x.1.κ + 1) + 1) ≤ 2 ^ x.1.κ * 2 ^ (90 * (x.1.κ + 1) + 1) :=
        Nat.mul_le_mul_right _ h1
    _ = 2 ^ (x.1.κ + (90 * (x.1.κ + 1) + 1)) := (pow_add _ _ _).symm
    _ < 2 ^ (92 * (x.1.κ + 1)) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The program that adds up the records. -/
theorem rowsOf_log : Computes (rawL.prod stateL) rowsL rowsOf LastOk (fun x => x.1.κ)
      (fun x => x.1.κ + x.2.2.2.length + x.2.2.2.length * (x.1.κ + 1)) ∧
    ∀ x, LastOk x → RowInv x.1 x.2.2.2 (rowsOf x) := by
  have hgood : ∀ x : Raw × St, LastOk x → x.1.n + x.1.n < 2 ^ (x.1.κ + 1) ∧ x.1.n ≤ 2 ^ x.1.κ :=
    fun x hx => by
      have := hx.good.size_le; have := Nat.two_pow_pos x.1.κ; rw [pow_succ]; omega
  refine computes_fold (A := rawL.prod stateL) (S := rowsL) (B := .prod .nat recL) (dom := LastOk)
    (size := fun x => x.1.κ) (t := fun x => x.1.κ + x.2.2.2.length) (l := fun x => x.2.2.2)
    (s₀ := fun x => (x.1.κ, fun _ => [])) (f := fun z => addRec z.1.1 z.2.1 z.2.2)
    (dom' := fun z => LastOk z.1 ∧ z.2.2 ∈ z.1.2.2.2 ∧ ∃ d, d.length + 1 ≤ z.1.2.2.2.length ∧
      RowInv z.1.1 d z.2.1)
    (fun x d ρ => RowInv x.1 d ρ) ?_ (toT (mapEmpty _) fun x _ => Nat.le_add_right _ _) ?_ ?_ ?_
  · -- The program for one record.
    let L := (rawL.prod stateL).prod (rowsL.prod (.prod .nat recL))
    let D : (Raw × St) × RowMap × (ℕ × Rec) → Prop := fun z => LastOk z.1 ∧ z.2.2 ∈ z.1.2.2.2 ∧
      ∃ d : List (ℕ × Rec), d.length + 1 ≤ z.1.2.2.2.length ∧ RowInv z.1.1 d z.2.1
    have base : ∀ D' : (Raw × St) × RowMap × (ℕ × Rec) → Prop, (∀ z, D' z → D z) →
        TreeLog L .nat (fun z => z.2.2.2.1 - (z.1.1.n + z.1.1.n)) D' (fun z => z.1.1.κ) ∧
        TreeLog L .nat (fun z => z.2.2.2.2.1 - (z.1.1.n + z.1.1.n)) D' (fun z => z.1.1.κ) ∧
        TreeLog L .nat (fun z => z.2.2.2.2.2) D' (fun z => z.1.1.κ) ∧
        TreeLog L rowsL (fun z => z.2.1) D' (fun z => z.1.1.κ) ∧
        TreeLog L rawL (fun z => z.1.1) D' (fun z => z.1.1.κ) := by
      intro D' hD'
      have hr : TreeLog L recL (fun z => z.2.2.2) D' (fun z => z.1.1.κ) := snd (snd (snd self))
      have hR : TreeLog L rawL (fun z => z.1.1) D' (fun z => z.1.1.κ) := fst (fst self)
      have hrec := fun z hz => (hD' z hz).1.ok.recs _ (hD' z hz).2.1
      have hbits := fun z hz => (hD' z hz).1.bits
      have hlt : ∀ s : ℕ, 2 ^ s ≤ 2 ^ (s + 1) := fun s => Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2n : TreeLog L .nat (fun z => z.1.1.n + z.1.1.n) D' (fun z => z.1.1.κ) :=
        add 1 (rn hR) (rn hR) (fun z hz => small_nat le_rfl (by have := (hgood _ (hD' z hz).1).1; omega))
          fun z hz => small_nat le_rfl (by have := (hgood _ (hD' z hz).1).1; omega)
      exact ⟨sub 1 (recTail hr) h2n (fun z hz => small_nat le_rfl
          (hbits z hz ▸ (hrec z hz).tail_lt.trans_le (hlt _)))
          fun z hz => small_nat le_rfl (hgood _ (hD' z hz).1).1,
        sub 1 (recHead hr) h2n (fun z hz => small_nat le_rfl
          (hbits z hz ▸ (hrec z hz).head_lt.trans_le (hlt _)))
          fun z hz => small_nat le_rfl (hgood _ (hD' z hz).1).1, recAmt hr, fst (snd self), hR⟩
    -- The two ends are terminals.
    have hends : ∀ z, D z → z.2.2.2.1 - (z.1.1.n + z.1.1.n) < z.1.1.n ∧
        z.2.2.2.2.1 - (z.1.1.n + z.1.1.n) < z.1.1.n := fun z hz => by
      obtain ⟨v, h1, v', h2, h3, h4⟩ := hz.1.ends _ hz.2.1
      omega
    obtain ⟨b1, b2, b3, b4, b5⟩ := base D fun _ h => h
    have low : ∀ {D' : (Raw × St) × RowMap × (ℕ × Rec) → Prop} {k : (Raw × St) × RowMap × (ℕ × Rec) → ℕ},
        (∀ z, D' z → D z) → TreeLog L rawL (fun z => z.1.1) D' (fun z => z.1.1.κ) →
        TreeLog L .nat k D' (fun z => z.1.1.κ) → (∀ z, D' z → k z < z.1.1.n) →
        TreeLog L .bool (fun z => z.1.1.low.getD (k z) false) D' (fun z => z.1.1.κ) :=
      fun h1 h2 h3 h4 => get false (rLow h2) h3 fun z hz => by
        exact (h4 z hz).trans_le (h1 z hz).1.good.low_length
    have hsame : TreeLog L .bool (fun z => z.1.1.same (z.2.2.2.1 - (z.1.1.n + z.1.1.n))
        (z.2.2.2.2.1 - (z.1.1.n + z.1.1.n))) D (fun z => z.1.1.κ) := by
      have c1 := low (fun _ h => h) b5 b1 fun z hz => (hends z hz).1
      have c2 := low (fun _ h => h) b5 b2 fun z hz => (hends z hz).2
      refine ite c1 (c2.mono (fun _ h => h.1) fun _ _ => rfl)
        ((ite c2 (TreeFast.boolConst false).log (TreeFast.boolConst true).log).mono (fun _ h => h.1)
          fun z _ => ?_)
      cases z.1.1.low.getD (z.2.2.2.2.1 - (z.1.1.n + z.1.1.n)) false <;> rfl
    refine ite hsame ?_ (b4.mono (fun _ h => h.1) fun _ _ => rfl)
    obtain ⟨c1, c2, c3, c4, -⟩ := base (fun z => D z ∧ z.1.1.same (z.2.2.2.1 - (z.1.1.n + z.1.1.n))
      (z.2.2.2.2.1 - (z.1.1.n + z.1.1.n)) = true) fun _ h => h.1
    -- The bound for the sums of the rows is known only through the number of records.
    let B : (Raw × St) × RowMap × (ℕ × Rec) → ℕ := fun z =>
      (z.1.2.2.2.length - 1) * 2 ^ (90 * (z.1.1.κ + 1) + 1)
    have hok : ∀ z, D z → RowsOk z.1.1.κ z.1.1.n (B z) z.2.1 := fun z hz => by
      obtain ⟨-, -, d, hd, hi⟩ := hz
      exact ⟨hi.ok.bits, hi.ok.keyed, hi.ok.entry, fun v => (hi.ok.sum_le v).trans
        (Nat.mul_le_mul_right _ (by omega))⟩
    have hamt : ∀ z, D z → z.2.2.2.2.2 < 2 ^ (90 * (z.1.1.κ + 1)) := fun z hz =>
      hz.1.bits ▸ (hz.1.ok.recs _ hz.2.1).amount_lt
    have hpos : ∀ z, D z → 0 < z.2.2.2.2.2 := fun z hz => (hz.1.ok.recs _ hz.2.1).pos
    have hB : ∀ z, D z → B z + z.2.2.2.2.2 < 2 ^ (92 * (z.1.1.κ + 1)) := fun z hz => by
      have h1 := hz.1.count_lt le_rfl
      obtain ⟨-, -, d, hd, -⟩ := id hz
      have h2 : B z + 2 ^ (90 * (z.1.1.κ + 1) + 1) =
          z.1.2.2.2.length * 2 ^ (90 * (z.1.1.κ + 1) + 1) := by
        change (_ - 1) * _ + _ = _
        rw [← Nat.succ_mul]; congr 1; omega
      have h3 := hamt z hz
      have h4 : 2 ^ (90 * (z.1.1.κ + 1)) ≤ 2 ^ (90 * (z.1.1.κ + 1) + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hn : ∀ z, D z → z.1.1.n ≤ 2 ^ z.1.1.κ := fun z hz => (hgood _ hz.1).2
    have e1 := addEntry_log (n := fun z => z.1.1.n) (B := B) c4 c1 c2 c3 (fun z hz => hok z hz.1)
      (fun z hz => hn z hz.1) (fun z hz => by have := hB z hz.1; omega) (fun z hz => (hends z hz.1).1)
      fun z hz => by have := hB z hz.1; omega
    exact addEntry_log (n := fun z => z.1.1.n) (B := fun z => B z + z.2.2.2.2.2) e1 c2 c1 c3
      (fun z hz => addEntry_ok (hok z hz.1) (hends z hz.1).2 (hpos z hz.1)) (fun z hz => hn z hz.1)
      (fun z hz => hB z hz.1) (fun z hz => (hends z hz.1).2) fun z hz => by have := hB z hz.1; omega
  · -- The list of the records.
    refine opT 2 (treeList recL) (toT (T := fun x : Raw × St => x.1.κ + x.2.2.2.length)
      (stRecs (snd self)) fun x _ => Nat.le_add_right _ _) (fun x hx => hx.ok.keyed) (fun x hx => ?_)
      fun x _ => by omega
    have := hx.ok.bits
    rw [hx.bits] at this
    omega
  · intro x _
    refine ⟨⟨rfl, fun _ => List.Pairwise.nil, by simp, fun _ => by simp [rowSum]⟩, fun v v' => ?_, ?_⟩
    · simp [val, keyedFind]
    · simp
  · intro x hx d p r ρ hl hi
    have hp : p ∈ x.2.2.2 := by rw [hl]; simp
    have hlen : d.length + 1 ≤ x.2.2.2.length := by rw [hl]; simp
    refine ⟨⟨hx, hp, d, hlen, hi⟩, ?_⟩
    obtain ⟨v, h1, v', h2, h3, h4⟩ := hx.ends p hp
    have hrec := hx.ok.recs p hp
    have ha := hrec.amount_lt
    rw [hx.bits] at ha
    have g1 : p.2.1 - (x.1.n + x.1.n) = v := by omega
    have g2 : p.2.2.1 - (x.1.n + x.1.n) = v' := by omega
    have e : (d ++ [p]).length * 2 ^ (90 * (x.1.κ + 1) + 1) =
        d.length * 2 ^ (90 * (x.1.κ + 1) + 1) + 2 ^ (90 * (x.1.κ + 1)) + 2 ^ (90 * (x.1.κ + 1)) := by
      rw [List.length_append, List.length_singleton, pow_succ]; ring
    dsimp only
    have hsum : ∀ u u', ((d ++ [p]).map (part x.1 u u')).sum =
        (d.map (part x.1 u u')).sum + part x.1 u u' p := fun u u' => by simp
    unfold addRec
    split_ifs with hc
    · have k1 := addEntry_ok hi.ok (v := v) h2 hrec.pos
      have k2 := addEntry_ok k1 (v := v') h1 hrec.pos
      rw [g1, g2]
      refine ⟨⟨k2.bits, k2.keyed, k2.entry, fun u => (k2.sum_le u).trans (by rw [e]; omega)⟩,
        fun u u' => ?_, ?_⟩
      · rw [val_addEntry k1, val_addEntry hi.ok, hi.val_eq, hsum, part, ite_eq_left hc, g1, g2]
        omega
      · have l1 := length_addEntry hi.ok v v' p.2.2.2
        have l2 := length_addEntry k1 v' v p.2.2.2
        have l3 := hi.length_le
        rw [List.length_append, List.length_singleton]
        omega
    · refine ⟨⟨hi.ok.bits, hi.ok.keyed, hi.ok.entry, fun u => (hi.ok.sum_le u).trans (by rw [e]; omega)⟩,
        fun u u' => ?_, ?_⟩
      · rw [hi.val_eq, hsum, part, ite_eq_right hc]; omega
      · have := hi.length_le
        rw [List.length_append, List.length_singleton]; omega

end PairProgram

end MinCostFlowRandomizedNearLinear
