module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Degrees
public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Unit

/-!
# The diagonal

The program for one row of the matrix in Lemma 8.15, with its diagonal entry.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

/-- What the program needs for the last step: `κ`, the unit, the rows, and the degrees. -/
abbrev Ctx := ℕ × ℕ × RowMap × DegMap

/-- How this is stored. -/
noncomputable def ctxL : Layout Ctx := .prod .nat (.prod .nat (rowsL.prod degsL))

/-- The row of `v` with its diagonal entry: `up(d(v))` minus the sum of the row is added. -/
def diagRow (c : Ctx) (v : ℕ) : List (ℕ × ℕ) :=
  if decide (0 < c.2.2.2.2 v) then
    keyedInsert (c.2.2.1.2 v) v (val (c.2.2.1.2 v) v +
      (c.2.1 * 2 ^ Nat.size (c.2.2.2.2 v - 1) - rowSum (c.2.2.1.2 v)))
  else c.2.2.1.2 v

/-- The bounds for the last step. -/
structure CtxOk (n : ℕ) (c : Ctx) : Prop where
  n_le : n ≤ 2 ^ c.1
  rows : RowsOk c.1 n (2 ^ (92 * (c.1 + 1))) c.2.2.1
  bits : c.2.2.2.1 = c.1
  deg_le : ∀ v, c.2.2.2.2 v ≤ 2 ^ c.1
  unit_lt : c.2.1 < 2 ^ (92 * (c.1 + 1))

/-- The program for one row. -/
theorem diagRow_log : Computes (ctxL.prod .nat) (Layout.prod .nat .nat).list
    (fun y => diagRow y.1 y.2) (fun y => ∃ n, CtxOk n y.1 ∧ y.2 < n) (fun y => y.1.1)
    (fun y => ((y.1.2.2.1.2 y.2).length + 1) * (y.1.1 + 1)) := by
  let D : Ctx × ℕ → Prop := fun y => ∃ n, CtxOk n y.1 ∧ y.2 < n
  let T : Ctx × ℕ → ℕ := fun y => ((y.1.2.2.1.2 y.2).length + 1) * (y.1.1 + 1)
  have hT : ∀ y, D y → y.1.1 ≤ T y := fun y _ =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hT' : ∀ y, (y.1.2.2.1.2 y.2).length + 1 ≤ T y := fun y =>
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hrow : TreeLog (ctxL.prod .nat) (treeL .nat) (fun y => y.1.2.2.1.2 y.2) D (fun y => y.1.1) :=
    rowGet (F := fun y : Ctx × ℕ => y.1.2.2.1) (fst (snd (snd (fst self)))) (snd self)
      fun y ⟨_, h, _⟩ => h.rows.bits
  have hdeg : TreeLog (ctxL.prod .nat) .nat (fun y => y.1.2.2.2.2 y.2) D (fun y => y.1.1) :=
    mapGet (F := fun y : Ctx × ℕ => y.1.2.2.2) (y₀ := 0) (snd (snd (snd (fst self)))) (snd self)
      (fun _ => const 0) fun y ⟨_, h, _⟩ => h.bits
  have hkey : ∀ y, D y → ∀ v, IsKeyed (y.1.2.2.1.2 v) := fun y ⟨_, h, _⟩ => h.rows.keyed
  have hlt : ∀ y, D y → ∀ v, ∀ a ∈ y.1.2.2.1.2 v, a.1 < 2 ^ y.1.1 := fun y ⟨_, h, _⟩ v a ha =>
    (h.rows.entry v a ha).1.trans_le h.n_le
  have hbits : ∀ y, D y → ∀ v, keyBits (y.1.2.2.1.2 v) ≤ 1 * (y.1.1 + 1) := fun y hy v => by
    rw [Nat.one_mul]; exact keyed_keyBits_le (hkey y hy v) (hlt y hy v)
  have hsum : ∀ y, D y → ∀ v, rowSum (y.1.2.2.1.2 v) ≤ 2 ^ (92 * (y.1.1 + 1)) := fun y ⟨_, h, _⟩ =>
    h.rows.sum_le
  have hsm : ∀ {a s : ℕ}, a ≤ 2 ^ (92 * (s + 1)) → Small 93 s a := fun h => small_of_lt
    (h.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  -- The row as a list, and its sum.
  have hlist : Computes (ctxL.prod .nat) (Layout.prod .nat .nat).list (fun y => y.1.2.2.1.2 y.2) D
      (fun y => y.1.1) T :=
    opT 1 (treeList .nat) (toT hrow hT) (fun y hy => hkey y hy _) (fun y hy => hbits y hy _)
      fun y _ => by have := hT' y; omega
  have hrs : Computes (ctxL.prod .nat) .nat (fun y => rowSum (y.1.2.2.1.2 y.2)) D (fun y => y.1.1) T := by
    have h := computes_fold (A := ctxL.prod .nat) (S := .nat) (B := .prod .nat .nat) (dom := D)
      (size := fun y => y.1.1) (t := T) (l := fun y => y.1.2.2.1.2 y.2) (s₀ := fun _ => 0)
      (f := fun z => z.2.1 + z.2.2.2)
      (dom' := fun z => z.2.1 + z.2.2.2 ≤ 2 ^ (92 * (z.1.1.1 + 1)))
      (fun _ d s => s = rowSum d) (add 93 (fst (snd self)) (snd (snd (snd self)))
        (fun z hz => hsm (by omega)) fun z hz => hsm (by omega)) (toT (const 0) hT) hlist
      (fun _ _ => rfl) (fun y hy d a r s hl hs => by
        have h1 := hsum y hy y.2
        rw [hl] at h1
        subst hs
        unfold rowSum at h1 ⊢
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, Nat.add_zero] at h1 ⊢
        exact ⟨by omega, trivial⟩)
    refine h.1.weaken 2 (fun _ h => h) (fun y hy => (h.2 y hy).symm) (fun _ _ => by omega) fun y _ => ?_
    have : (y.1.2.2.1.2 y.2).length * (y.1.1 + 1) ≤ T y := Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  -- The rounded degree.
  have hd1 : TreeLog (ctxL.prod .nat) .nat (fun y => y.1.2.2.2.2 y.2 - 1) D (fun y => y.1.1) :=
    sub 1 hdeg (const 1) (fun y ⟨_, h, _⟩ => small_nat le_rfl ((h.deg_le _).trans_lt
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))))
      fun _ _ => small_nat le_rfl (Nat.one_lt_two_pow (by omega))
  have hszb : ∀ y, D y → Nat.size (y.1.2.2.2.2 y.2 - 1) ≤ y.1.1 := fun y ⟨_, h, _⟩ =>
    Nat.size_le.2 (by have := h.deg_le y.2; have := Nat.two_pow_pos y.1.1; omega)
  have hsz : TreeLog (ctxL.prod .nat) .nat (fun y => Nat.size (y.1.2.2.2.2 y.2 - 1)) D (fun y => y.1.1) :=
    op 1 computes_size hd1 (fun _ _ => trivial) (fun y hy => by have := hszb y hy; omega)
      fun y hy => by have := hszb y hy; omega
  have hup : TreeLog (ctxL.prod .nat) .nat (fun y => y.1.2.1 * 2 ^ Nat.size (y.1.2.2.2.2 y.2 - 1)) D
      (fun y => y.1.1) :=
    shift 92 (fst (snd (fst self))) hsz (fun y ⟨_, h, _⟩ => small_of_lt h.unit_lt)
      fun y hy => by have := hszb y hy; omega
  have hupb : ∀ y, D y → y.1.2.1 * 2 ^ Nat.size (y.1.2.2.2.2 y.2 - 1) < 2 ^ (93 * (y.1.1 + 1)) :=
    fun y hy => by
      obtain ⟨_, h, _⟩ := id hy
      calc y.1.2.1 * 2 ^ Nat.size (y.1.2.2.2.2 y.2 - 1)
          < 2 ^ (92 * (y.1.1 + 1)) * 2 ^ Nat.size (y.1.2.2.2.2 y.2 - 1) :=
            Nat.mul_lt_mul_of_pos_right h.unit_lt (Nat.two_pow_pos _)
        _ = 2 ^ (92 * (y.1.1 + 1) + Nat.size (y.1.2.2.2.2 y.2 - 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (93 * (y.1.1 + 1)) := Nat.pow_le_pow_right (by norm_num) (by have := hszb y hy; omega)
  have hval : TreeLog (ctxL.prod .nat) .nat (fun y => val (y.1.2.2.1.2 y.2) y.2) D (fun y => y.1.1) :=
    valGet hrow (snd self) (fun y hy => hkey y hy _) fun y hy => hlt y hy _
  -- The new entry, from the sum of the row.
  have hnew : Computes (ctxL.prod .nat) .nat (fun y => val (y.1.2.2.1.2 y.2) y.2 +
      (y.1.2.1 * 2 ^ Nat.size (y.1.2.2.2.2 y.2 - 1) - rowSum (y.1.2.2.1.2 y.2))) D (fun y => y.1.1) T := by
    have hsub : Computes (ctxL.prod .nat) .nat (fun y =>
        y.1.2.1 * 2 ^ Nat.size (y.1.2.2.2.2 y.2 - 1) - rowSum (y.1.2.2.1.2 y.2)) D (fun y => y.1.1) T :=
      opT 186 computes_sub (pairT (toT hup hT) hrs) (fun _ _ => trivial) (fun y hy => by
        have h1 := Nat.size_le.2 (hupb y hy)
        have h2 : Nat.size (rowSum (y.1.2.2.1.2 y.2)) ≤ 93 * (y.1.1 + 1) := hsm (hsum y hy y.2)
        unfold bits₂; dsimp only; omega) fun _ _ => Nat.zero_le _
    refine opT 186 computes_add (pairT (toT hval hT) hsub) (fun _ _ => trivial) (fun y hy => ?_)
      fun _ _ => Nat.zero_le _
    have h1 := Nat.size_le.2 ((Nat.sub_le _ (rowSum (y.1.2.2.1.2 y.2))).trans_lt (hupb y hy))
    have h2 : Nat.size (val (y.1.2.2.1.2 y.2) y.2) ≤ 93 * (y.1.1 + 1) :=
      hsm ((val_le _).trans (hsum y hy y.2))
    unfold bits₂; dsimp only; omega
  have hins : Computes (ctxL.prod .nat) (treeL .nat) (fun y => keyedInsert (y.1.2.2.1.2 y.2) y.2
      (val (y.1.2.2.1.2 y.2) y.2 + (y.1.2.1 * 2 ^ Nat.size (y.1.2.2.2.2 y.2 - 1) -
        rowSum (y.1.2.2.1.2 y.2)))) D (fun y => y.1.1) T :=
    opT 1 (exists_searchTree Layout.nat).choose_spec.2.2.1
      (pairT (toT hrow hT) (pairT (toT (snd self) hT) hnew)) (fun y hy => hkey y hy _)
      (fun y hy => hbits y hy _) fun y hy => (hbits y hy _).trans (Nat.mul_le_mul_left 1
        (Nat.succ_le_succ (hT y hy)))
  have hfull : Computes (ctxL.prod .nat) (treeL .nat) (fun y => diagRow y.1 y.2) D (fun y => y.1.1) T :=
    (Computes.ite (toT (lt (const 0) hdeg) hT)
      (hins.weaken (size' := fun y => y.1.1) (time' := T) 1 (fun _ h => h.1) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega)
      ((toT hrow hT).weaken (size' := fun y => y.1.1) (time' := T) 1 (fun _ h => h.1) (fun _ _ => rfl) (fun _ _ => by omega)
        fun _ _ => by omega)).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
      fun _ _ => by omega
  have hk : ∀ y, D y → IsKeyed (diagRow y.1 y.2) ∧ (∀ a ∈ diagRow y.1 y.2, a.1 < 2 ^ y.1.1) ∧
      (diagRow y.1 y.2).length ≤ (y.1.2.2.1.2 y.2).length + 1 := fun y hy => by
    unfold diagRow
    split_ifs
    · refine ⟨isKeyed_insert (hkey y hy _) _ _, fun a ha => ?_, length_insert_le (hkey y hy _) _ _⟩
      rcases mem_insert.1 ha with rfl | ha
      · obtain ⟨n, h, hn⟩ := hy; exact hn.trans_le h.n_le
      · exact hlt y hy _ a ha.1
    · exact ⟨hkey y hy _, hlt y hy _, Nat.le_succ _⟩
  exact opT 1 (treeList .nat) hfull (fun y hy => (hk y hy).1) (fun y hy => by
    rw [Nat.one_mul]; exact keyed_keyBits_le (hk y hy).1 (hk y hy).2.1)
    fun y hy => by
      have := (hk y hy).2.2; have := hT' y
      change _ ≤ 1 * (T y + 1); omega

end PairProgram

end MinCostFlowRandomizedNearLinear
