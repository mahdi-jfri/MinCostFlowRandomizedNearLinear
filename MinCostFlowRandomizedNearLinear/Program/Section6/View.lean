module

public import Mathlib.Data.Int.ModEq
public import MinCostFlowRandomizedNearLinear.Program.Section6.Clock
public import MinCostFlowRandomizedNearLinear.Program.Section6.Keyed

/-!
# Lemma 5.6(b): the effect of the operations on all records

`Good` says that the heap has the right keys and that every record satisfies `Clk`. `prop_spec` and
`save_spec` say how `Net.prop` and `Net.save` change the records. The sums are described modulo
`2^(3000 h + 1)`, since the sums in between can be cut off.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ : Type*} {E : Net S ρ} {approx : ℕ × S × ρ × ℤ → ℤ}

/-- The heap has one key for every record. -/
structure HeapOk (E : Net S ρ) (s : Sim) : Prop where
  recs : IsKeyed s.recs
  heap : IsKeyed s.heap
  mem : ∀ k, (k, ()) ∈ s.heap ↔ ∃ y < 2 ^ (4 * E.h), (keyedFind s.recs y).isSome = true ∧
    k = (E.look s y).nxt * 2 ^ (4 * E.h) + y

theorem pos_eq {y : ℕ} (hy : y < 2 ^ (4 * E.h)) : E.pos y = y := cutN_eq hy

theorem key_inj {M t t' y y' : ℕ} (hy : y < M) (hy' : y' < M) (h : t * M + y = t' * M + y') :
    t = t' ∧ y = y' := by
  have h0 : 0 < M := by omega
  have h1 : (t * M + y) / M = t := by
    rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt hy, Nat.add_zero]
  have h2 : (t' * M + y') / M = t' := by
    rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt hy', Nat.add_zero]
  have h3 : t = t' := by rw [← h1, ← h2, h]
  subst h3
  exact ⟨rfl, by omega⟩

theorem look_put {s : Sim} (hs : IsKeyed s.recs) {y z : ℕ} (hy : y < 2 ^ (4 * E.h))
    (hz : z < 2 ^ (4 * E.h)) (r r' : Rec) :
    E.look (E.put s y r r') z = if z = y then E.norm r' else E.look s z := by
  unfold Net.look Net.put
  dsimp only
  rw [pos_eq hy, pos_eq hz]
  split_ifs with h
  · rw [h, find_insert_self hs]
    rfl
  · rw [find_insert_ne hs h]

theorem HeapOk.put {s : Sim} (hs : HeapOk E s) {y : ℕ} (hy : y < 2 ^ (4 * E.h)) (r' : Rec) :
    HeapOk E (E.put s y (E.look s y) r') := by
  refine ⟨isKeyed_insert hs.recs, isKeyed_insert (isKeyed_erase hs.heap), fun k => ?_⟩
  have hfind : ∀ z, keyedFind (E.put s y (E.look s y) r').recs z =
      if z = y then some r' else keyedFind s.recs z := by
    intro z
    unfold Net.put
    dsimp only
    rw [pos_eq hy]
    split_ifs with h
    · rw [h, find_insert_self hs.recs]
    · rw [find_insert_ne hs.recs h]
  have h1 : (k, ()) ∈ (E.put s y (E.look s y) r').heap ↔
      k = (E.norm r').nxt * 2 ^ (4 * E.h) + y ∨ ((k, ()) ∈ s.heap ∧
        k ≠ (E.look s y).nxt * 2 ^ (4 * E.h) + y) ∧ k ≠ (E.norm r').nxt * 2 ^ (4 * E.h) + y := by
    unfold Net.put Net.key
    dsimp only
    rw [pos_eq hy, mem_insert, mem_erase]
    simp [Net.norm]
  rw [h1, hs.mem]
  constructor
  · rintro (rfl | ⟨⟨⟨z, hz, h2, rfl⟩, h3⟩, -⟩)
    · exact ⟨y, hy, by rw [hfind, ite_eq_left rfl]; rfl, by rw [look_put hs.recs hy hy, ite_eq_left rfl]⟩
    · have hne : z ≠ y := by rintro rfl; exact h3 rfl
      exact ⟨z, hz, by rw [hfind, ite_eq_right hne]; exact h2,
        by rw [look_put hs.recs hy hz, ite_eq_right hne]⟩
  · rintro ⟨z, hz, h2, rfl⟩
    rw [look_put hs.recs hy hz]
    by_cases hne : z = y
    · subst hne
      rw [ite_eq_left rfl]
      exact .inl rfl
    · rw [ite_eq_right hne]
      rw [hfind, ite_eq_right hne] at h2
      refine .inr ⟨⟨⟨z, hz, h2, rfl⟩, fun h => hne (key_inj hz hy h).2⟩, fun h => hne (key_inj hz hy h).2⟩

/-- What holds for all records at the time `n`. The set `p` has the positions with a record. -/
structure Good (E : Net S ρ) (n : ℕ) (p : ℕ → Prop) (s : Sim) : Prop where
  heap : HeapOk E s
  some_iff : ∀ y < 2 ^ (4 * E.h), (keyedFind s.recs y).isSome = true ↔ p y
  clk : ∀ y < 2 ^ (4 * E.h), Clk E n (E.look s y)
  next : ∀ y < 2 ^ (4 * E.h), p y → ClkNext E n (E.look s y)

/-- The effect of `touch`. -/
theorem touch_spec (hE : NetNum E) {n : ℕ} {p : ℕ → Prop} {s : Sim} (hs : Good E n p s)
    (hn : n ≤ 2 ^ E.lT) {y : ℕ} (hy : y < 2 ^ (4 * E.h)) (d1 d2 : ℤ) (m1 sv : Bool) :
    let s' := E.touch approx n s y d1 d2 m1 sv
    Good E n (fun z => z = y ∨ p z) s' ∧ s'.bad = s.bad ∧ ∀ z < 2 ^ (4 * E.h),
      E.look s' z = if z = y then E.upd approx n y d1 d2 m1 sv (E.look s y) else E.look s z := by
  intro s'
  have hc := clk_upd (approx := approx) hE (hs.clk y hy) hn y d1 d2 m1 sv
  have hl : ∀ z < 2 ^ (4 * E.h),
      E.look s' z = if z = y then E.upd approx n y d1 d2 m1 sv (E.look s y) else E.look s z := by
    intro z hz
    rw [← hc.1]
    exact look_put hs.heap.recs hy hz _ _
  refine ⟨⟨hs.heap.put hy _, fun z hz => ?_, fun z hz => ?_, fun z hz h => ?_⟩, rfl, hl⟩
  · by_cases h : z = y
    · subst h
      have h1 : keyedFind s'.recs z = some (E.upd approx n z d1 d2 m1 sv (E.look s z)) := by
        change keyedFind (keyedInsert s.recs (E.pos z) _) z = _
        rw [pos_eq hy, find_insert_self hs.heap.recs]
      rw [h1]
      simp
    · have h1 : keyedFind s'.recs z = keyedFind s.recs z := by
        change keyedFind (keyedInsert s.recs (E.pos y) _) z = _
        rw [pos_eq hy, find_insert_ne hs.heap.recs h]
      rw [h1, hs.some_iff z hz]
      simp [h]
  · rw [hl z hz]
    split_ifs
    · exact hc.2.1
    · exact hs.clk z hz
  · rw [hl z hz]
    split_ifs with h1
    · exact hc.2.2.1
    · exact hs.next z hz (h.resolve_left h1)

/-- What the graph of the positions `0, …, P - 1` satisfies. -/
structure NetGr (E : Net S ρ) (P : ℕ) : Prop where
  num : NetNum E
  P_le : P ≤ 2 ^ (4 * E.h)
  nbr : ∀ y < P, ∀ a ∈ E.nbrs y, a.1 < P ∧ a.2.natAbs < 2 ^ (100 * E.h)

/-- The coefficient of position `y` in the sum of position `z`. -/
def co (l : List (ℕ × ℤ)) (z : ℕ) : ℤ := (l.map fun a => if a.1 = z then a.2 else 0).sum

theorem co_cons (a : ℕ × ℤ) (l : List (ℕ × ℤ)) (z : ℕ) :
    co (a :: l) z = (if a.1 = z then a.2 else 0) + co l z := by
  simp [co]

theorem mul_lt_pow {a b : ℤ} {i j k : ℕ} (ha : a.natAbs < 2 ^ i) (hb : b.natAbs < 2 ^ j) (h : i + j ≤ k) :
    (a * b).natAbs < 2 ^ k := by
  rw [Int.natAbs_mul]
  refine (Nat.mul_lt_mul'' ha hb).trans_le ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) h

theorem sub_lt_pow {a b : ℤ} {i : ℕ} (ha : a.natAbs < 2 ^ i) (hb : b.natAbs < 2 ^ i) :
    (a - b).natAbs < 2 ^ (i + 1) := by
  rw [pow_succ]
  omega

/-- The fields that a change of the sums does not touch. -/
structure Same (E : Net S ρ) (n : ℕ) (r r' : Rec) : Prop where
  cur : E.cur n r' = E.cur n r
  om : r'.om = r.om
  last : r'.last = r.last
  acc : r'.acc = r.acc

theorem Same.refl (n : ℕ) (r : Rec) : Same E n r r := ⟨rfl, rfl, rfl, rfl⟩

theorem Same.trans {n : ℕ} {r r' r'' : Rec} (h : Same E n r r') (h' : Same E n r' r'') :
    Same E n r r'' :=
  ⟨h'.cur.trans h.cur, h'.om.trans h.om, h'.last.trans h.last, h'.acc.trans h.acc⟩

theorem modEq_of_eq {a b m : ℤ} (h : a = b) : a ≡ b [ZMOD m] := by rw [h]

theorem bmod_modEq (z : ℤ) (m : ℕ) : z.bmod m ≡ z [ZMOD m] := Int.bmod_emod

/-- The loop of `prop`: the second sums change, and nothing else. -/
theorem touchLoop_spec {P : ℕ} (hE : NetGr E P) {n : ℕ} (hn : n ≤ 2 ^ E.lT) {δ : ℤ}
    (hδ : δ.natAbs < 2 ^ (3002 * E.h)) (l : List (ℕ × ℤ))
    (hl : ∀ a ∈ l, a.1 < P ∧ a.2.natAbs < 2 ^ (100 * E.h)) :
    ∀ {p : ℕ → Prop} {s : Sim}, Good E n p s →
    let s' := l.foldl (fun s a => E.touch approx n s a.1 0 (cut E.wd a.2 * δ) false false) s
    ∃ p' : ℕ → Prop, Good E n p' s' ∧ (∀ z, p z → p' z) ∧ s'.bad = s.bad ∧ (∀ z, p' z → p z ∨ z < P) ∧
      ∀ z < P, Same E n (E.look s z) (E.look s' z) ∧ (E.look s' z).s1 = (E.look s z).s1 ∧
        (E.look s' z).u = (E.look s z).u ∧
        (E.look s' z).s2 ≡ (E.look s z).s2 + co l z * δ [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)] := by
  have h0 := hE.num.h_ge
  induction l with
  | nil =>
    intro p s hs
    exact ⟨p, hs, fun _ h => h, rfl, fun _ h => .inl h, fun z _ =>
      ⟨.refl _ _, rfl, rfl, by simp [co]⟩⟩
  | cons a l ih =>
    intro p s hs
    obtain ⟨ha1, ha2⟩ := hl a List.mem_cons_self
    have ha3 : cut E.wd a.2 = a.2 := cut_eq (ha2.trans (pow_lt_wd (by omega)))
    have hd : cut E.wd (a.2 * δ) = a.2 * δ :=
      cut_eq (mul_lt_pow (k := E.wd) ha2 hδ (by unfold Net.wd; omega))
    have ha4 := ha1.trans_le hE.P_le
    obtain ⟨h1, h2, h3⟩ := touch_spec (approx := approx) hE.num hs hn ha4 0 (cut E.wd a.2 * δ) false false
    have hc := clk_upd (approx := approx) hE.num (hs.clk a.1 ha4) hn a.1 0 (cut E.wd a.2 * δ) false false
    obtain ⟨p', g1, g2, g3, g4, g5⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h1
    refine ⟨p', g1, fun z hz => g2 z (.inr hz), g3.trans h2, fun z hz => ?_, fun z hz => ?_⟩
    · rcases g4 z hz with (rfl | h) | h
      · exact .inr ha1
      · exact .inl h
      · exact .inr h
    · obtain ⟨k1, k2, k3, k4⟩ := g5 z hz
      rw [h3 z (hz.trans_le hE.P_le)] at k1 k2 k3 k4
      rw [List.foldl_cons, co_cons]
      by_cases hza : z = a.1
      · subst hza
        rw [ite_eq_left rfl] at k1 k2 k3 k4 ⊢
        obtain ⟨-, -, -, c1, c2, c3, c4, c5, c6, c7⟩ := hc
        refine ⟨.trans ⟨c1, c2, c3, c7⟩ k1, ?_, k3.trans c5, ?_⟩
        · rw [k2, c4, cut_eq (by simp), add_zero]
          exact (hs.clk _ ha4).s1_mod
        · refine k4.trans ?_
          rw [c6, ha3, hd]
          have := (bmod_modEq ((E.look s a.1).s2 + a.2 * δ) (2 ^ (E.md + 1))).add_right (co l a.1 * δ)
          refine this.trans (modEq_of_eq ?_)
          ring
      · rw [ite_eq_right hza] at k1 k2 k3 k4
        rw [ite_eq_right (fun h => hza h.symm), zero_add]
        exact ⟨k1, k2, k3, k4⟩

/-- The effect of `prop`. The proposal of `y` is computed again, and the second sums get the change of this
proposal. -/
theorem prop_spec {P : ℕ} (hE : NetGr E P) {n : ℕ} (hn : n ≤ 2 ^ E.lT) {p : ℕ → Prop} {s : Sim}
    (hs : Good E n p s) {y : ℕ} (hy : y < P) {d1 d2 : ℤ} (h1 : d1.natAbs < 2 ^ E.wd)
    (h2 : d2.natAbs < 2 ^ E.wd) :
    let s' := E.prop approx n s y d1 d2
    ∃ p' : ℕ → Prop, Good E n p' s' ∧ (∀ z, p z ∨ z = y → p' z) ∧ s'.bad = s.bad ∧
      (∀ z, p' z → p z ∨ z < P) ∧
      ∀ z < P, Same E n (E.look s z) (E.look s' z) ∧
        (E.look s' z).s1 ≡ (E.look s z).s1 + (if y = z then d1 else 0) [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)] ∧
        (E.look s' z).u = (if z = y then E.uOf approx y (E.look s' y).s1 else (E.look s z).u) ∧
        (z ≠ y → (E.look s' z).s1 = (E.look s z).s1) ∧
        (E.look s' z).s2 ≡ (E.look s z).s2 + (if y = z then d2 else 0) +
          co (E.nbrs y) z * ((E.look s' y).u - (E.look s y).u) [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)] := by
  have h0 := hE.num.h_ge
  have hy' := hy.trans_le hE.P_le
  obtain ⟨a1, a2, a3⟩ := touch_spec (approx := approx) hE.num hs hn hy' d1 d2 true false
  obtain ⟨-, -, -, c1, c2, c3, c4, c5, c6, c7⟩ :=
    clk_upd (approx := approx) hE.num (hs.clk y hy') hn y d1 d2 true false
  have hδ := sub_lt_pow (a1.clk y hy').u_lt (hs.clk y hy').u_lt
  obtain ⟨p', g1, g2, g3, g4, g5⟩ := touchLoop_spec (approx := approx) hE hn
    (hδ.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) (E.nbrs y) (hE.nbr y hy) a1
  refine ⟨p', g1, fun z hz => g2 z hz.symm, g3.trans a2, fun z hz => ?_, fun z hz => ?_⟩
  · rcases g4 z hz with (rfl | h) | h
    · exact .inr hy
    · exact .inl h
    · exact .inr h
  · have hfold : E.prop approx n s y d1 d2 = (E.nbrs y).foldl (fun s' a => E.touch approx n s' a.1 0
      (cut E.wd a.2 * ((E.look (E.touch approx n s y d1 d2 true false) y).u - (E.look s y).u))
        false false) (E.touch approx n s y d1 d2 true false) := rfl
    rw [← hfold] at g5
    have gy := g5 y hy
    obtain ⟨k1, k2, k3, k4⟩ := g5 z hz
    rw [a3 y hy', ite_eq_left rfl] at gy
    rw [a3 z (hz.trans_le hE.P_le)] at k1 k2 k3 k4
    rw [cut_eq h1] at c4
    rw [cut_eq h2] at c6
    rw [gy.2.2.1, gy.2.1]
    rw [a3 y hy', ite_eq_left rfl] at k4
    by_cases hzy : z = y
    · subst hzy
      rw [ite_eq_left rfl] at k1 k2 k3 k4
      simp only [ite_true]
      refine ⟨.trans ⟨c1, c2, c3, c7⟩ k1, ?_, k3.trans c5, fun h => absurd rfl h, k4.trans ?_⟩
      · rw [k2, c4]
        exact bmod_modEq _ _
      · rw [c6]
        exact (bmod_modEq _ _).add_right _
    · have hyz : ¬y = z := fun h => hzy h.symm
      rw [ite_eq_right hzy] at k1 k2 k3 k4
      simp only [ite_eq_right hzy, ite_eq_right hyz, add_zero]
      exact ⟨k1, modEq_of_eq k2, k3, fun _ => k2, k4⟩

end CalcProgram

end MinCostFlowRandomizedNearLinear
