module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import MinCostFlowRandomizedNearLinear.Program.Section6.View

/-!
# Lemma 5.6(b): the effect of one save

After every `prop`, the second sums are again the sums of the proposals (`Sum2`), and the proposals belong to
the first sums (`Prop1`). `save_spec` says that `Net.save` saves one position, updates the first sums, and
keeps both facts.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ : Type*} {E : Net S ρ} {approx : ℕ × S × ρ × ℤ → ℤ}

/-- The proposals of the positions in `Q` belong to the first sums. -/
def Prop1 (E : Net S ρ) (approx : ℕ × S × ρ × ℤ → ℤ) (P : ℕ) (Q : ℕ → Prop) (s : Sim) : Prop :=
  ∀ z < P, Q z → (E.look s z).u = E.uOf approx z (E.look s z).s1

/-- The second sums are `K` plus the sums of the proposals. -/
def Sum2 (E : Net S ρ) (P : ℕ) (K : ℕ → ℤ) (s : Sim) : Prop :=
  ∀ z < P, (E.look s z).s2 ≡ K z + ∑ y ∈ Finset.range P, co (E.nbrs y) z * (E.look s y).u
    [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)]

theorem prop_inv {P : ℕ} (hE : NetGr E P) {n : ℕ} (hn : n ≤ 2 ^ E.lT) {p Q : ℕ → Prop} {s : Sim}
    (hs : Good E n p s) {y : ℕ} (hy : y < P) {d1 d2 : ℤ} (h1 : d1.natAbs < 2 ^ E.wd)
    (h2 : d2.natAbs < 2 ^ E.wd) {K : ℕ → ℤ} (hP : Prop1 E approx P Q s) (hS : Sum2 E P K s) :
    Prop1 E approx P (fun z => z = y ∨ Q z) (E.prop approx n s y d1 d2) ∧
      Sum2 E P (fun z => K z + if y = z then d2 else 0) (E.prop approx n s y d1 d2) := by
  obtain ⟨p', -, -, -, -, h⟩ := prop_spec (approx := approx) hE hn hs hy h1 h2
  constructor
  · intro z hz hQ
    obtain ⟨-, -, k3, k4, -⟩ := h z hz
    rw [k3]
    split_ifs with hzy
    · rw [hzy]
    · rw [k4 hzy, hP z hz (hQ.resolve_left hzy)]
  · intro z hz
    obtain ⟨-, -, -, -, k5⟩ := h z hz
    refine k5.trans ?_
    have h3 : ∑ w ∈ Finset.range P, co (E.nbrs w) z * (E.look (E.prop approx n s y d1 d2) w).u =
        ∑ w ∈ Finset.range P, co (E.nbrs w) z * (E.look s w).u +
          co (E.nbrs y) z * ((E.look (E.prop approx n s y d1 d2) y).u - (E.look s y).u) := by
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single y]
      · ring
      · intro w hw hwy
        rw [(h w (Finset.mem_range.1 hw)).2.2.1, ite_eq_right hwy, sub_self]
      · intro h
        exact absurd (Finset.mem_range.2 hy) h
    rw [h3]
    have h4 := ((hS z hz).add_right (if y = z then d2 else 0)).add_right
      (co (E.nbrs y) z * ((E.look (E.prop approx n s y d1 d2) y).u - (E.look s y).u))
    refine h4.trans (modEq_of_eq ?_)
    ring

/-- The loop of `save`. -/
theorem propLoop_spec {P : ℕ} (hE : NetGr E P) {n : ℕ} (hn : n ≤ 2 ^ E.lT) {δ : ℤ}
    (hδ : δ.natAbs < 2 ^ (3002 * E.h)) {K : ℕ → ℤ} (l : List (ℕ × ℤ))
    (hl : ∀ a ∈ l, a.1 < P ∧ a.2.natAbs < 2 ^ (100 * E.h)) :
    ∀ {p : ℕ → Prop} {s : Sim}, Good E n p s → Prop1 E approx P (fun _ => True) s → Sum2 E P K s →
    let s' := l.foldl (fun s a => E.prop approx n s a.1 (cut E.wd a.2 * δ) 0) s
    ∃ p' : ℕ → Prop, Good E n p' s' ∧ (∀ z, p z → p' z) ∧ s'.bad = s.bad ∧ (∀ z, p' z → p z ∨ z < P) ∧
      Prop1 E approx P (fun _ => True) s' ∧ Sum2 E P K s' ∧
      ∀ z < P, Same E n (E.look s z) (E.look s' z) ∧
        (E.look s' z).s1 ≡ (E.look s z).s1 + co l z * δ [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)] := by
  have h0 := hE.num.h_ge
  induction l with
  | nil =>
    intro p s hs h1 h2
    exact ⟨p, hs, fun _ h => h, rfl, fun _ h => .inl h, h1, h2, fun z _ =>
      ⟨.refl _ _, modEq_of_eq (by simp [co])⟩⟩
  | cons a l ih =>
    intro p s hs h1 h2
    obtain ⟨ha1, ha2⟩ := hl a List.mem_cons_self
    have ha3 : cut E.wd a.2 = a.2 := cut_eq (ha2.trans (pow_lt_wd (by omega)))
    have hd : (cut E.wd a.2 * δ).natAbs < 2 ^ E.wd := by
      rw [ha3]
      exact mul_lt_pow ha2 hδ (by unfold Net.wd; omega)
    have h00 : (0 : ℤ).natAbs < 2 ^ E.wd := Nat.two_pow_pos _
    obtain ⟨p1, a1, a2, a3, a4, a5⟩ := prop_spec (approx := approx) hE hn hs ha1 hd h00
    obtain ⟨b1, b2⟩ := prop_inv hE hn hs ha1 hd h00 h1 h2
    obtain ⟨p', g1, g2, g3, g4, g5, g6, g7⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) a1
      (fun z hz _ => b1 z hz (.inr trivial)) (fun z hz => (b2 z hz).trans (modEq_of_eq (by simp)))
    refine ⟨p', g1, fun z hz => g2 z (a2 z (.inl hz)), g3.trans a3, fun z hz => ?_, g5, g6,
      fun z hz => ?_⟩
    · rcases g4 z hz with h | h
      · exact a4 z h
      · exact .inr h
    · obtain ⟨k1, k2, -⟩ := a5 z hz
      obtain ⟨k3, k4⟩ := g7 z hz
      refine ⟨k1.trans k3, k4.trans ((k2.add_right _).trans (modEq_of_eq ?_))⟩
      rw [co_cons, ha3]
      split_ifs <;> ring

theorem dbeta_lt (hE : NetNum E) (a b : ℤ) :
    (betaI E.h E.g a - betaI E.h E.g b).natAbs < 2 ^ (1300 * E.h) := by
  have h1 := natAbs_betaI_le E.h E.g a
  have h2 := natAbs_betaI_le E.h E.g b
  have h3 : 2 ^ (256 * E.h + E.g + 1) < 2 ^ (1300 * E.h) := by
    have := g_le hE
    have := hE.h_ge
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h3
  omega

/-- **One save.** Position `i` is saved at the time `n`. The first sums change by the column of `i` times
the change of its display. -/
theorem save_spec {P : ℕ} (hE : NetGr E P) {n : ℕ} (hn : n ≤ 2 ^ E.lT) {p : ℕ → Prop} {s : Sim}
    (hs : Good E n p s) {i : ℕ} (hi : i < P) {K : ℕ → ℤ} (hP : Prop1 E approx P (fun _ => True) s)
    (hS : Sum2 E P K s) :
    let s' := E.save approx n s i
    let δ := betaI E.h E.g (E.cur n (E.look s i)) - betaI E.h E.g (E.look s i).om
    ∃ p' : ℕ → Prop, Good E n p' s' ∧ (∀ z, p z → p' z) ∧ s'.bad = s.bad ∧ (∀ z, p' z → p z ∨ z < P) ∧
      Prop1 E approx P (fun _ => True) s' ∧ Sum2 E P K s' ∧
      ∀ z < P, E.cur n (E.look s' z) = E.cur n (E.look s z) ∧
        (E.look s' z).om = (if z = i then E.cur n (E.look s i) else (E.look s z).om) ∧
        (E.look s' z).last = (if z = i then n else (E.look s z).last) ∧
        (E.look s' z).acc = (if z = i then (E.look s i).acc + betaI E.h E.g (E.look s i).om *
          ((n - (E.look s i).last : ℕ) : ℤ) else (E.look s z).acc) ∧
        (E.look s' z).s1 ≡ (E.look s z).s1 + ((if i = z then 2 ^ (65 * E.h) else 0) +
          co (E.nbrs i) z) * δ [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)] := by
  intro s' δ
  have h0 := hE.num.h_ge
  have hi' := hi.trans_le hE.P_le
  obtain ⟨a1, a2, a3⟩ := touch_spec (approx := approx) hE.num hs hn hi' 0 0 false true
  obtain ⟨-, -, -, c1, c2, c3, c4, c5, c6, c7⟩ :=
    clk_upd (approx := approx) hE.num (hs.clk i hi') hn i 0 0 false true
  set s1 := E.touch approx n s i 0 0 false true with hs1def
  -- the sums and the proposals did not change yet
  have hsame : ∀ z < P, (E.look s1 z).s1 = (E.look s z).s1 ∧ (E.look s1 z).u = (E.look s z).u ∧
      (E.look s1 z).s2 = (E.look s z).s2 := by
    intro z hz
    rw [a3 z (hz.trans_le hE.P_le)]
    split_ifs with h
    · subst h
      refine ⟨?_, c5, ?_⟩
      · rw [c4, cut_eq (by simp), add_zero]
        exact (hs.clk _ hi').s1_mod
      · rw [c6, cut_eq (by simp), add_zero]
        exact (hs.clk _ hi').s2_mod
    · exact ⟨rfl, rfl, rfl⟩
  have hP1 : Prop1 E approx P (fun _ => True) s1 := fun z hz h => by
    rw [(hsame z hz).1, (hsame z hz).2.1]
    exact hP z hz h
  have hS1 : Sum2 E P K s1 := fun z hz => by
    rw [(hsame z hz).2.2]
    refine (hS z hz).trans (modEq_of_eq ?_)
    rw [Finset.sum_congr rfl fun y hy => by rw [← (hsame y (Finset.mem_range.1 hy)).2.1]]
  have hδ : δ.natAbs < 2 ^ (1300 * E.h) := dbeta_lt hE.num _ _
  have hδ' : δ.natAbs < 2 ^ (3002 * E.h) :=
    hδ.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hδ2 : (δ * 2 ^ (65 * E.h)).natAbs < 2 ^ E.wd := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    refine (Nat.mul_lt_mul_of_pos_right hδ (Nat.pow_pos (by norm_num))).trans ?_
    change 2 ^ _ * 2 ^ _ < _
    rw [← pow_add]
    exact pow_lt_wd (by omega)
  have h00 : (0 : ℤ).natAbs < 2 ^ E.wd := Nat.two_pow_pos _
  have hsave : s' = (E.nbrs i).foldl (fun s a => E.prop approx n s a.1 (cut E.wd a.2 * δ) 0)
      (E.prop approx n s1 i (δ * 2 ^ (65 * E.h)) 0) := by
    have h1 : (E.look s1 i).om = E.cur n (E.look s i) := by
      rw [a3 i hi', ite_eq_left rfl]
      exact c2
    have h2 : δ = betaI E.h E.g (E.look s1 i).om - betaI E.h E.g (E.look s i).om := by rw [h1]
    rw [h2]
    rfl
  obtain ⟨p1, b1, b2, b3, b4, b5⟩ := prop_spec (approx := approx) hE hn a1 hi hδ2 h00
  obtain ⟨d1, d2⟩ := prop_inv hE hn a1 hi hδ2 h00 hP1 hS1
  obtain ⟨p', g1, g2, g3, g4, g5, g6, g7⟩ := propLoop_spec (approx := approx) (K := K) hE hn hδ'
    (E.nbrs i)
    (hE.nbr i hi) b1 (fun z hz _ => d1 z hz (.inr trivial))
    (fun z hz => (d2 z hz).trans (modEq_of_eq (by simp)))
  rw [← hsave] at g1 g3 g5 g6 g7
  refine ⟨p', g1, fun z hz => g2 z (b2 z (.inl (.inr hz))), g3.trans (b3.trans a2), fun z hz => ?_,
    g5, g6, fun z hz => ?_⟩
  · rcases g4 z hz with h | h
    · rcases b4 z h with (rfl | h) | h
      · exact .inr hi
      · exact .inl h
      · exact .inr h
    · exact .inr h
  · obtain ⟨k1, k2, -⟩ := b5 z hz
    obtain ⟨k3, k4⟩ := g7 z hz
    have k5 := k1.trans k3
    have hs1z : (E.look s' z).s1 ≡ (E.look s z).s1 + ((if i = z then 2 ^ (65 * E.h) else 0) +
          co (E.nbrs i) z) * δ [ZMOD ((2 ^ (E.md + 1) : ℕ) : ℤ)] := by
      refine k4.trans ((k2.add_right _).trans (modEq_of_eq ?_))
      rw [(hsame z hz).1]
      split_ifs <;> ring
    refine ⟨?_, ?_, ?_, ?_, hs1z⟩
    · rw [k5.cur, a3 z (hz.trans_le hE.P_le)]
      split_ifs with h
      · rw [h]
        exact c1
      · rfl
    · rw [k5.om, a3 z (hz.trans_le hE.P_le)]
      split_ifs with h
      · exact c2
      · rfl
    · rw [k5.last, a3 z (hz.trans_le hE.P_le)]
      split_ifs with h
      · exact c3
      · rfl
    · rw [k5.acc, a3 z (hz.trans_le hE.P_le)]
      split_ifs with h
      · exact c7
      · rfl

end CalcProgram

end MinCostFlowRandomizedNearLinear
