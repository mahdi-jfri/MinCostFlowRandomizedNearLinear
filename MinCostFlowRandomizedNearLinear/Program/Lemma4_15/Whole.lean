module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Flow

/-!
# The whole program
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

open Lemma4_15

variable {x : Inst} {h : ℕ}

/-- The lengths of the arrays. -/
def lens (x : Inst) : Fin 9 → ℕ :=
  ![2 * (x.m + x.n), 2 * (x.m + x.n), x.n + 1, x.n + 1, x.m + x.n, x.m + x.n, x.m + x.n, x.n + 1, x.n + 1]

/-- The amounts that an array stores. -/
def amts (x : Inst) (l : List ℕ) (a : Fin (x.m + x.n)) : ℕ := l.getD a 0

/-- The setup builds the graph with the temporary arcs. -/
theorem Pre.built {B : ℕ} (hG : Good x h B) {s₀ s : ST} (hP : Pre x x.m x.n s₀ s) :
    Built x (s.2 0) (amts x (s.2 4)) where
  tl_lt := hG.tl_lt
  hd_lt := hG.hd_lt
  ends i hi := by
    rw [Nat.two_mul]
    exact hP.ends i hi
  temp v hv := by
    obtain ⟨-, h1, h2⟩ := hP.temp v hv
    rw [Nat.two_mul]
    refine ⟨fun g => h1 ?_, fun g => h2 ?_⟩ <;> (unfold exc at g; omega)
  amt i := hP.amt i i.isLt
  temp_amt v := by
    have h1 : amts x (s.2 4) (Fin.natAdd x.m v) = _ := (hP.temp v v.isLt).1
    rw [h1, exc]
    push_cast
    rcases le_total (inn x v x.m) (outf x v x.m) with g | g
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega

theorem Pre.lt {B : ℕ} (hG : Good x h B) {s₀ s : ST} (hP : Pre x x.m x.n s₀ s)
    (a : Fin (x.m + x.n)) : amts x (s.2 4) a < 2 ^ B := by
  unfold amts
  by_cases ha : (a : ℕ) < x.m
  · rw [hP.amt a ha]
    exact hG.f_lt a ha
  · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ha)
    have hvn : v < x.n := by have := a.isLt; omega
    have h1 := hG.inn_lt v hvn
    have h2 := hG.outf_lt v hvn
    rw [hv, (hP.temp v hvn).1]
    omega

theorem Pre.e_le {B : ℕ} (hG : Good x h B) {s₀ s : ST} (hP : Pre x x.m x.n s₀ s) :
    ∀ i < 2 * (x.m + x.n), (s.2 0).getD i 0 ≤ x.n := by
  have key : ∀ a < x.m + x.n, (s.2 0).getD (a + a) 0 ≤ x.n ∧ (s.2 0).getD (a + a + 1) 0 ≤ x.n := by
    intro a ha
    by_cases ham : a < x.m
    · obtain ⟨h1, h2⟩ := hP.ends a ham
      rw [h1, h2]
      exact ⟨(hG.tl_lt a ham).le, (hG.hd_lt a ham).le⟩
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ham)
      obtain ⟨-, h1, h2⟩ := hP.temp v (by omega)
      by_cases hc : outf x v x.m < inn x v x.m
      · rw [(h1 hc).1, (h1 hc).2]
        omega
      · rw [(h2 hc).1, (h2 hc).2]
        omega
  intro i hi
  rcases Nat.even_or_odd' i with ⟨c, hc | hc⟩
  · rw [hc, Nat.two_mul]
    exact (key c (by omega)).1
  · rw [hc, Nat.two_mul]
    exact (key c (by omega)).2

/-- The program finds the rounded amounts in `O((n + k) (l + 1))` steps. -/
theorem main_ok {B : ℕ} (hG : Good x h B) (hb : ∑ v : Fin x.n, ((x.bp v : ℤ) - x.bn v) = 0)
    (hsum : ∑ v : Fin x.n, |exc x v| < 2 ^ x.l) :
    Ok h x.env mainC (zeroSt 9 (lens x)) fun s' t => t ≤ 100 * ((x.m + x.n) * (x.l + 1)) ∧
      (s'.2 4).length = x.m + x.n ∧ (∀ i < x.m, ∀ c, x.f i = 2 ^ x.l * c → (s'.2 4).getD i 0 = c) ∧
      (∀ i < x.m, ∀ c, x.f i ≤ 2 ^ x.l * c → (s'.2 4).getD i 0 ≤ c) ∧
      ∀ v < x.n, ∑ i : Fin x.m, ((ind (x.hd i) v : ℤ) - ind (x.tl i) v) * (s'.2 4).getD i 0 =
        (x.bp v : ℤ) - x.bn v := by
  have hf := hG.fits
  obtain ⟨k1, k2⟩ := kE_ok (x := x) (h := h) (by omega) (zeroSt 9 (lens x))
  unfold mainC
  rw [ok_ite, k2]
  refine ⟨trivial, k1, fun hK => ?_, fun hK => ?_⟩
  swap
  · -- Without vertices and arcs there is nothing to do.
    rw [ok_skip]
    simp only [Ex.eval] at hK
    refine ⟨Nat.zero_le _, List.length_replicate .., fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun v hv => absurd hv (by omega)⟩
  simp only [Ex.eval] at hK
  rw [ok_seq]
  refine (excess_ok hG (List.length_replicate ..) (List.length_replicate ..) (List.length_replicate ..)
    (List.length_replicate ..)).mono ?_
  rintro s₁ t₁ ⟨rfl, hP₁⟩
  rw [ok_seq]
  refine (temp_ok hG hP₁).mono ?_
  rintro s₂ t₂ ⟨rfl, hP⟩
  rw [ok_seq]
  refine (adj_ok hf rfl hP.l0 (hP.e_le hG) ((congrArg _ hP.a1).trans (List.length_replicate ..))
    hP.a2).mono ?_
  rintro s₃ t₃ ⟨rfl, g1, g2, g3, g4, g5, g6, g7⟩
  have hbu := hP.built hG
  have hS : Stat x h (s₂.2 0) (s₃.2 1) := ⟨hf, hP.l0, g1, hP.e_le hG⟩
  refine (rounds_ok hS g2 (hP.lt hG) hG.bits hG.l_le (fun v => ?_) (s := s₃) ⟨g3, rfl, rfl, ?_, ?_, ?_, ?_,
    fun a => by rw [g5]; rfl⟩).mono ?_
  · rw [net_built hbu, sum_exc hG.tl_lt hG.hd_lt hb]
    split_ifs
    · exact dvd_mul_left _ _
    · exact dvd_zero _
    · exact dvd_zero _
  · rw [g4, hP.a3]
    exact List.length_replicate ..
  · rw [g6, hP.a5]
    exact List.length_replicate ..
  · rw [g7, hP.a6]
    exact List.length_replicate ..
  · rw [g5]
    exact hP.l4
  rintro s₄ t₄ ⟨ht, M', h1, h2⟩
  have hget : ∀ i : Fin x.m, (s₄.2 4).getD i 0 = M' (Fin.castAdd x.n i) := fun i =>
    h1.amt (Fin.castAdd x.n i)
  refine ⟨?_, h1.l4, fun i hi c hc => ?_, fun i hi c hc => ?_, fun v hv => ?_⟩
  · have e1 : 100 * ((x.m + x.n) * (x.l + 1)) = 100 * (x.l * (x.m + x.n)) + 100 * (x.m + x.n) := by
      ring
    have e2 : x.l * (15 * (x.m + x.n) + 6) = 15 * (x.l * (x.m + x.n)) + 6 * x.l := by ring
    have e3 : x.l ≤ x.l * (x.m + x.n) := Nat.le_mul_of_pos_right _ hK
    omega
  · exact (hget ⟨i, hi⟩).trans (h2.keep _ c ((hbu.amt ⟨i, hi⟩).trans hc))
  · exact (hget ⟨i, hi⟩).trans_le (h2.le _ c ((hbu.amt ⟨i, hi⟩).trans_le hc))
  · simp only [hget]
    exact final hbu hsum h2 hv

end EulerProgram

end MinCostFlowRandomizedNearLinear
