module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeNames

/-!
# Helpers for Lemma 8.29: bounds for the matrix of a round
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

section Rows

variable {Out : Type} (B : Subroutines Out) (c : Ctx) (hc : c.Ok) {P : ℕ → Setoid (Fin c.n)} {i : ℕ}
  (hP : IsSequence c.graph P i) (cand : Setoid (Fin c.n)) (isLeft : Fin c.n → Bool)

theorem sum_filter_ne_zero {α : Type*} (f : α → ℕ) (l : List α) :
    ((l.filter fun u => decide (f u ≠ 0)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases h : f u = 0
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.sum_cons, h, Nat.zero_add]
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih, List.map_cons,
        List.sum_cons]

include hc in
theorem crossing_lt (Q : Setoid (Fin c.n)) (v : Fin c.n) : c.graph.crossing Q v < 2 ^ c.κ :=
  hc.lt_pow ((Lemma8_17.crossing_le Q v).trans (by omega))

include hc hP in
/-- The entries of a row sum to `d̄_v`, which is at most `2^κ`. -/
theorem sum_row_lt (row : List (ℕ × ℕ)) (hrow : row ∈ rowsOf B c P i cand isLeft) :
    (row.map Prod.snd).sum < 2 ^ (200 * c.κ) := by
  obtain ⟨hpair, hlen, hrows, -⟩ := rowsOf_spec B c hc hP cand isLeft
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hrow
  have hv' : v < c.n := by omega
  have hget : (rowsOf B c P i cand isLeft).getD v [] = (rowsOf B c P i cand isLeft)[v] := by
    simp [List.getD_eq_getElem?_getD, hv]
  obtain ⟨h1, h2⟩ := hrows _ hrow
  rw [← hget] at h1 h2 ⊢
  have hS : (((rowsOf B c P i cand isLeft).getD v []).map Prod.snd).sum =
      ((List.finRange c.n).map fun u : Fin c.n =>
        weightAt ((rowsOf B c P i cand isLeft).getD v []) u).sum := by
    conv_lhs => rw [row_eq h1 h2]
    rw [List.map_map]
    exact sum_filter_ne_zero (fun u : Fin c.n => weightAt ((rowsOf B c P i cand isLeft).getD v []) u) _
  have hsum := sum_entry c (rowsOf B c P i cand isLeft) ⟨v, hv'⟩ (List.finRange c.n)
  rw [← Fin.sum_univ_def] at hsum
  dsimp only at hsum
  rw [← hS] at hsum
  have hsc : (0 : ℝ) < scale c := by exact_mod_cast scale_pos c hc
  set S := (((rowsOf B c P i cand isLeft).getD v []).map Prod.snd).sum
  rcases Nat.eq_zero_or_pos S with h0 | h0
  · rw [h0]
    exact Nat.two_pow_pos _
  have hd : 0 < c.graph.crossing (P i) ⟨v, hv'⟩ := by
    by_contra hd
    refine absurd hsum ?_
    rw [Finset.sum_eq_zero fun u _ => by
      by_contra h
      exact hd (hpair.support _ u h).1]
    exact (mul_pos (by exact_mod_cast h0) (inv_pos.mpr hsc)).ne
  rw [hpair.row_sum _ hd, roundedDegree, Lemma8_17.up_natCast hd, ← div_eq_mul_inv, eq_div_iff hsc.ne'] at hsum
  have hS' : 2 ^ Nat.clog 2 (c.graph.crossing (P i) ⟨v, hv'⟩) * scale c = S := by exact_mod_cast hsum
  have hlog : Nat.clog 2 (c.graph.crossing (P i) ⟨v, hv'⟩) ≤ c.κ :=
    Nat.clog_le_of_le_pow (crossing_lt c hc _ _).le
  rw [← hS', show 200 * c.κ = c.κ + (128 * c.κ + 71 * c.κ) by omega, pow_add, pow_add]
  refine Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hlog) ?_ (Nat.two_pow_pos _)
  exact hc.scale_lt.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

end Rows

end TreeProgram

end MinCostFlowRandomizedNearLinear
