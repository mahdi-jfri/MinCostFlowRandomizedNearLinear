module

public import Mathlib.Algebra.BigOperators.Field
public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms

/-!
# Averages over the outcomes

`average_update` is the independence of the random numbers: to average over all outcomes, we may first
average over one number while the others stay fixed. `average_pick` is the law of a partner.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

namespace Lemma8_17

section Average

variable {Ω : Type*} [Fintype Ω]

theorem average_mono {X Y : Ω → ℝ} (h : ∀ o, X o ≤ Y o) : average X ≤ average Y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun o _ => h o) (Nat.cast_nonneg _)

theorem average_add (X Y : Ω → ℝ) : average (fun o => X o + Y o) = average X + average Y := by
  simp only [average, Finset.sum_add_distrib, add_div]

theorem average_const_mul (c : ℝ) (X : Ω → ℝ) : average (fun o => c * X o) = c * average X := by
  simp only [average, ← Finset.mul_sum, mul_div_assoc]

theorem average_const [Nonempty Ω] (c : ℝ) : average (fun _ : Ω => c) = c := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [average, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp

theorem average_sum {κ : Type*} (s : Finset κ) (X : κ → Ω → ℝ) :
    average (fun o => ∑ k ∈ s, X k o) = ∑ k ∈ s, average (X k) := by
  simp only [average]
  rw [Finset.sum_comm, Finset.sum_div]

theorem average_nonneg {X : Ω → ℝ} (h : ∀ o, 0 ≤ X o) : 0 ≤ average X :=
  div_nonneg (Finset.sum_nonneg fun o _ => h o) (Nat.cast_nonneg _)

/-- To average over all outcomes, first average over the number `a`. -/
theorem average_update {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (a : ι)
    (X : (ι → α) → ℝ) :
    average X = average fun o => average fun x => X (Function.update o a x) := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let e : (ι → α) × α → (ι → α) × α := fun p => (Function.update p.1 a p.2, p.1 a)
  have he : Function.Involutive e := by
    rintro ⟨o, x⟩
    simp [e]
  have h : ∑ o, ∑ x, X (Function.update o a x) = Fintype.card α * ∑ o, X o := by
    calc ∑ o, ∑ x, X (Function.update o a x) = ∑ p : (ι → α) × α, X (e p).1 :=
          (Fintype.sum_prod_type (fun p : (ι → α) × α => X (e p).1)).symm
      _ = ∑ p : (ι → α) × α, X p.1 := Equiv.sum_comp he.toPerm fun p : (ι → α) × α => X p.1
      _ = ∑ o, ∑ _x : α, X o := Fintype.sum_prod_type (fun p : (ι → α) × α => X p.1)
      _ = _ := by simp [Finset.mul_sum]
  simp only [average]
  rw [← Finset.sum_div, h, mul_div_cancel_left₀ _ hα]

end Average

/-- The number of the integers `a < N` in an interval of length `c`. -/
theorem sum_interval {N X c : ℕ} (h : X + c ≤ N) (g : ℝ) :
    ∑ a : Fin N, (if X ≤ (a : ℕ) ∧ (a : ℕ) < X + c then g else 0) = c * g := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if X ≤ a ∧ a < X + c then g else 0) N, ← Finset.sum_filter]
  have : (Finset.range N).filter (fun a => X ≤ a ∧ a < X + c) = Finset.Ico X (X + c) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left]

/-- The first entry of the list at which the partial sum exceeds `ω`. -/
theorem findIdx_spec {V : Type*} {row : List V} {S : ℕ → ℝ} {p : V → Bool} {ω : ℝ}
    (hp : ∀ k (hk : k < row.length), p row[k] = true ↔ ω < S (k + 1)) (h0 : S 0 ≤ ω)
    (hS : ω < S row.length) :
    ∃ k, k < row.length ∧ row.findIdx p = k ∧ S k ≤ ω ∧ ω < S (k + 1) := by
  have hpos : 0 < row.length := by
    rcases Nat.eq_zero_or_pos row.length with h | h
    · rw [h] at hS
      exact absurd hS (not_lt.mpr h0)
    · exact h
  have hlt : row.findIdx p < row.length := by
    rw [List.findIdx_lt_length]
    refine ⟨row[row.length - 1], List.getElem_mem _, (hp _ (by omega)).mpr ?_⟩
    rwa [Nat.sub_add_cancel hpos]
  refine ⟨row.findIdx p, hlt, rfl, ?_, (hp _ hlt).mp List.findIdx_getElem⟩
  rcases Nat.eq_zero_or_pos (row.findIdx p) with h | h
  · rwa [h]
  · have := List.not_of_lt_findIdx (p := p) (xs := row) (i := row.findIdx p - 1) (by omega)
    have h' := mt (hp (row.findIdx p - 1) (by omega)).mpr (by simpa using this)
    rwa [Nat.sub_add_cancel h, not_lt] at h'

/-- If `q ω` is the entry of the row at which the partial sum of `c / N` exceeds `ω`, then `q ω = u` holds
for exactly `c u` of the `N` numbers `ω = a / N`. -/
theorem average_pick {V : Type*} [Fintype V] {N : ℕ} (hN : 0 < N) {row : List V}
    (hn : row.Nodup) (hmem : ∀ u, u ∈ row) {c : V → ℕ} (hc : ∑ u, c u = N) {q : ℝ → V}
    (hq : ∀ ω, 0 ≤ ω → ω < 1 → ∃ k, ∃ hk : k < row.length, q ω = row[k] ∧
      (((row.take k).map c).sum : ℕ) / (N : ℝ) ≤ ω ∧
      ω < (((row.take (k + 1)).map c).sum : ℕ) / (N : ℝ)) (g : V → ℝ) :
    average (fun a : Fin N => g (q ((a : ℕ) / (N : ℝ)))) = ∑ u, (c u : ℝ) / N * g u := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let S : ℕ → ℕ := fun k => ((row.take k).map c).sum
  have hsucc : ∀ k (hk : k < row.length), S (k + 1) = S k + c row[k] := by
    intro k hk
    simp only [S, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hmono : Monotone S := by
    refine monotone_nat_of_le_succ fun k => ?_
    by_cases hk : k < row.length
    · rw [hsucc k hk]
      exact Nat.le_add_right _ _
    · simp only [S]
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have hlen : S row.length = N := by
    simp only [S, List.take_length]
    rw [← hc, ← List.sum_toFinset _ hn]
    congr 1
    ext u
    simp [hmem u]
  have key : ∀ (k : ℕ) (hk : k < row.length) (a : Fin N),
      q ((a : ℕ) / (N : ℝ)) = row[k] ↔ S k ≤ (a : ℕ) ∧ (a : ℕ) < S k + c row[k] := by
    intro k hk a
    obtain ⟨l, hl, h1, h2, h3⟩ := hq ((a : ℕ) / (N : ℝ)) (by positivity)
      ((div_lt_one hN').mpr (by exact_mod_cast a.2))
    rw [div_le_div_iff_of_pos_right hN'] at h2
    rw [div_lt_div_iff_of_pos_right hN'] at h3
    have h2' : S l ≤ (a : ℕ) := by exact_mod_cast h2
    have h3' : (a : ℕ) < S (l + 1) := by exact_mod_cast h3
    rw [← hsucc k hk, h1, hn.getElem_inj_iff]
    constructor
    · rintro rfl
      exact ⟨h2', h3'⟩
    · rintro ⟨h4, h5⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hmono (show l + 1 ≤ k by omega)
        omega
      · have := hmono (show k + 1 ≤ l by omega)
        omega
  have hfib : ∀ u, ∑ a : Fin N, (if q ((a : ℕ) / (N : ℝ)) = u then g u else 0) = c u * g u := by
    intro u
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem u)
    rw [← sum_interval (X := S k) (c := c row[k]) (N := N)]
    · exact Finset.sum_congr rfl fun a _ => by simp only [key k hk a]
    · rw [← hsucc k hk, ← hlen]
      exact hmono hk
  have hsum : ∑ a : Fin N, g (q ((a : ℕ) / (N : ℝ))) = ∑ u, (c u : ℝ) * g u := by
    calc ∑ a : Fin N, g (q ((a : ℕ) / (N : ℝ)))
        = ∑ a : Fin N, ∑ u, (if q ((a : ℕ) / (N : ℝ)) = u then g u else 0) :=
          Finset.sum_congr rfl fun a _ => by simp
      _ = ∑ u, ∑ a : Fin N, (if q ((a : ℕ) / (N : ℝ)) = u then g u else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun u _ => hfib u
  rw [average, hsum, Fintype.card_fin, Finset.sum_div]
  exact Finset.sum_congr rfl fun u _ => by ring

end Lemma8_17

end MinCostFlowRandomizedNearLinear
