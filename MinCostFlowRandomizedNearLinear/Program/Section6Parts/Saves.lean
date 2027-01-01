module

public import MinCostFlowRandomizedNearLinear.Paper.Section6

/-!
# The number of saves: one position

Every save ends a save interval in which one of the two conditions of Definition 6.14 was met. So the
integral of `1 + |ν_x| + |ϱ_x|` over this interval is at least `1/256`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SavesBound

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

open Classical in
/-- The number of saves of position `x` at the ticks `1, …, n`. -/
noncomputable def count (X : CalcData R C) (Y : Rounding X) (x : X.Pos) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k => X.MustSave (X.traj Y k) (k + 1) ((X.traj Y (k + 1)).mem x) x).card

/-- The sum of `1 + |ν_x| + |ϱ_x|` over the first `n` ticks. -/
noncomputable def total (X : CalcData R C) (Y : Rounding X) (x : X.Pos) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 + |X.ν Y k x| + |X.rate Y (X.ν Y k) x|)

/-- The saves so far are paid by the finished save intervals. In the current save interval both quantities
of Definition 6.14 are bounded by the integral. -/
theorem count_inv (X : CalcData R C) (Y : Rounding X) (x : X.Pos) (n : ℕ) :
    (count X Y x n : ℝ) ≤ 256 * (X.tick * total X Y x ((X.traj Y n).last x)) ∧
    |(X.traj Y n).mem x - (X.traj Y n).saved x| ≤
      X.tick * (total X Y x n - total X Y x ((X.traj Y n).last x)) ∧
    ((n : ℝ) - (X.traj Y n).last x) * X.tick * (1 + |X.ν Y n x|) ≤
      X.tick * (total X Y x n - total X Y x ((X.traj Y n).last x)) := by
  classical
  have ht : 0 < X.tick := by unfold CalcData.tick CalcData.bigR; positivity
  induction n with
  | zero => simp [count, total, CalcData.traj]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hS : total X Y x (n + 1) =
        total X Y x n + (1 + |X.ν Y n x| + |X.rate Y (X.ν Y n) x|) := Finset.sum_range_succ _ _
    have hm : (X.traj Y (n + 1)).mem x =
        (X.traj Y n).mem x + X.tick * X.rate Y (X.ν Y n) x := rfl
    -- the two quantities before the save of tick `n + 1`
    have h2' : |(X.traj Y (n + 1)).mem x - (X.traj Y n).saved x| ≤
        X.tick * (total X Y x (n + 1) - total X Y x ((X.traj Y n).last x)) := by
      have e : (X.traj Y (n + 1)).mem x - (X.traj Y n).saved x =
          ((X.traj Y n).mem x - (X.traj Y n).saved x) + X.tick * X.rate Y (X.ν Y n) x := by
        rw [hm]; ring
      have h4 := abs_add_le ((X.traj Y n).mem x - (X.traj Y n).saved x)
        (X.tick * X.rate Y (X.ν Y n) x)
      rw [abs_mul, abs_of_pos ht] at h4
      have h5 : 0 ≤ X.tick * (1 + |X.ν Y n x|) := by positivity
      rw [e, hS]
      linarith
    have h3' : (((n + 1 : ℕ) : ℝ) - (X.traj Y n).last x) * X.tick * (1 + |X.ν Y n x|) ≤
        X.tick * (total X Y x (n + 1) - total X Y x ((X.traj Y n).last x)) := by
      have h5 : 0 ≤ X.tick * |X.rate Y (X.ν Y n) x| := by positivity
      rw [hS]
      push_cast
      linarith
    by_cases hs : X.MustSave (X.traj Y n) (n + 1) ((X.traj Y (n + 1)).mem x) x
    · have hl : (X.traj Y (n + 1)).last x = n + 1 := ite_eq_left hs
      have hw : (X.traj Y (n + 1)).saved x = (X.traj Y (n + 1)).mem x := ite_eq_left hs
      have hc : count X Y x (n + 1) = count X Y x n + 1 := by
        unfold count
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hs,
          Finset.card_insert_of_notMem (by simp)]
      have hbig : 1 / 256 ≤ X.tick * (total X Y x (n + 1) - total X Y x ((X.traj Y n).last x)) := by
        rcases hs with hs | hs
        · exact hs.trans h2'
        · refine le_trans ?_ h3'
          simpa [CalcData.ν] using hs
      rw [hl, hw, hc]
      refine ⟨?_, by simp, by simp⟩
      push_cast
      linarith
    · have hl : (X.traj Y (n + 1)).last x = (X.traj Y n).last x := ite_eq_right hs
      have hw : (X.traj Y (n + 1)).saved x = (X.traj Y n).saved x := ite_eq_right hs
      have hν : X.ν Y (n + 1) x = X.ν Y n x := congrArg X.β hw
      have hc : count X Y x (n + 1) = count X Y x n := by
        unfold count
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hs]
      rw [hl, hw, hc, hν]
      exact ⟨h1, h2', h3'⟩

/-- The number of saves of one position is at most `256 ∫ (1 + |ν_x| + |ϱ_x|)`. -/
theorem count_le (X : CalcData R C) (Y : Rounding X) (x : X.Pos) (n : ℕ) :
    (count X Y x n : ℝ) ≤ 256 * (X.tick * total X Y x n) := by
  obtain ⟨h1, h2, -⟩ := count_inv X Y x n
  have h3 := (abs_nonneg _).trans h2
  linarith

/-- The sum over all positions of `1 + |ν_x| + |ϱ_x|`, with `|ϱ_x| ≤ 1 + ϱ_x²`, the number of positions, and
Lemma 6.13. -/
theorem tick_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) (ν : X.Pos → ℝ) :
    ∑ x, (1 + |ν x| + |X.rate Y ν x|) ≤
      ∑ x, |ν x| + 2 * ∑ x, X.F ν x ^ 2 + (12 + 32 * X.ε ^ 2) * (X.H ^ 2 * X.D) := by
  have h1 : ∑ x, (1 + |ν x| + |X.rate Y ν x|) ≤ ∑ x, (2 + |ν x| + X.rate Y ν x ^ 2) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 := sq_nonneg (|X.rate Y ν x| - 1)
    have h3 := sq_abs (X.rate Y ν x)
    have h4 := abs_nonneg (X.rate Y ν x)
    have h5 : (|X.rate Y ν x| - 1) ^ 2 = |X.rate Y ν x| ^ 2 - 2 * |X.rate Y ν x| + 1 := by ring
    linarith
  have h2 : ∑ x, (2 + |ν x| + X.rate Y ν x ^ 2) =
      2 * (Fintype.card X.Pos : ℝ) + ∑ x, |ν x| + ∑ x, X.rate Y ν x ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm]
  have h3 := (CalcData.lemma_6_6 hX).1.1
  have h4 := (CalcData.lemma_6_13 hX Y ν).2.2.1
  linarith

end SavesBound

end MinCostFlowRandomizedNearLinear
