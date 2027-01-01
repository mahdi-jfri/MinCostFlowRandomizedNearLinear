module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Averages over random bits

The average of a function over all lists of `n` bits, with its recursion by the first bit.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Attempts

open scoped ENNReal

/-- The average of `f` over all lists of `n` bits. -/
noncomputable def average (n : ℕ) (f : List Bool → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ β : Fin n → Bool, f (List.ofFn β)) / 2 ^ n

theorem average_zero (f : List Bool → ℝ≥0∞) : average 0 f = f [] := by
  simp [average]

theorem average_succ (n : ℕ) (f : List Bool → ℝ≥0∞) :
    average (n + 1) f =
      (average n (fun l => f (false :: l)) + average n (fun l => f (true :: l))) / 2 := by
  have hsum : ∑ β : Fin (n + 1) → Bool, f (List.ofFn β) =
      ∑ β : Fin n → Bool, f (false :: List.ofFn β) + ∑ β : Fin n → Bool, f (true :: List.ofFn β) := by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type]
    rw [Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv, List.ofFn_succ]
  simp only [average, hsum, ENNReal.div_eq_inv_mul, pow_succ]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]
  ring

theorem average_mono {n : ℕ} {f g : List Bool → ℝ≥0∞} (h : ∀ l, l.length = n → f l ≤ g l) :
    average n f ≤ average n g := by
  unfold average
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun β _ => h _ List.length_ofFn) _

theorem average_add (n : ℕ) (f g : List Bool → ℝ≥0∞) :
    average n (fun l => f l + g l) = average n f + average n g := by
  simp [average, Finset.sum_add_distrib, ENNReal.add_div]

theorem average_const (n : ℕ) (c : ℝ≥0∞) : average n (fun _ => c) = c := by
  induction n with
  | zero => simp [average_zero]
  | succ n ih => rw [average_succ, ih, ENNReal.add_div, ENNReal.add_halves]

open scoped Classical in
/-- If `p` holds for at least `3/4` of the lists, then the average of a function that is `0` on `p` and `M`
elsewhere is at most `M / 4`. -/
theorem average_fail {n : ℕ} {p : List Bool → Prop} (M : ℝ≥0∞)
    (h : (3 / 4 : ℝ) ≤ ((Finset.univ.filter fun β : Fin n → Bool => p (List.ofFn β)).card : ℝ) / 2 ^ n) :
    average n (fun l => if p l then 0 else M) ≤ M / 4 := by
  set A := Finset.univ.filter fun β : Fin n → Bool => p (List.ofFn β)
  set F := Finset.univ.filter fun β : Fin n → Bool => ¬p (List.ofFn β)
  have hcard : A.card + F.card = 2 ^ n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
      (fun β => p (List.ofFn β))
    simpa using this
  have hF : 4 * F.card ≤ 2 ^ n := by
    rw [le_div_iff₀ (by positivity)] at h
    have h2 : (A.card : ℝ) + F.card = 2 ^ n := by exact_mod_cast hcard
    have h3 : (4 : ℝ) * F.card ≤ 2 ^ n := by linarith
    exact_mod_cast h3
  have hsum : ∑ β : Fin n → Bool, (if p (List.ofFn β) then (0 : ℝ≥0∞) else M) = F.card * M := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hp : p (List.ofFn β) <;> simp [hp]
  unfold average
  rw [hsum]
  refine ENNReal.div_le_of_le_mul ?_
  have hF' : (4 : ℝ≥0∞) * F.card ≤ 2 ^ n := by exact_mod_cast hF
  calc (F.card : ℝ≥0∞) * M = M / 4 * (4 * F.card) := by
        rw [← mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp), mul_comm]
    _ ≤ M / 4 * 2 ^ n := by gcongr

end MinCostFlowRandomizedNearLinear.Attempts
