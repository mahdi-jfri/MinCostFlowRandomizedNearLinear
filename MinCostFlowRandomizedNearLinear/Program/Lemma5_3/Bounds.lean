module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Loops
public import MinCostFlowRandomizedNearLinear.Paper.Section5Defs

/-!
# Lemma 5.3: bounds on numbers of bits

All lists of the algorithm have at most `O(σ κ²)` entries, so their positions have `O(h)` bits, and
sorting them takes `O(σ κ³)` word operations.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem kappa_le {h : ℕ} (hh : 1 ≤ h) : kappa h ≤ 512 * h := by
  have h0 : 1 < 256 * h := by omega
  have h1 : 2 ^ (Nat.clog 2 (256 * h)).pred < 256 * h := Nat.pow_pred_clog_lt_self 2 h0
  have h2 : 0 < Nat.clog 2 (256 * h) := Nat.clog_pos Nat.one_lt_two h0
  have h3 : kappa h = 2 ^ (Nat.clog 2 (256 * h)).pred * 2 := by
    rw [← pow_succ]
    exact congrArg (2 ^ ·) (Nat.succ_pred_eq_of_pos h2).symm
  omega

theorem clog_eq_size {n : ℕ} (hn : 1 ≤ n) : Nat.clog 2 n = Nat.size (n - 1) := by
  refine le_antisymm (Nat.clog_le_of_le_pow ?_) (Nat.size_le.mpr ?_)
  · have := Nat.lt_size_self (n - 1)
    omega
  · have := Nat.le_pow_clog one_lt_two n
    omega

section

variable {h S q K : ℕ} (hh : 64 ≤ h) (hS : S ≤ 2 ^ h) (hq : q ≤ K * (S * kappa h ^ 2))

include hh hS hq

theorem bits_le : Nat.size q ≤ (K + 18) * (h + 1) := by
  have h1 : kappa h ≤ 2 ^ (9 + h) := by
    rw [pow_add]
    exact (kappa_le (by omega)).trans (Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le)
  have h2 : S * kappa h ^ 2 ≤ 2 ^ (18 + 3 * h) := by
    refine (Nat.mul_le_mul hS (Nat.pow_le_pow_left h1 2)).trans_eq ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have h3 : q < 2 ^ (K + (18 + 3 * h)) := by
    refine hq.trans_lt ?_
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ h2).trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self
      (Nat.two_pow_pos _))
  refine (Nat.size_le.mpr h3).trans ?_
  have h4 : (K + 18) * (h + 1) = K * h + K + 18 * h + 18 := by ring
  omega

theorem time_le : q * (Nat.size q + 1) ≤ K * (K + 19) * (S * kappa h ^ 9) := by
  have h1 := bits_le hh hS hq
  have h2 : 256 * h ≤ kappa h := Nat.le_pow_clog one_lt_two _
  have h3 : Nat.size q + 1 ≤ (K + 19) * kappa h := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (by omega : h + 1 ≤ kappa h))
    have h4 : (K + 19) * (h + 1) = (K + 18) * (h + 1) + (h + 1) := by ring
    omega
  calc q * (Nat.size q + 1) ≤ K * (S * kappa h ^ 2) * ((K + 19) * kappa h) := Nat.mul_le_mul hq h3
    _ = K * (K + 19) * (S * kappa h ^ 3) := by ring
    _ ≤ K * (K + 19) * (S * kappa h ^ 9) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num)))

end

theorem pow_le {h S : ℕ} (hh : 64 ≤ h) {i : ℕ} (hi : i ≤ 9) : S * kappa h ^ i ≤ S * kappa h ^ 9 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := Nat.le_pow_clog one_lt_two (256 * h); unfold kappa; omega) hi)

/-- Grouping, when the size of the word is `h` and the time is `S κ^9`. -/
theorem bucketRule {X Y : Type*} {A : Layout X} {B : Layout Y} {dom : X → Prop} {size T n S : X → ℕ}
    {l : X → List (ℕ × Y)} (hn : Computes A .nat n dom size T)
    (hl : Computes A (Layout.nat.prod B).list l dom size T)
    (hS : ∀ x, dom x → 64 ≤ size x ∧ S x ≤ 2 ^ size x ∧ S x * kappa (size x) ^ 9 ≤ T x) (K : ℕ)
    (h : ∀ x, dom x → n x + (l x).length ≤ K * (S x * kappa (size x) ^ 2)) :
    Computes A B.list.list (fun x => bucket (n x) (l x)) dom size T := by
  refine app (F := fun x => (n x, l x)) (computes_bucket B) (pair hn hl) (K * (K + 19) + K + 18)
    fun x hx => ⟨trivial, ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := hS x hx
    have h3 := bits_le h1 h2 ((Nat.le_add_left _ _).trans (h x hx))
    refine h3.trans (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨h1, h2, h3⟩ := hS x hx
    dsimp only
    have h4 : Nat.size (l x).length ≤ Nat.size (n x + (l x).length) := Nat.size_le_size (by omega)
    refine (Nat.mul_le_mul_left _ (Nat.succ_le_succ h4)).trans ((time_le h1 h2 (h x hx)).trans ?_)
    exact Nat.mul_le_mul (by omega) (by omega)

/-- The parameter `κ`. -/
theorem kappaRule {X : Type*} {A : Layout X} {dom : X → Prop} {size T : X → ℕ}
    (hs : Computes A .nat size dom size T) (h : ∀ x, dom x → 1 ≤ size x ∧ kappa (size x) ≤ T x) :
    Computes A .nat (fun x => kappa (size x)) dom size T := by
  have hb : ∀ n, Nat.size n ≤ n := size_le_self
  have h1 : Computes A .nat (fun x => size x * 2 ^ 8) dom size T :=
    app (F := fun x => (size x, 8)) computes_shiftLeft (pair hs (natConst 8)) 8 fun x _ =>
      ⟨trivial, by have := hb (size x); dsimp only; omega, Nat.zero_le _⟩
  have h2 : Computes A .nat (fun x => size x * 2 ^ 8 - 1) dom size T :=
    app (F := fun x => (size x * 2 ^ 8, 1)) computes_sub (pair h1 (natConst 1)) 300 fun x _ =>
      ⟨trivial, by have := hb (size x * 2 ^ 8); have := hb 1; dsimp only [bits₂]; omega, Nat.zero_le _⟩
  have hc : ∀ x, dom x → Nat.clog 2 (256 * size x) = Nat.size (size x * 2 ^ 8 - 1) := fun x hx => by
    have := (h x hx).1
    rw [clog_eq_size (by omega)]
    congr 2
    omega
  have h3 : Computes A .nat (fun x => Nat.size (size x * 2 ^ 8 - 1)) dom size T :=
    app (F := fun x => size x * 2 ^ 8 - 1) computes_size h2 300 fun x hx => by
      have g1 := hb (size x * 2 ^ 8 - 1)
      have g2 := (h x hx).2
      have g3 : Nat.clog 2 (256 * size x) < kappa (size x) := Nat.lt_two_pow_self
      rw [hc x hx] at g3
      exact ⟨trivial, by omega, by omega⟩
  refine congr (app (F := fun x => (1, Nat.size (size x * 2 ^ 8 - 1))) computes_shiftLeft
    (pair (natConst 1) h3) 300 fun x _ => ⟨trivial, ?_, Nat.zero_le _⟩) (fun _ h => h) fun x hx => ?_
  · have g1 := hb (size x * 2 ^ 8 - 1)
    have g2 := hb 1
    dsimp only
    omega
  · dsimp only
    rw [one_mul, ← hc x hx]
    rfl

end TestProgram

end MinCostFlowRandomizedNearLinear
