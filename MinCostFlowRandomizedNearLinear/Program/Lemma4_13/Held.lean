module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Scatter
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Steps

/-!
# Lemma 4.13: more rules

Data that are already stored, small numbers, and optional objects.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

variable {Γ Γ' X Y Z σ : Type*} {G : Layout Γ} {G' : Layout Γ'} {A : Layout X} {B : Layout Y}
  {C : Layout Z} {D : Γ → Prop} {h t : Γ → ℕ}

/-! ## Stored data -/

/-- The object `F x` is part of the input `x`. -/
def Held (G : Layout Γ) (B : Layout Y) (F : Γ → Y) : Prop :=
  Computes G B F (fun _ => True) (fun _ => 0) (fun _ => 0)

theorem Held.run {F : Γ → Y} (hF : Held G B F) : Computes G B F D h t :=
  app hF self (fun _ _ => trivial) 0 (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem held_self : Held G G fun x => x := self

theorem Held.fst {F : Γ → Y × Z} (hF : Held G (B.prod C) F) : Held G B fun x => (F x).1 :=
  Lemma4_13.fst hF

theorem Held.snd {F : Γ → Y × Z} (hF : Held G (B.prod C) F) : Held G C fun x => (F x).2 :=
  Lemma4_13.snd hF

/-- The input of a pass of a loop also has the input of the program. -/
theorem Held.lift {F : Γ → Y} (hF : Held G B F) : Held (G.prod C) B fun x => F x.1 :=
  app hF (Lemma4_13.fst self) (fun _ _ => trivial) 0 (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

theorem held_last : Held (G.prod C) C fun x => x.2 := Lemma4_13.snd self

/-! ## Numbers -/

theorem small {a : Γ → ℕ} (K : ℕ) (ha : ∀ x, D x → a x ≤ 2 ^ (K * h x)) : Small D h K a :=
  fun x hx => (ha x hx).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))

theorem intSmall {a : Γ → ℤ} (K : ℕ) (ha : ∀ x, D x → |a x| ≤ 2 ^ (K * h x)) : IntSmall D h K a :=
  fun x hx => (ha x hx).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega)))

/-- A number that is `O(h)` is small. -/
theorem small_of_le {a : Γ → ℕ} (K : ℕ) (ha : ∀ x, D x → a x ≤ K * (h x + 1)) : Small D h K a :=
  fun x hx => (ha x hx).trans Nat.lt_two_pow_self.le

theorem small_num (c : ℕ) : Small D h c fun _ => c :=
  small_of_le c fun _ _ => Nat.le_mul_of_pos_right _ (by omega)

theorem zeroInt : Computes G .int (fun _ => 0) D h t :=
  (Computes.const (B := .int) 0 (fun _ => 0) (fun _ => rfl) D h).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

theorem intSmall_zero : IntSmall D h 0 fun _ => 0 := fun _ _ => by simp

/-- A constant multiple of `h`. -/
theorem mulConst (c : ℕ) (hh : Computes G .nat h D h t) :
    Computes G .nat (fun x => c * h x) D h t := by
  induction c with
  | zero => exact congr (num 0) fun _ _ => Nat.zero_mul _
  | succ c ih =>
    exact congr (add ih hh (small_of_le c fun _ _ => Nat.mul_le_mul_left _ (by omega))
      (small_of_le 1 fun _ _ => by omega)) fun _ _ => Nat.succ_mul _ _

theorem small_mulConst (c : ℕ) : Small D h c fun x => c * h x :=
  small_of_le c fun _ _ => Nat.mul_le_mul_left _ (by omega)

/-- `[u]₊`. -/
theorem toNat {u : Γ → ℤ} (hu : Computes G .int u D h t) {K : ℕ} (su : IntSmall D h K u) :
    Computes G .nat (fun x => (u x).toNat) D h t :=
  congr (ite (isNeg hu su) (num 0) (restrict (natAbs hu su) fun _ hx => hx.1)) fun x _ => by
    by_cases hx : u x < 0
    · simp [hx, hx.le]
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false]
      omega

theorem small_toNat {u : Γ → ℤ} {K : ℕ} (su : IntSmall D h K u) : Small D h K fun x => (u x).toNat :=
  fun x hx => by
    have h1 := su x hx
    have h2 := le_abs_self (u x)
    have h3 : (0 : ℤ) ≤ 2 ^ (K * (h x + 1)) := by positivity
    zify
    rw [Int.toNat_eq_max]
    exact max_le (h2.trans h1) h3

theorem small_natAbs {u : Γ → ℤ} {K : ℕ} (su : IntSmall D h K u) :
    Small D h K fun x => (u x).natAbs := fun x hx => by
  have h1 := su x hx
  zify
  exact h1

theorem intSmall_neg {u : Γ → ℤ} {K : ℕ} (su : IntSmall D h K u) : IntSmall D h K fun x => -u x :=
  fun x hx => (abs_neg (u x)).trans_le (su x hx)

theorem intSmall_ofNat {a : Γ → ℕ} {K : ℕ} (sa : Small D h K a) :
    IntSmall D h K fun x => (a x : ℤ) := fun x hx => by
  rw [Nat.abs_cast]
  exact_mod_cast sa x hx

/-- A mass is small if there are few pairs with small numbers. -/
theorem mass_le {l : List (ℕ × ℤ)} {N : ℕ} (hl : ∀ a ∈ l, a.2.natAbs ≤ N) : mass l ≤ l.length * N :=
  sum_const_le hl

/-! ## Whether a number is in a list -/

theorem memList_program {i : Γ → ℕ} {l : Γ → List ℕ} (hi : Held G .nat i)
    (hl : Computes G Layout.nat.list l D h t) {K : ℕ} (si : Small D h K i)
    (sl : ∀ x, D x → ∀ y ∈ l x, y ≤ 2 ^ (K * (h x + 1))) (K' : ℕ)
    (ht : ∀ x, D x → (l x).length ≤ K' * (t x + 1)) :
    Computes G .bool (fun x => memList (i x) (l x)) D h t := by
  have hf : Computes (Layout.prod G (Layout.bool.prod .nat)) .bool
      (fun x => if x.2.1 then true else decide (x.2.2 = i x.1))
      (fun x => D x.1 ∧ ∃ l', ∀ y ∈ x.2.2 :: l', y ≤ 2 ^ (K * (h x.1 + 1))) (fun x => h x.1)
      (fun _ => 0) :=
    ite held_last.fst.run (congr (F := fun x : Γ × Bool × ℕ => x.2.1) held_last.fst.run
      fun x hx => hx.2.symm) (eq held_last.snd.run hi.lift.run (K := K) (K' := K)
        (fun x hx => by
          obtain ⟨⟨-, l', hl'⟩, -⟩ := hx
          exact hl' _ (by simp)) fun x hx => si x.1 hx.1.1)
  exact fold (u := fun _ => 0) (fun x _ l => ∀ y ∈ l, y ≤ 2 ^ (K * (h x + 1))) hl
    (Computes.const (B := .bool) false (fun _ => 0) (fun _ => rfl) D h |>.weaken 1 (fun _ h => h)
      (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega) hf sl
    (fun _ _ _ _ _ hy y' hy' => hy y' (by simp [hy'])) K' fun x hx => by
      rw [Nat.zero_add, Nat.mul_one]
      exact ht x hx

/-! ## Optional objects -/

theorem none_program : Computes G B.option (fun _ => none) D h t :=
  (Computes.const (B := B.option) none (fun _ => 0) (fun _ => ⟨rfl, fun _ h => by simp at h⟩) D
    h).weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

theorem one_bit : Computes G .bool (fun _ => true) D h t :=
  (Computes.const (B := .bool) true (fun _ => 1) (fun _ => rfl) D h).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

theorem some_program {F : Γ → Y} (hF : Computes G B F D h t) :
    Computes G B.option (fun x => some (F x)) D h t := by
  have h₁ : Computes (B.prod .bool) B.option (fun x => some x.1) (fun x => x.2 = true) (fun _ => 0)
      (fun _ => 0) := by
    refine .rewire _ (fun i => i) ?_
    rintro ⟨y, b⟩ v s hb ⟨h1, h2⟩
    obtain rfl : b = true := hb
    refine ⟨h2, fun y' hy' => ?_⟩
    obtain rfl := Option.some.inj hy'
    exact h1
  have h₂ := app h₁ (pair hF one_bit) (fun _ _ => rfl) 0 (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _
  exact h₂

/-- Apply a program to an optional object, if there is one. -/
theorem optionMap {F : Γ → Option Y} {g : Γ × Y → Z} (hF : Held G B.option F)
    (hg : Computes (G.prod B) C g (fun x => D x.1 ∧ F x.1 = some x.2) (fun x => h x.1)
      fun x => t x.1) : Computes G C.option (fun x => (F x).map fun y => g (x, y)) D h t := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · refine congr none_program fun x _ => ?_
    cases hx : F x with
    | none => rfl
    | some y => exact isEmptyElim y
  have h₁ : Computes G .bool (fun x => (F x).isSome) D h t := by
    have : Computes B.option .bool Option.isSome (fun _ => True) (fun _ => 0) (fun _ => 0) := by
      refine .rewire _ (fun _ => Fin.last B.words) fun x v s _ h => ?_
      refine Eq.trans h.1 ?_
      cases x <;> rfl
    exact app this hF.run (fun _ _ => trivial) 0 (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  have h₂ : Computes G B (fun x => (F x).getD y₀) (fun x => D x ∧ (F x).isSome = true) h t := by
    have : Computes B.option B (fun x => x.getD y₀) (fun x => x.isSome = true) (fun _ => 0)
        (fun _ => 0) := by
      refine .rewire _ (fun i => i.castSucc) fun x v s hx h => ?_
      cases x with
      | none => simp at hx
      | some y => exact h.2 y rfl
    exact app this hF.run (fun _ hx => hx.2) 0 (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  have h₃ := memo h₂ (restrict hg fun x hx => ⟨hx.1.1, by
    obtain ⟨⟨-, h1⟩, h2⟩ := hx
    rw [h2]
    cases h3 : F x.1 with
    | none => simp [h3] at h1
    | some y => rfl⟩)
  refine congr (ite h₁ (some_program h₃) none_program) fun x _ => ?_
  cases F x <;> rfl

end MinCostFlowRandomizedNearLinear.Lemma4_13
