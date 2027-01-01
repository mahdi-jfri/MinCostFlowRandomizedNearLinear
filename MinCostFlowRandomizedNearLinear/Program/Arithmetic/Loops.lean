module

public import MinCostFlowRandomizedNearLinear.Program.Arithmetic.Glue
public import MinCostFlowRandomizedNearLinear.Program.Rules

/-!
# Loops of shifts and additions

The number of binary digits, multiplication and long division. Each loop has one pass for each binary
digit. Its state is stored in registers, and one pass is a list of formulas.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib.WordRAM

namespace Arith

/-- Two numbers. -/
abbrev two : Layout (ℕ × ℕ) := .prod .nat .nat

/-- Three numbers. -/
abbrev three : Layout (ℕ × ℕ × ℕ) := .prod .nat (.prod .nat .nat)

/-! ## The number of binary digits -/

/-- One pass: remove the last digit of `y` and count it. The state is `(y, n)`. -/
def sizeStep (x : ℕ × ℕ × ℕ) : ℕ × ℕ := (x.2.1 / 2, x.2.2 + 1)

/-- The state after the last pass. -/
def sizeEnd (x : ℕ × ℕ × ℕ) : ℕ × ℕ := (0, x.2.2 + Nat.size x.2.1)

/-- The digits that are left and the digits that were counted are all digits of `a`. -/
def SizeInv (x : ℕ × ℕ × ℕ) : Prop := x.2.1 ≤ x.1 ∧ x.2.2 + Nat.size x.2.1 = Nat.size x.1

theorem sizeInv_step {x : ℕ × ℕ × ℕ} (h : SizeInv x) (h0 : x.2.1 ≠ 0) :
    SizeInv (x.1, sizeStep x) := by
  obtain ⟨a, y, n⟩ := x
  obtain ⟨h1, h2⟩ := h
  have := size_half h0
  exact ⟨(Nat.div_le_self _ _).trans h1, by simp only [sizeStep] at *; omega⟩

theorem sizeInv_fits {x : ℕ × ℕ × ℕ} (h : SizeInv x) {w : ℕ}
    (hw : 3 * (Nat.size x.1 + 1) ≤ w) : Fits w (x.2.1 + x.2.2 + 1) := by
  obtain ⟨a, y, n⟩ := x
  obtain ⟨h1, h2⟩ := h
  have := size_le_self a
  have := succ_le_pow_size a
  refine fits_pow (c := 2) (s := Nat.size a) ?_ hw
  simp only at *
  omega

theorem computes_sizeLoop : Computes (.prod .nat two) two sizeEnd SizeInv (fun x => Nat.size x.1)
    (fun x => Nat.size x.2.1 + 1) := by
  refine Computes.loop (A := .nat) (S := two) (go := fun x => decide (x.2.1 ≠ 0)) (f := sizeStep)
    (t := fun _ => 0) ?_ ?_ ?_ ?_ ?_
  · refine computes_of_glue (fun _ (v : Fin 3 → ℕ) => if v 1 = 0 then 0 else 1) (fun _ => True)
      (fun v : Fin 3 → ℕ => v 1 + v 2 + 1) 3 (fun _ => ?_) (fun _ _ _ _ _ => trivial) ?_ ?_
    · have h0 : ∀ Q : (Fin 3 → ℕ) → Prop,
          GlueComputable wordOps (fun _ => 0) Q (fun v : Fin 3 → ℕ => v 1 + v 2 + 1) :=
        fun Q => .const 0 fun _ _ => Nat.zero_le _
      exact .ite_eq_staged (.proj (1 : Fin 3) fun v _ => by omega) (h0 _) (h0 _) (.const 1 fun v _ => by omega)
    · rintro x (v : Fin 3 → ℕ) s w hx ⟨-, h1, h2⟩ hw -
      change v 1 = _ at h1
      change v 2 = _ at h2
      simpa only [h1, h2] using sizeInv_fits hx hw
    · rintro x (v : Fin 3 → ℕ) s hx ⟨-, h1, -⟩
      change v 1 = _ at h1
      change (if v 1 = 0 then 0 else 1) = _
      rw [h1]
      by_cases h : x.2.1 = 0 <;> simp [h]
  · refine computes_of_glue (fun i (v : Fin 3 → ℕ) => ![v 1 / 2, v 2 + 1] i) (fun _ => True)
      (fun v : Fin 3 → ℕ => v 1 + v 2 + 1) 3 (fun i => ?_) (fun _ _ _ _ _ => trivial) ?_ ?_
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i
      · exact glue_half (.proj (1 : Fin 3) fun v _ => by omega) fun v _ => by omega
      · exact glue_add (.proj (2 : Fin 3) fun v _ => by omega) (.const 1 fun v _ => by omega)
          fun v _ => by omega
    · rintro x (v : Fin 3 → ℕ) s w ⟨hx, -⟩ ⟨-, h1, h2⟩ hw -
      change v 1 = _ at h1
      change v 2 = _ at h2
      simpa only [h1, h2] using sizeInv_fits hx hw
    · rintro x (v : Fin 3 → ℕ) s - ⟨-, h1, h2⟩
      exact ⟨congrArg (· / 2) h1, congrArg (· + 1) h2⟩
  · intro x hx hgo
    exact ⟨sizeInv_step hx (by simpa using hgo), le_rfl⟩
  · rintro ⟨a, y, n⟩ - hgo
    have hy : y = 0 := by simpa using hgo
    subst hy
    simp [sizeEnd]
  · rintro ⟨a, y, n⟩ - hgo
    have hy := size_half (a := y) (by simpa using hgo)
    simp only [sizeEnd, sizeStep, hy]
    exact ⟨by congr 1; omega, by omega⟩

theorem computes_size' : Computes .nat .nat Nat.size (fun _ => True) Nat.size Nat.size := by
  have h1 : Computes .nat (.prod .nat two) (fun a : ℕ => (a, a, 0)) (fun _ => True) Nat.size
      (fun _ => 0) := by
    refine computes_of_glue (fun i (v : Fin 1 → ℕ) => ![v 0, v 0, 0] i) (fun _ => True)
      (fun v : Fin 1 → ℕ => v 0) 0 (fun i => ?_) (fun _ _ _ _ _ => trivial)
      (fun x v s w _ _ _ hv => hv (0 : Fin 1)) fun x v s _ hA => ⟨hA, hA, rfl⟩
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) i
    · exact .proj (0 : Fin 1) fun v _ => le_rfl
    · exact .proj (0 : Fin 1) fun v _ => le_rfl
    · exact .const 0 fun v _ => Nat.zero_le _
  have h2 : Computes two .nat Prod.snd (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    Computes.rewire _ (fun _ => (1 : Fin 2)) fun x v s _ hA => hA.2
  have h := h2.comp (computes_sizeLoop.comp h1 (fun a _ => ⟨le_rfl, by simp⟩) fun _ _ => le_rfl)
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  exact h.weaken 1 (fun _ h => h) (fun a _ => by simp [sizeEnd]) (fun a _ => by omega)
    fun a _ => by simp

/-! ## Multiplication -/

/-- One pass of the multiplication of `a` and `b`. The state is `(u, y, c)`: the shifted number `a`, the
digits of `b` that are left, and the sum so far. -/
def mulStep (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (x.2.1 + x.2.1, x.2.2.1 / 2, if x.2.2.1 % 2 = 0 then x.2.2.2 else x.2.2.2 + x.2.1)

/-- The state after the last pass. -/
def mulEnd (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (x.2.1 * 2 ^ Nat.size x.2.2.1, 0, x.2.2.2 + x.2.1 * x.2.2.1)

/-- The sum so far and the product that is left add up to `a b`. -/
def MulInv (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) : Prop :=
  x.2.2.1 ≤ x.1.2 ∧ x.2.2.2 + x.2.1 * x.2.2.1 = x.1.1 * x.1.2

theorem mulStep_sum (u y c : ℕ) :
    (if y % 2 = 0 then c else c + u) + (u + u) * (y / 2) = c + u * y := by
  have h : u * y = u * (2 * (y / 2) + y % 2) := by rw [Nat.div_add_mod]
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one y with h0 | h0 <;> simp [h0] <;> ring

theorem mulInv_step {x : (ℕ × ℕ) × ℕ × ℕ × ℕ} (h : MulInv x) : MulInv (x.1, mulStep x) :=
  ⟨(Nat.div_le_self _ _).trans h.1, (mulStep_sum _ _ _).trans h.2⟩

theorem mulInv_fits {x : (ℕ × ℕ) × ℕ × ℕ × ℕ} (h : MulInv x) (h0 : x.2.2.1 ≠ 0) {w : ℕ}
    (hw : 3 * (Nat.size x.1.1 + Nat.size x.1.2 + 1) ≤ w) :
    Fits w (2 * x.2.1 + x.2.2.1 + x.2.2.2 + 1) := by
  obtain ⟨⟨a, b⟩, u, y, c⟩ := x
  obtain ⟨h1, h2⟩ := h
  have hu : u ≤ u * y := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
  have := mul_le_pow_size a b
  refine fits_pow (c := 2) (s := Nat.size a + Nat.size b) ?_ hw
  simp only at *
  omega

theorem computes_mulLoop : Computes (two.prod three) three mulEnd MulInv
    (fun x => Nat.size x.1.1 + Nat.size x.1.2) (fun x => Nat.size x.2.2.1 + 1) := by
  refine Computes.loop (A := two) (S := three) (go := fun x => decide (x.2.2.1 ≠ 0)) (f := mulStep)
    (t := fun _ => 0) ?_ ?_ ?_ ?_ ?_
  · refine computes_of_glue (fun _ (v : Fin 5 → ℕ) => if v 3 = 0 then 0 else 1) (fun _ => True)
      (fun v : Fin 5 → ℕ => v 3 + 1) 1 (fun _ => ?_) (fun _ _ _ _ _ => trivial) ?_ ?_
    · have h0 : ∀ Q : (Fin 5 → ℕ) → Prop,
          GlueComputable wordOps (fun _ => 0) Q (fun v : Fin 5 → ℕ => v 3 + 1) :=
        fun Q => .const 0 fun _ _ => Nat.zero_le _
      exact .ite_eq_staged (.proj (3 : Fin 5) fun v _ => by omega) (h0 _) (h0 _) (.const 1 fun v _ => by omega)
    · rintro ⟨⟨a, b⟩, u, y, c⟩ (v : Fin 5 → ℕ) s w hx ⟨-, -, h1, -⟩ hw -
      change v 3 = y at h1
      have hy : y ≤ b := hx.1
      have := mul_le_pow_size a b
      exact fits_pow (c := 0) (s := Nat.size a + Nat.size b) (by rw [h1]; omega) (by simpa using hw)
    · rintro x (v : Fin 5 → ℕ) s hx ⟨-, -, h1, -⟩
      change v 3 = _ at h1
      change (if v 3 = 0 then 0 else 1) = _
      rw [h1]
      by_cases h : x.2.2.1 = 0 <;> simp [h]
  · refine computes_of_glue
      (fun i (v : Fin 5 → ℕ) => ![v 2 + v 2, v 3 / 2, if v 3 % 2 = 0 then v 4 else v 4 + v 2] i)
      (fun _ => True) (fun v : Fin 5 → ℕ => 2 * v 2 + v 3 + v 4 + 1) 3 (fun i => ?_)
      (fun _ _ _ _ _ => trivial) ?_ ?_
    · have p2 : ∀ Q : (Fin 5 → ℕ) → Prop, GlueComputable wordOps (fun v => v 2) Q
          (fun v : Fin 5 → ℕ => 2 * v 2 + v 3 + v 4 + 1) := fun Q => .proj (2 : Fin 5) fun v _ => by omega
      have p3 : ∀ Q : (Fin 5 → ℕ) → Prop, GlueComputable wordOps (fun v => v 3) Q
          (fun v : Fin 5 → ℕ => 2 * v 2 + v 3 + v 4 + 1) := fun Q => .proj (3 : Fin 5) fun v _ => by omega
      have p4 : ∀ Q : (Fin 5 → ℕ) → Prop, GlueComputable wordOps (fun v => v 4) Q
          (fun v : Fin 5 → ℕ => 2 * v 2 + v 3 + v 4 + 1) := fun Q => .proj (4 : Fin 5) fun v _ => by omega
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) i
      · exact glue_add (p2 _) (p2 _) fun v _ => by omega
      · exact glue_half (p3 _) fun v _ => by omega
      · exact .ite_eq_staged (glue_mod_two (p3 _) fun v _ => by omega)
          (.const 0 fun v _ => Nat.zero_le _) (p4 _) (glue_add (p4 _) (p2 _) fun v _ => by omega)
    · rintro x (v : Fin 5 → ℕ) s w ⟨hx, hgo⟩ ⟨-, h1, h2, h3⟩ hw -
      change v 2 = _ at h1
      change v 3 = _ at h2
      change v 4 = _ at h3
      simpa only [h1, h2, h3] using mulInv_fits hx (by simpa using hgo) hw
    · rintro x (v : Fin 5 → ℕ) s - ⟨-, h1, h2, h3⟩
      change v 2 = _ at h1
      change v 3 = _ at h2
      change v 4 = _ at h3
      refine ⟨?_, ?_, ?_⟩
      · change v 2 + v 2 = _
        rw [h1]; rfl
      · change v 3 / 2 = _
        rw [h2]; rfl
      · change (if v 3 % 2 = 0 then v 4 else v 4 + v 2) = _
        rw [h1, h2, h3]; rfl
  · intro x hx _
    exact ⟨mulInv_step hx, le_rfl⟩
  · rintro ⟨x, u, y, c⟩ - hgo
    have hy : y = 0 := by simpa using hgo
    subst hy
    simp [mulEnd]
  · rintro ⟨x, u, y, c⟩ - hgo
    have hy := size_half (a := y) (by simpa using hgo)
    refine ⟨?_, by simp only [mulStep, hy]; omega⟩
    simp only [mulEnd, mulStep, hy, mulStep_sum, pow_succ]
    congr 1
    ring

theorem computes_mul' : Computes two .nat (fun x : ℕ × ℕ => x.1 * x.2) (fun _ => True)
    (fun x => Nat.size x.1 + Nat.size x.2) (fun x => Nat.size x.2) := by
  have h1 : Computes two (two.prod three) (fun x : ℕ × ℕ => (x, x.1, x.2, 0)) (fun _ => True)
      (fun x => Nat.size x.1 + Nat.size x.2) (fun _ => 0) := by
    refine computes_of_glue (fun i (v : Fin 2 → ℕ) => ![v 0, v 1, v 0, v 1, 0] i) (fun _ => True)
      (fun v : Fin 2 → ℕ => max (v 0) (v 1)) 0 (fun i => ?_) (fun _ _ _ _ _ => trivial)
      (fun x v s w _ _ _ hv => max_lt (hv (0 : Fin 2)) (hv (1 : Fin 2)))
      fun x v s _ hA => ⟨⟨hA.1, hA.2⟩, hA.1, hA.2, rfl⟩
    have p0 : GlueComputable wordOps (fun v => v 0) (fun _ => True)
      (fun v : Fin 2 → ℕ => max (v 0) (v 1)) := .proj (0 : Fin 2) fun v _ => le_max_left _ _
    have p1 : GlueComputable wordOps (fun v => v 1) (fun _ => True)
      (fun v : Fin 2 → ℕ => max (v 0) (v 1)) := .proj (1 : Fin 2) fun v _ => le_max_right _ _
    refine Fin.cases p0 (fun j => Fin.cases p1 (fun j => Fin.cases p0 (fun j => Fin.cases p1
      (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) j) j) i
    exact .const 0 fun v _ => Nat.zero_le _
  have h2 : Computes three .nat (fun x : ℕ × ℕ × ℕ => x.2.2) (fun _ => True) (fun _ => 0)
      (fun _ => 0) := Computes.rewire _ (fun _ => (2 : Fin 3)) fun x v s _ hA => hA.2.2
  have h := h2.comp (computes_mulLoop.comp h1 (fun x _ => ⟨le_rfl, by simp⟩) fun _ _ => le_rfl)
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  exact h.weaken 1 (fun _ h => h) (fun a _ => by simp [mulEnd]) (fun a _ => by omega)
    fun a _ => by simp

/-! ## Long division -/

/-- One pass of the long division of `a` by `b`. The state is `(i, q, r)`: the number of digits of the
quotient that are missing, the digits so far, and the remainder so far. The pass finds the next digit. -/
def divStep (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (x.2.1 - 1,
    if x.2.2.2 / 2 ^ (x.2.1 - 1) < x.1.2 then x.2.2.1 + x.2.2.1 else x.2.2.1 + x.2.2.1 + 1,
    if x.2.2.2 / 2 ^ (x.2.1 - 1) < x.1.2 then x.2.2.2 else x.2.2.2 - x.1.2 * 2 ^ (x.2.1 - 1))

/-- The state after the last pass. -/
def divEnd (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (0, x.2.2.1 * 2 ^ x.2.1 + x.2.2.2 / x.1.2, x.2.2.2 % x.1.2)

/-- The remainder is `a` minus the product of `b` and the digits so far, and it is so small that the
missing digits are enough. -/
def DivInv (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) : Prop :=
  0 < x.1.2 ∧ x.2.2.2 < x.1.2 * 2 ^ x.2.1 ∧ x.1.2 * (x.2.2.1 * 2 ^ x.2.1) + x.2.2.2 = x.1.1 ∧
    x.2.1 ≤ Nat.size x.1.1

theorem divInv_step {x : (ℕ × ℕ) × ℕ × ℕ × ℕ} (h : DivInv x) (h0 : x.2.1 ≠ 0) :
    DivInv (x.1, divStep x) := by
  obtain ⟨⟨a, b⟩, i, q, r⟩ := x
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨hb, hr, ha, hi⟩ := h
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  simp only [Nat.succ_eq_add_one, pow_succ] at hb hr ha hi
  unfold DivInv divStep
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have e1 : b * (2 ^ i * 2) = b * 2 ^ i + b * 2 ^ i := by ring
  have e2 : b * (q * (2 ^ i * 2)) = b * ((q + q) * 2 ^ i) := by ring
  have e3 : b * ((q + q + 1) * 2 ^ i) = b * ((q + q) * 2 ^ i) + b * 2 ^ i := by ring
  by_cases h : r / 2 ^ i < b
  · have h' := (Nat.div_lt_iff_lt_mul hp).1 h
    simp only [h, ite_true]
    exact ⟨hb, h', by omega, by omega⟩
  · have h' := (Nat.le_div_iff_mul_le hp).1 (not_lt.1 h)
    simp only [h, ite_false]
    exact ⟨hb, by omega, by omega, by omega⟩

theorem divEnd_step {x : (ℕ × ℕ) × ℕ × ℕ × ℕ} (h : DivInv x) (h0 : x.2.1 ≠ 0) :
    divEnd x = divEnd (x.1, divStep x) := by
  obtain ⟨⟨a, b⟩, i, q, r⟩ := x
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hb : 0 < b := h.1
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  unfold divEnd divStep
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
  by_cases h : r / 2 ^ i < b
  · simp only [h, ite_true]
    congr 2
    ring
  · have h' := (Nat.le_div_iff_mul_le hp).1 (not_lt.1 h)
    simp only [h, ite_false]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [Nat.add_sub_cancel_left, Nat.mul_add_div hb, Nat.mul_add_mod]
    congr 2
    ring

theorem divInv_fits {x : (ℕ × ℕ) × ℕ × ℕ × ℕ} (h : DivInv x) {w : ℕ}
    (hw : 4 * (Nat.size x.1.1 + Nat.size x.1.2 + 1) ≤ w) :
    Fits w (x.1.2 + x.2.1 + 2 * x.2.2.1 + x.2.2.2 + 1) := by
  obtain ⟨⟨a, b⟩, i, q, r⟩ := x
  obtain ⟨hb, hr, ha, hi⟩ := h
  simp only at *
  have hq : q ≤ b * (q * 2 ^ i) :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)).trans (Nat.le_mul_of_pos_left _ hb)
  have := size_le_self a
  have := mul_le_pow_size a b
  refine fits_pow (c := 3) (s := Nat.size a + Nat.size b) ?_ hw
  omega

/-- The bound for the formulas of the long division. -/
abbrev divBound (v : Fin 5 → ℕ) : ℕ := v 1 + v 2 + 2 * v 3 + v 4 + 1

theorem computes_divLoop : Computes (two.prod three) three divEnd DivInv
    (fun x => Nat.size x.1.1 + Nat.size x.1.2) (fun x => x.2.1 + 1) := by
  have hfit : ∀ (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) (v : Fin 5 → ℕ) s w, DivInv x →
      (two.prod three).Holds x v s → 4 * (Nat.size x.1.1 + Nat.size x.1.2 + 1) ≤ w →
      Fits w (divBound v) := by
    rintro x (v : Fin 5 → ℕ) s w hx ⟨⟨-, h1⟩, h2, h3, h4⟩ hw
    change v 1 = _ at h1
    change v 2 = _ at h2
    change v 3 = _ at h3
    change v 4 = _ at h4
    simpa only [divBound, h1, h2, h3, h4] using divInv_fits hx hw
  have p1 : ∀ Q, GlueComputable wordOps (fun v => v 1) Q divBound :=
    fun Q => .proj (1 : Fin 5) fun v _ => by unfold divBound; omega
  have p2 : ∀ Q, GlueComputable wordOps (fun v => v 2) Q divBound :=
    fun Q => .proj (2 : Fin 5) fun v _ => by unfold divBound; omega
  have p3 : ∀ Q, GlueComputable wordOps (fun v => v 3) Q divBound :=
    fun Q => .proj (3 : Fin 5) fun v _ => by unfold divBound; omega
  have p4 : ∀ Q, GlueComputable wordOps (fun v => v 4) Q divBound :=
    fun Q => .proj (4 : Fin 5) fun v _ => by unfold divBound; omega
  have c0 : ∀ Q, GlueComputable wordOps (fun _ => 0) Q divBound :=
    fun Q => .const 0 fun v _ => Nat.zero_le _
  have c1 : ∀ Q, GlueComputable wordOps (fun _ => 1) Q divBound :=
    fun Q => .const 1 fun v _ => by unfold divBound; omega
  refine Computes.loop (A := two) (S := three) (go := fun x => decide (x.2.1 ≠ 0)) (f := divStep)
    (t := fun _ => 0) ?_ ?_ ?_ ?_ ?_
  · refine computes_of_glue (fun _ (v : Fin 5 → ℕ) => if v 2 = 0 then 0 else 1) (fun _ => True)
      divBound 4 (fun _ => .ite_eq_staged (p2 _) (c0 _) (c0 _) (c1 _)) (fun _ _ _ _ _ => trivial)
      (fun x v s w hx hA hw _ => hfit x v s w hx hA hw) ?_
    rintro x (v : Fin 5 → ℕ) s hx ⟨-, h1, -⟩
    change v 2 = _ at h1
    change (if v 2 = 0 then 0 else 1) = _
    rw [h1]
    by_cases h : x.2.1 = 0 <;> simp [h]
  · refine computes_of_glue
      (fun i (v : Fin 5 → ℕ) => ![v 2 - 1,
        if v 4 / 2 ^ (v 2 - 1) < v 1 then v 3 + v 3 else v 3 + v 3 + 1,
        if v 4 / 2 ^ (v 2 - 1) < v 1 then v 4 else v 4 - v 1 * 2 ^ (v 2 - 1)] i)
      (fun _ => True) divBound 4 (fun i => ?_) (fun _ _ _ _ _ => trivial)
      (fun x v s w hx hA hw _ => hfit x v s w hx.1 hA hw) ?_
    · have hi : ∀ Q, GlueComputable wordOps (fun v => v 2 - 1) Q divBound :=
        fun Q => glue_sub (p2 _) (c1 _)
      have hq : ∀ Q, GlueComputable wordOps (fun v => v 3 + v 3) Q divBound :=
        fun Q => glue_add (p3 _) (p3 _) fun v _ => by unfold divBound; omega
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) j) i
      · exact hi _
      · exact .ite_lt_staged (glue_shr (p4 _) (hi _)) (p1 _) (hq _)
          (glue_add (hq _) (c1 _) fun v _ => by unfold divBound; omega)
      · refine .ite_lt_staged (glue_shr (p4 _) (hi _)) (p1 _) (p4 _)
          (glue_sub (p4 _) (glue_shl (p1 _) (hi _) fun v hv => ?_))
        have h := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).1 (not_lt.1 hv.2)
        unfold divBound
        omega
    · rintro x (v : Fin 5 → ℕ) s - ⟨⟨-, h1⟩, h2, h3, h4⟩
      change v 1 = _ at h1
      change v 2 = _ at h2
      change v 3 = _ at h3
      change v 4 = _ at h4
      refine ⟨?_, ?_, ?_⟩
      · change v 2 - 1 = _
        rw [h2]; rfl
      · change (if v 4 / 2 ^ (v 2 - 1) < v 1 then v 3 + v 3 else v 3 + v 3 + 1) = _
        rw [h1, h2, h3, h4]; rfl
      · change (if v 4 / 2 ^ (v 2 - 1) < v 1 then v 4 else v 4 - v 1 * 2 ^ (v 2 - 1)) = _
        rw [h1, h2, h4]; rfl
  · intro x hx hgo
    exact ⟨divInv_step hx (by simpa using hgo), le_rfl⟩
  · rintro ⟨⟨a, b⟩, i, q, r⟩ hx hgo
    have hi : i = 0 := by simpa using hgo
    subst hi
    have hr : r < b := by simpa using hx.2.1
    simp [divEnd, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  · intro x hx hgo
    have hi : x.2.1 ≠ 0 := by simpa using hgo
    refine ⟨divEnd_step hx hi, ?_⟩
    simp only [divStep]
    omega

theorem computes_divMod' : Computes two two (fun x : ℕ × ℕ => (x.1 / x.2, x.1 % x.2))
    (fun x => 0 < x.2) (fun x => Nat.size x.1 + Nat.size x.2) (fun x => Nat.size x.1) := by
  have h0 : Computes two .nat (fun x : ℕ × ℕ => x.1) (fun x => 0 < x.2)
      (fun x => Nat.size x.1 + Nat.size x.2) (fun _ => 0) :=
    Computes.rewire _ (fun _ => (0 : Fin 2)) fun x v s _ hA => hA.1
  have h1 := computes_size'.comp h0 (fun _ _ => trivial) fun _ _ => Nat.le_add_right _ _
  have h2 : Computes (two.prod .nat) (two.prod three)
      (fun x : (ℕ × ℕ) × ℕ => (x.1, x.2, 0, x.1.1)) (fun _ => True)
      (fun x => Nat.size x.1.1 + Nat.size x.1.2) (fun _ => 0) := by
    refine computes_of_glue (fun i (v : Fin 3 → ℕ) => ![v 0, v 1, v 2, 0, v 0] i) (fun _ => True)
      (fun v : Fin 3 → ℕ => max (max (v 0) (v 1)) (v 2)) 0 (fun i => ?_) (fun _ _ _ _ _ => trivial)
      (fun x v s w _ _ _ hv => max_lt (max_lt (hv (0 : Fin 3)) (hv (1 : Fin 3))) (hv (2 : Fin 3)))
      fun x v s _ hA => ⟨⟨hA.1.1, hA.1.2⟩, hA.2, rfl, hA.1.1⟩
    have p0 : GlueComputable wordOps (fun v => v 0) (fun _ => True)
      (fun v : Fin 3 → ℕ => max (max (v 0) (v 1)) (v 2)) := .proj (0 : Fin 3) fun v _ => by simp
    have p1 : GlueComputable wordOps (fun v => v 1) (fun _ => True)
      (fun v : Fin 3 → ℕ => max (max (v 0) (v 1)) (v 2)) := .proj (1 : Fin 3) fun v _ => by simp
    have p2 : GlueComputable wordOps (fun v => v 2) (fun _ => True)
      (fun v : Fin 3 → ℕ => max (max (v 0) (v 1)) (v 2)) := .proj (2 : Fin 3) fun v _ => by simp
    refine Fin.cases p0 (fun j => Fin.cases p1 (fun j => Fin.cases p2 (fun j => Fin.cases ?_
      (fun j => Fin.cases p0 (fun j => j.elim0) j) j) j) j) i
    exact .const 0 fun v _ => Nat.zero_le _
  have h3 := h1.bind h2 fun _ _ => trivial
  have h4 : Computes three two (fun x : ℕ × ℕ × ℕ => x.2) (fun _ => True) (fun _ => 0)
      (fun _ => 0) := Computes.rewire _ (fun i : Fin 2 => i.succ) fun x v s _ hA => hA.2
  have h := h4.comp (computes_divLoop.comp h3 (fun x hx => ?_) fun _ _ => le_rfl)
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  · exact h.weaken 2 (fun _ h => h) (fun a _ => by simp [divEnd]) (fun a _ => by omega)
      fun a _ => by simp only; omega
  · refine ⟨hx, ?_, by simp, le_rfl⟩
    exact (Nat.lt_size_self x.1).trans_le (Nat.le_mul_of_pos_left _ hx)

end Arith

end MinCostFlowRandomizedNearLinear
