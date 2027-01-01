module

public import MinCostFlowRandomizedNearLinear.Program.Arithmetic.Loops

/-!
# Single operations, and integers

The operations on natural numbers and integers that take `O(1)` word operations, and the product and the
quotient of integers. The word of an integer `x` is `2 |x|`, plus one if `x` is negative.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib.WordRAM

namespace Arith

/-! ## Natural numbers -/

theorem glue_zero {k : ℕ} (P : (Fin k → ℕ) → Prop) (bound : (Fin k → ℕ) → ℕ) :
    GlueComputable wordOps (fun _ => 0) P bound := .const 0 fun _ _ => Nat.zero_le _

/-- One formula in two numbers, with values that are at most linear in them. -/
theorem computes_two {Y : Type*} {B : Layout Y} {F : ℕ × ℕ → Y} (f : Fin B.words → (Fin 2 → ℕ) → ℕ)
    (hf : ∀ i, GlueComputable wordOps (f i) (fun _ => True) fun v => v 0 + v 1 + 1)
    (hB : ∀ (x : ℕ × ℕ) v s, v 0 = x.1 → v 1 = x.2 → B.Holds (F x) (fun i => f i v) s) :
    Computes two B F (fun _ => True) (fun x => Nat.size x.1 + Nat.size x.2) (fun _ => 0) := by
  refine computes_of_glue f (fun _ => True) (fun v : Fin 2 → ℕ => v 0 + v 1 + 1) 1 hf
    (fun _ _ _ _ _ => trivial) ?_ fun x v s _ hA => hB x v s hA.1 hA.2
  rintro ⟨a, b⟩ (v : Fin 2 → ℕ) s w - ⟨h0, h1⟩ hw -
  change v 0 = a at h0
  change v 1 = b at h1
  have := mul_le_pow_size a b
  exact fits_pow (c := 0) (s := Nat.size a + Nat.size b) (by rw [h0, h1]; omega) (by simpa using hw)

theorem glue_fst (P : (Fin 2 → ℕ) → Prop) :
    GlueComputable wordOps (fun v => v 0) P fun v : Fin 2 → ℕ => v 0 + v 1 + 1 :=
  .proj 0 fun v _ => by omega

theorem glue_snd (P : (Fin 2 → ℕ) → Prop) :
    GlueComputable wordOps (fun v => v 1) P fun v : Fin 2 → ℕ => v 0 + v 1 + 1 :=
  .proj 1 fun v _ => by omega

theorem glue_one (P : (Fin 2 → ℕ) → Prop) :
    GlueComputable wordOps (fun _ => 1) P fun v : Fin 2 → ℕ => v 0 + v 1 + 1 :=
  .const 1 fun v _ => by omega

theorem computes_add' : Computes two .nat (fun x : ℕ × ℕ => x.1 + x.2) (fun _ => True)
    (fun x => Nat.size x.1 + Nat.size x.2) (fun _ => 0) := by
  refine computes_two (fun _ v => v 0 + v 1)
    (fun _ => glue_add (glue_fst _) (glue_snd _) fun v _ => by omega) fun x v s h0 h1 => ?_
  change v 0 + v 1 = _
  rw [h0, h1]

theorem computes_sub' : Computes two .nat (fun x : ℕ × ℕ => x.1 - x.2) (fun _ => True)
    (fun x => Nat.size x.1 + Nat.size x.2) (fun _ => 0) := by
  refine computes_two (fun _ v => v 0 - v 1)
    (fun _ => glue_sub (glue_fst _) (glue_snd _)) fun x v s h0 h1 => ?_
  change v 0 - v 1 = _
  rw [h0, h1]

theorem computes_shiftRight' : Computes two .nat (fun x : ℕ × ℕ => x.1 / 2 ^ x.2) (fun _ => True)
    (fun x => Nat.size x.1 + Nat.size x.2) (fun _ => 0) := by
  refine computes_two (fun _ v => v 0 / 2 ^ v 1)
    (fun _ => glue_shr (glue_fst _) (glue_snd _)) fun x v s h0 h1 => ?_
  change v 0 / 2 ^ v 1 = _
  rw [h0, h1]

theorem computes_lt' : Computes two .bool (fun x : ℕ × ℕ => decide (x.1 < x.2)) (fun _ => True)
    (fun x => Nat.size x.1 + Nat.size x.2) (fun _ => 0) := by
  refine computes_two (fun _ v => if v 0 < v 1 then 1 else 0)
    (fun _ => .ite_lt_staged (glue_fst _) (glue_snd _) (glue_one _) (glue_zero _ _))
    fun x v s h0 h1 => ?_
  change (if v 0 < v 1 then 1 else 0) = _
  rw [h0, h1]
  by_cases h : x.1 < x.2 <;> simp [h]

theorem computes_eq' : Computes two .bool (fun x : ℕ × ℕ => decide (x.1 = x.2)) (fun _ => True)
    (fun x => Nat.size x.1 + Nat.size x.2) (fun _ => 0) := by
  refine computes_two (fun _ v => if v 0 = v 1 then 1 else 0)
    (fun _ => .ite_eq_staged (glue_fst _) (glue_snd _) (glue_one _) (glue_zero _ _))
    fun x v s h0 h1 => ?_
  change (if v 0 = v 1 then 1 else 0) = _
  rw [h0, h1]
  by_cases h : x.1 = x.2 <;> simp [h]

/-- The bound for a shift to the left. -/
theorem shift_le (a k : ℕ) : (2 * a + 1) * 2 ^ k + k + 1 ≤ 2 ^ 1 * 2 ^ (Nat.size a + k) := by
  have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h2 := Nat.mul_le_mul_right (2 ^ k) (succ_le_pow_size a)
  have h3 : (2 * a + 1) * 2 ^ k + 2 ^ k = 2 * ((a + 1) * 2 ^ k) := by ring
  rw [pow_add]
  omega

theorem computes_shiftLeft' : Computes two .nat (fun x : ℕ × ℕ => x.1 * 2 ^ x.2) (fun _ => True)
    (fun x => Nat.size x.1 + x.2) (fun _ => 0) := by
  refine computes_of_glue (fun _ (v : Fin 2 → ℕ) => v 0 * 2 ^ v 1) (fun _ => True)
    (fun v : Fin 2 → ℕ => v 0 * 2 ^ v 1 + v 1) 2 (fun _ => ?_) (fun _ _ _ _ _ => trivial) ?_ ?_
  · refine glue_shl (.proj (0 : Fin 2) fun v _ => ?_) (.proj (1 : Fin 2) fun v _ => ?_) fun v _ => ?_
    · exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _
    · exact Nat.le_add_right _ _
  · rintro ⟨a, k⟩ (v : Fin 2 → ℕ) s w - ⟨h0, h1⟩ hw -
    change v 0 = a at h0
    change v 1 = k at h1
    refine fits_pow (c := 1) (s := Nat.size a + k) (le_trans ?_ (shift_le a k)) hw
    have := Nat.mul_le_mul_right (2 ^ k) (by omega : a ≤ 2 * a + 1)
    rw [h0, h1]
    omega
  · rintro x (v : Fin 2 → ℕ) s - ⟨h0, h1⟩
    change v 0 = _ at h0
    change v 1 = _ at h1
    change v 0 * 2 ^ v 1 = _
    rw [h0, h1]

/-! ## One integer -/

theorem encode_natCast (n : ℕ) : Signed.encode (n : ℤ) = 2 * n := by
  rcases encode_cases (n : ℤ) with ⟨-, m, hm, e⟩ | ⟨h, -⟩
  · rw [e]
    omega
  · omega

theorem encode_neg_succ (n : ℕ) : Signed.encode (-((n : ℤ) + 1)) = 2 * (n + 1) + 1 := by
  rcases encode_cases (-((n : ℤ) + 1)) with ⟨h, -⟩ | ⟨-, m, hm, -, e⟩
  · omega
  · rw [e]
    omega

/-- One formula in the word of an integer. -/
theorem computes_one {Y : Type*} {B : Layout Y} {F : ℤ → Y} (f : Fin B.words → (Fin 1 → ℕ) → ℕ)
    (hf : ∀ i, GlueComputable wordOps (f i) (fun _ => True) fun v => v 0 + 1)
    (hB : ∀ (x : ℤ) v s, v 0 = Signed.encode x → B.Holds (F x) (fun i => f i v) s) :
    Computes .int B F (fun _ => True) (fun x => Nat.size x.natAbs) (fun _ => 0) := by
  refine computes_of_glue f (fun _ => True) (fun v : Fin 1 → ℕ => v 0 + 1) 2 hf
    (fun _ _ _ _ _ => trivial) ?_ fun x v s _ hA => hB x v s hA
  rintro x (v : Fin 1 → ℕ) s w - h0 hw -
  change v 0 = _ at h0
  have := encode_le x
  have := succ_le_pow_size x.natAbs
  exact fits_pow (c := 1) (s := Nat.size x.natAbs) (by rw [h0]; omega) hw

theorem computes_ofNat' : Computes .nat .int (fun a => (a : ℤ)) (fun _ => True) Nat.size
    (fun _ => 0) := by
  refine computes_of_glue (fun _ (v : Fin 1 → ℕ) => v 0 + v 0) (fun _ => True)
    (fun v : Fin 1 → ℕ => v 0 + v 0) 2 (fun _ => ?_) (fun _ _ _ _ _ => trivial) ?_ ?_
  · exact glue_add (.proj (0 : Fin 1) fun v _ => by omega) (.proj (0 : Fin 1) fun v _ => by omega)
      fun v _ => le_rfl
  · rintro a (v : Fin 1 → ℕ) s w - h0 hw -
    change v 0 = a at h0
    have := succ_le_pow_size a
    exact fits_pow (c := 1) (s := Nat.size a) (by rw [h0]; omega) hw
  · rintro a (v : Fin 1 → ℕ) s - h0
    change v 0 = a at h0
    change v 0 + v 0 = Signed.encode (a : ℤ)
    rw [h0, encode_natCast]
    omega

theorem glue_word (P : (Fin 1 → ℕ) → Prop) :
    GlueComputable wordOps (fun v => v 0) P fun v : Fin 1 → ℕ => v 0 + 1 :=
  .proj 0 fun v _ => by omega

theorem computes_natAbs' : Computes .int .nat Int.natAbs (fun _ => True)
    (fun z => Nat.size z.natAbs) (fun _ => 0) := by
  refine computes_one (fun _ v => v 0 / 2)
    (fun _ => glue_half (glue_word _) fun v _ => by omega) fun x v s h0 => ?_
  change v 0 / 2 = _
  rw [h0, Signed.encode_div_two]

theorem computes_isNeg' : Computes .int .bool (fun z => decide (z < 0)) (fun _ => True)
    (fun z => Nat.size z.natAbs) (fun _ => 0) := by
  refine computes_one (fun _ v => v 0 % 2)
    (fun _ => glue_mod_two (glue_word _) fun v _ => by omega) fun x v s h0 => ?_
  change v 0 % 2 = _
  rw [h0, Signed.encode_mod_two]
  by_cases h : x < 0 <;> simp [h]

theorem computes_neg' : Computes .int .int (fun z => -z) (fun _ => True)
    (fun z => Nat.size z.natAbs) (fun _ => 0) := by
  refine computes_one (fun _ v => negW (v 0))
    (fun _ => glue_negW (glue_word _) fun v _ => le_rfl) fun x v s h0 => ?_
  change negW (v 0) = _
  rw [h0, negW_encode]

/-! ## Two integers -/

/-- One formula in the words of two integers. -/
theorem computes_int₂ {Y : Type*} {B : Layout Y} {F : ℤ × ℤ → Y}
    (f : Fin B.words → (Fin 2 → ℕ) → ℕ)
    (hf : ∀ i, GlueComputable wordOps (f i) (fun _ => True) fun v => v 0 + v 1 + 2)
    (hB : ∀ (x : ℤ × ℤ) v s, v 0 = Signed.encode x.1 → v 1 = Signed.encode x.2 →
      B.Holds (F x) (fun i => f i v) s) :
    Computes (.prod .int .int) B F (fun _ => True)
      (fun x => Nat.size x.1.natAbs + Nat.size x.2.natAbs) (fun _ => 0) := by
  refine computes_of_glue f (fun _ => True) (fun v : Fin 2 → ℕ => v 0 + v 1 + 2) 3 hf
    (fun _ _ _ _ _ => trivial) ?_ fun x v s _ hA => hB x v s hA.1 hA.2
  rintro ⟨x, y⟩ (v : Fin 2 → ℕ) s w - ⟨h0, h1⟩ hw -
  change v 0 = Signed.encode x at h0
  change v 1 = Signed.encode y at h1
  have := encode_le x
  have := encode_le y
  have := mul_le_pow_size x.natAbs y.natAbs
  exact fits_pow (c := 2) (s := Nat.size x.natAbs + Nat.size y.natAbs) (by rw [h0, h1]; omega) hw

theorem glue_fst₂ (P : (Fin 2 → ℕ) → Prop) :
    GlueComputable wordOps (fun v => v 0) P fun v : Fin 2 → ℕ => v 0 + v 1 + 2 :=
  .proj 0 fun v _ => by omega

theorem glue_snd₂ (P : (Fin 2 → ℕ) → Prop) :
    GlueComputable wordOps (fun v => v 1) P fun v : Fin 2 → ℕ => v 0 + v 1 + 2 :=
  .proj 1 fun v _ => by omega

/-- The word of the difference. -/
theorem glue_subW (P : (Fin 2 → ℕ) → Prop) :
    GlueComputable wordOps (fun v => addW (v 0) (negW (v 1))) P
      fun v : Fin 2 → ℕ => v 0 + v 1 + 2 :=
  glue_addW (glue_fst₂ _) (glue_negW (glue_snd₂ _) fun v _ => by omega) fun v _ => by
    have := negW_le (v 1)
    omega

theorem computes_int_add' : Computes (.prod .int .int) .int (fun x : ℤ × ℤ => x.1 + x.2)
    (fun _ => True) (fun x => Nat.size x.1.natAbs + Nat.size x.2.natAbs) (fun _ => 0) := by
  refine computes_int₂ (fun _ v => addW (v 0) (v 1))
    (fun _ => glue_addW (glue_fst₂ _) (glue_snd₂ _) fun v _ => by omega) fun x v s h0 h1 => ?_
  change addW (v 0) (v 1) = _
  rw [h0, h1, addW_encode]

theorem computes_int_sub' : Computes (.prod .int .int) .int (fun x : ℤ × ℤ => x.1 - x.2)
    (fun _ => True) (fun x => Nat.size x.1.natAbs + Nat.size x.2.natAbs) (fun _ => 0) := by
  refine computes_int₂ (fun _ v => addW (v 0) (negW (v 1))) (fun _ => glue_subW _)
    fun x v s h0 h1 => ?_
  change addW (v 0) (negW (v 1)) = _
  rw [h0, h1, negW_encode, addW_encode, sub_eq_add_neg]

/-- `x < y` if `x - y` is negative. -/
theorem computes_int_lt' : Computes (.prod .int .int) .bool (fun x : ℤ × ℤ => decide (x.1 < x.2))
    (fun _ => True) (fun x => Nat.size x.1.natAbs + Nat.size x.2.natAbs) (fun _ => 0) := by
  refine computes_int₂ (fun _ v => addW (v 0) (negW (v 1)) % 2)
    (fun _ => glue_mod_two (glue_subW _) fun v _ => by omega) fun x v s h0 h1 => ?_
  change addW (v 0) (negW (v 1)) % 2 = _
  rw [h0, h1, negW_encode, addW_encode, Signed.encode_mod_two, ← sub_eq_add_neg]
  by_cases h : x.1 < x.2 <;> simp [h]

/-! ## Multiplication -/

/-- The word of a product, from the words of the factors and the product of the absolute values. -/
def mulW (a b m : ℕ) : ℕ := if m = 0 then 0 else if a % 2 = b % 2 then m + m else m + m + 1

theorem mulW_encode (x y : ℤ) :
    mulW (Signed.encode x) (Signed.encode y) (x.natAbs * y.natAbs) = Signed.encode (x * y) := by
  unfold mulW
  rw [← Int.natAbs_mul, Signed.encode_mod_two, Signed.encode_mod_two]
  unfold Signed.encode
  by_cases h0 : x * y = 0
  · simp [h0]
  · obtain ⟨hx, hy⟩ := mul_ne_zero_iff.1 h0
    have h1 : (x * y).natAbs ≠ 0 := by simpa using h0
    rw [ite_eq_right h1]
    rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
    · have := mul_pos_of_neg_of_neg hx hy
      rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left rfl, ite_eq_right this.not_gt]
      omega
    · have := mul_neg_of_neg_of_pos hx hy
      rw [ite_eq_left hx, ite_eq_right hy.not_gt, ite_eq_right (by omega), ite_eq_left this]
      omega
    · have := mul_neg_of_pos_of_neg hx hy
      rw [ite_eq_right hx.not_gt, ite_eq_left hy, ite_eq_right (by omega), ite_eq_left this]
      omega
    · have := mul_pos hx hy
      rw [ite_eq_right hx.not_gt, ite_eq_right hy.not_gt, ite_eq_left rfl, ite_eq_right this.not_gt]
      omega

theorem computes_int_mul' : Computes (.prod .int .int) .int (fun x : ℤ × ℤ => x.1 * x.2)
    (fun _ => True) (fun x => Nat.size x.1.natAbs + Nat.size x.2.natAbs)
    (fun x => Nat.size x.2.natAbs) := by
  have h1 : Computes (.prod .int .int) two (fun x : ℤ × ℤ => (x.1.natAbs, x.2.natAbs))
      (fun _ => True) (fun x => Nat.size x.1.natAbs + Nat.size x.2.natAbs) (fun _ => 0) := by
    refine computes_int₂ (fun i v => ![v 0 / 2, v 1 / 2] i) (fun i => ?_) fun x v s h0 h1 => ?_
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i
      · exact glue_half (glue_fst₂ _) fun v _ => by omega
      · exact glue_half (glue_snd₂ _) fun v _ => by omega
    · constructor
      · change v 0 / 2 = _
        rw [h0, Signed.encode_div_two]
      · change v 1 / 2 = _
        rw [h1, Signed.encode_div_two]
  have h2 := computes_mul'.comp h1 (fun _ _ => trivial) fun _ _ => le_rfl
  have h3 : Computes (.prod (.prod .int .int) .nat) .int (fun x : (ℤ × ℤ) × ℕ => x.1.1 * x.1.2)
      (fun x => x.2 = x.1.1.natAbs * x.1.2.natAbs)
      (fun x => Nat.size x.1.1.natAbs + Nat.size x.1.2.natAbs) (fun _ => 0) := by
    refine computes_of_glue (fun _ (v : Fin 3 → ℕ) => mulW (v 0) (v 1) (v 2)) (fun _ => True)
      (fun v : Fin 3 → ℕ => v 0 + v 1 + 2 * v 2 + 1) 3 (fun _ => ?_) (fun _ _ _ _ _ => trivial) ?_ ?_
    · have p0 : ∀ Q, GlueComputable wordOps (fun v => v 0) Q
          (fun v : Fin 3 → ℕ => v 0 + v 1 + 2 * v 2 + 1) := fun Q => .proj 0 fun v _ => by omega
      have p1 : ∀ Q, GlueComputable wordOps (fun v => v 1) Q
          (fun v : Fin 3 → ℕ => v 0 + v 1 + 2 * v 2 + 1) := fun Q => .proj 1 fun v _ => by omega
      have p2 : ∀ Q, GlueComputable wordOps (fun v => v 2) Q
          (fun v : Fin 3 → ℕ => v 0 + v 1 + 2 * v 2 + 1) := fun Q => .proj 2 fun v _ => by omega
      have hd : ∀ Q, GlueComputable wordOps (fun v => v 2 + v 2) Q
          (fun v : Fin 3 → ℕ => v 0 + v 1 + 2 * v 2 + 1) :=
        fun Q => glue_add (p2 _) (p2 _) fun v _ => by omega
      unfold mulW
      exact .ite_eq_staged (p2 _) (glue_zero _ _) (glue_zero _ _) (.ite_eq_staged
        (glue_mod_two (p0 _) fun v _ => by omega) (glue_mod_two (p1 _) fun v _ => by omega) (hd _)
        (glue_add (hd _) (.const 1 fun v _ => by omega) fun v _ => by omega))
    · rintro ⟨⟨x, y⟩, m⟩ (v : Fin 3 → ℕ) s w hx ⟨⟨h0, h1⟩, h2⟩ hw -
      change v 0 = Signed.encode x at h0
      change v 1 = Signed.encode y at h1
      change v 2 = m at h2
      change m = x.natAbs * y.natAbs at hx
      have := encode_le x
      have := encode_le y
      have := mul_le_pow_size x.natAbs y.natAbs
      refine fits_pow (c := 2) (s := Nat.size x.natAbs + Nat.size y.natAbs) ?_ hw
      rw [h0, h1, h2, hx]
      omega
    · rintro ⟨⟨x, y⟩, m⟩ (v : Fin 3 → ℕ) s hx ⟨⟨h0, h1⟩, h2⟩
      change v 0 = Signed.encode x at h0
      change v 1 = Signed.encode y at h1
      change v 2 = m at h2
      change m = x.natAbs * y.natAbs at hx
      change mulW (v 0) (v 1) (v 2) = Signed.encode (x * y)
      rw [h0, h1, h2, hx, mulW_encode]
  exact (h2.bind h3 fun _ _ => rfl).weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by simp

/-! ## Shifts and division -/

/-- The word of `x 2 ^ k`: shift twice the absolute value, and add the sign. -/
theorem computes_int_shiftLeft' : Computes (.prod .int .nat) .int
    (fun x : ℤ × ℕ => x.1 * 2 ^ x.2) (fun _ => True) (fun x => Nat.size x.1.natAbs + x.2)
    (fun _ => 0) := by
  refine computes_of_glue (fun _ (v : Fin 2 → ℕ) => (v 0 - v 0 % 2) * 2 ^ v 1 + v 0 % 2)
    (fun _ => True) (fun v : Fin 2 → ℕ => v 0 * 2 ^ v 1 + v 1 + 1) 2 (fun _ => ?_)
    (fun _ _ _ _ _ => trivial) ?_ ?_
  · have p0 : GlueComputable wordOps (fun v => v 0) (fun _ => True)
        (fun v : Fin 2 → ℕ => v 0 * 2 ^ v 1 + v 1 + 1) := .proj 0 fun v _ => by
      have : v 0 ≤ v 0 * 2 ^ v 1 := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      omega
    have hs := glue_mod_two p0 fun v _ => by omega
    have hle : ∀ v : Fin 2 → ℕ, (v 0 - v 0 % 2) * 2 ^ v 1 ≤ v 0 * 2 ^ v 1 := fun v =>
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    refine glue_add (glue_shl (glue_sub p0 hs) (.proj (1 : Fin 2) fun v _ => by omega)
      fun v _ => ?_) hs fun v _ => ?_
    · have := hle v
      omega
    · have := hle v
      omega
  · rintro ⟨x, k⟩ (v : Fin 2 → ℕ) s w - ⟨h0, h1⟩ hw -
    change v 0 = Signed.encode x at h0
    change v 1 = k at h1
    refine fits_pow (c := 1) (s := Nat.size x.natAbs + k) (le_trans ?_ (shift_le x.natAbs k)) hw
    have := Nat.mul_le_mul_right (2 ^ k) (encode_le x)
    rw [h0, h1]
    omega
  · rintro ⟨x, k⟩ (v : Fin 2 → ℕ) s - ⟨h0, h1⟩
    change v 0 = Signed.encode x at h0
    change v 1 = k at h1
    change (v 0 - v 0 % 2) * 2 ^ v 1 + v 0 % 2 = Signed.encode (x * 2 ^ k)
    rw [h0, h1, Signed.encode_mod_two]
    have hp : (0 : ℤ) < 2 ^ k := by positivity
    have hi : x * 2 ^ k < 0 ↔ x < 0 :=
      ⟨fun h => neg_of_mul_neg_left h hp.le, fun h => mul_neg_of_neg_of_pos h hp⟩
    have ha : (x * 2 ^ k).natAbs = x.natAbs * 2 ^ k := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    unfold Signed.encode
    simp only [hi, ha, Nat.add_sub_cancel]
    ring

/-- The number whose quotient is needed: `|x|`, or `|x| - 1` if `x` is negative. -/
def divArg (a : ℕ) : ℕ := if a % 2 = 0 then a / 2 else a / 2 - 1

/-- The word of the quotient of integers, from the word of `x` and the quotient of `divArg`. -/
def divW (a q : ℕ) : ℕ := if a % 2 = 0 then q + q else q + q + 2 + 1

/-- For negative `x`, the quotient `x / d` rounded down is `-((|x| - 1) / d + 1)`. -/
theorem divW_encode (x : ℤ) {d : ℕ} (hd : 0 < d) :
    divW (Signed.encode x) (divArg (Signed.encode x) / d) = Signed.encode (x / (d : ℤ)) := by
  unfold divW divArg
  rcases encode_cases x with ⟨-, n, rfl, e⟩ | ⟨-, n, rfl, hn, e⟩
  · have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : 2 * n / 2 = n := by omega
    rw [e, ite_eq_left h1, ite_eq_left h1, h2, ← Int.natCast_div, encode_natCast]
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h1 : ¬ (2 * m.succ + 1) % 2 = 0 := by omega
    have h2 : (2 * m.succ + 1) / 2 - 1 = m := by omega
    have h3 : (-(m.succ : ℤ)) / (d : ℤ) = -(((m / d : ℕ) : ℤ) + 1) := by
      have h := Int.negSucc_ediv m (b := (d : ℤ)) (by omega)
      rw [Int.negSucc_eq] at h
      rw [Nat.succ_eq_add_one, Nat.cast_add_one, h, Int.natCast_div]
      rfl
    rw [e, ite_eq_right h1, ite_eq_right h1, h2, h3, encode_neg_succ]
    omega

theorem divArg_le (a : ℕ) : divArg a ≤ a := by
  unfold divArg
  split_ifs <;> omega

theorem glue_divArg {k : ℕ} {P : (Fin k → ℕ) → Prop} {f bound : (Fin k → ℕ) → ℕ}
    (hf : GlueComputable wordOps f P bound) (hb : ∀ v, P v → 1 ≤ bound v) :
    GlueComputable wordOps (fun v => divArg (f v)) P bound := by
  have hh := glue_half hf hb
  exact .ite_eq_staged (glue_mod_two hf hb) (glue_zero _ _) (glue_dom hh fun _ h => h.1)
    (glue_dom (glue_sub hh (.const 1 hb)) fun _ h => h.1)

theorem glue_divW {k : ℕ} {P : (Fin k → ℕ) → Prop} {f g bound : (Fin k → ℕ) → ℕ}
    (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound)
    (hb : ∀ v, P v → g v + g v + 3 ≤ bound v) :
    GlueComputable wordOps (fun v => divW (f v) (g v)) P bound := by
  have hd := glue_add hg hg fun v hv => by have := hb v hv; omega
  have h2 := glue_add hd (.const 2 fun v hv => by have := hb v hv; omega) fun v hv => by
    have := hb v hv
    omega
  have h3 := glue_add h2 (.const 1 fun v hv => by have := hb v hv; omega) hb
  exact .ite_eq_staged (glue_mod_two hf fun v hv => by have := hb v hv; omega) (glue_zero _ _)
    (glue_dom hd fun _ h => h.1) (glue_dom h3 fun _ h => h.1)

theorem computes_int_shiftRight' : Computes (.prod .int .nat) .int
    (fun x : ℤ × ℕ => x.1 / 2 ^ x.2) (fun _ => True) (fun x => Nat.size x.1.natAbs + x.2)
    (fun _ => 0) := by
  have hq : ∀ v : Fin 2 → ℕ, divArg (v 0) / 2 ^ v 1 ≤ v 0 := fun v =>
    (Nat.div_le_self _ _).trans (divArg_le _)
  refine computes_of_glue (fun _ (v : Fin 2 → ℕ) => divW (v 0) (divArg (v 0) / 2 ^ v 1))
    (fun _ => True) (fun v : Fin 2 → ℕ => 2 * v 0 + v 1 + 3) 4 (fun _ => ?_)
    (fun _ _ _ _ _ => trivial) ?_ ?_
  · have p0 : GlueComputable wordOps (fun v => v 0) (fun _ => True)
        (fun v : Fin 2 → ℕ => 2 * v 0 + v 1 + 3) := .proj 0 fun v _ => by omega
    refine glue_divW p0 (glue_shr (glue_divArg p0 fun v _ => by omega)
      (.proj (1 : Fin 2) fun v _ => by omega)) fun v _ => ?_
    have := hq v
    omega
  · rintro ⟨x, k⟩ (v : Fin 2 → ℕ) s w - ⟨h0, h1⟩ hw -
    change v 0 = Signed.encode x at h0
    change v 1 = k at h1
    have := encode_le x
    have := mul_le_pow_size x.natAbs k
    have h2 : 2 ^ (Nat.size x.natAbs + Nat.size k) ≤ 2 ^ (Nat.size x.natAbs + k) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left (size_le_self k) _)
    refine fits_pow (c := 3) (s := Nat.size x.natAbs + k) ?_ hw
    rw [h0, h1]
    omega
  · rintro ⟨x, k⟩ (v : Fin 2 → ℕ) s - ⟨h0, h1⟩
    change v 0 = Signed.encode x at h0
    change v 1 = k at h1
    change divW (v 0) (divArg (v 0) / 2 ^ v 1) = Signed.encode (x / 2 ^ k)
    rw [h0, h1, divW_encode x (Nat.two_pow_pos k)]
    push_cast
    rfl

theorem computes_int_div' : Computes (.prod .int .nat) .int (fun x : ℤ × ℕ => x.1 / (x.2 : ℤ))
    (fun x => 0 < x.2) (fun x => Nat.size x.1.natAbs + Nat.size x.2)
    (fun x => Nat.size x.1.natAbs) := by
  have harg : ∀ x : ℤ, divArg (Signed.encode x) ≤ x.natAbs := fun x => by
    unfold divArg
    rw [Signed.encode_div_two]
    split_ifs <;> omega
  have h1 : Computes (.prod .int .nat) two (fun x : ℤ × ℕ => (divArg (Signed.encode x.1), x.2))
      (fun x => 0 < x.2) (fun x => Nat.size x.1.natAbs + Nat.size x.2) (fun _ => 0) := by
    refine computes_of_glue (fun i (v : Fin 2 → ℕ) => ![divArg (v 0), v 1] i) (fun _ => True)
      (fun v : Fin 2 → ℕ => v 0 + v 1 + 1) 2 (fun i => ?_) (fun _ _ _ _ _ => trivial) ?_ ?_
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) i
      · exact glue_divArg (glue_fst _) fun v _ => by omega
      · exact glue_snd _
    · rintro ⟨x, d⟩ (v : Fin 2 → ℕ) s w - ⟨h0, h1⟩ hw -
      change v 0 = Signed.encode x at h0
      change v 1 = d at h1
      have := encode_le x
      have := mul_le_pow_size x.natAbs d
      refine fits_pow (c := 1) (s := Nat.size x.natAbs + Nat.size d) ?_ hw
      rw [h0, h1]
      omega
    · rintro x (v : Fin 2 → ℕ) s - ⟨h0, h1⟩
      exact ⟨congrArg divArg h0, h1⟩
  have h2 := computes_divMod'.comp h1 (fun _ h => h) fun x _ =>
    Nat.add_le_add_right (Nat.size_le_size (harg x.1)) _
  have h3 : Computes (.prod (.prod .int .nat) two) .int
      (fun x : (ℤ × ℕ) × ℕ × ℕ => x.1.1 / (x.1.2 : ℤ))
      (fun x => 0 < x.1.2 ∧ x.2.1 = divArg (Signed.encode x.1.1) / x.1.2)
      (fun x => Nat.size x.1.1.natAbs + Nat.size x.1.2) (fun _ => 0) := by
    refine computes_of_glue (fun _ (v : Fin 4 → ℕ) => divW (v 0) (v 2)) (fun _ => True)
      (fun v : Fin 4 → ℕ => v 0 + 2 * v 2 + 3) 3 (fun _ => ?_) (fun _ _ _ _ _ => trivial) ?_ ?_
    · exact glue_divW (.proj (0 : Fin 4) fun v _ => by omega) (.proj (2 : Fin 4) fun v _ => by omega)
        fun v _ => by omega
    · rintro ⟨⟨x, d⟩, q, r⟩ (v : Fin 4 → ℕ) s w hx ⟨⟨h0, -⟩, h2, -⟩ hw -
      change v 0 = Signed.encode x at h0
      change v 2 = q at h2
      have hq : q ≤ x.natAbs := by
        rw [show q = _ from hx.2]
        exact (Nat.div_le_self _ _).trans (harg x)
      have := encode_le x
      have := mul_le_pow_size x.natAbs d
      refine fits_pow (c := 2) (s := Nat.size x.natAbs + Nat.size d) ?_ hw
      rw [h0, h2]
      omega
    · rintro ⟨⟨x, d⟩, q, r⟩ (v : Fin 4 → ℕ) s hx ⟨⟨h0, -⟩, h2, -⟩
      change v 0 = Signed.encode x at h0
      change v 2 = q at h2
      change divW (v 0) (v 2) = Signed.encode (x / (d : ℤ))
      rw [h0, h2, show q = _ from hx.2, divW_encode x hx.1]
  refine (h2.bind h3 fun x hx => ⟨hx, rfl⟩).weaken 1 (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => by omega) fun x _ => ?_
  have := Nat.size_le_size (harg x.1)
  simp only
  omega

end Arith

end MinCostFlowRandomizedNearLinear
