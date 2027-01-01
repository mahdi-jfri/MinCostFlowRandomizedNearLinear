module

public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import Mathlib.Data.Nat.Size
public import MinCostFlowRandomizedNearLinear.Program.Compose

/-!
# Formulas over words

A formula that is built from registers, constants, the four word operations and comparisons is computed
in `O(1)` steps. `GlueComputable wordOps f P bound` of the library says this for a formula `f` on the
registers with `P`. All its intermediate values are at most `bound`. This file gives the closure rules
for the word operations of the paper, and `computes_of_glue`, which turns formulas into `Computes`.
The last part has the formulas for integers in the encoding `Signed.encode`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

namespace Arith

variable {k : ℕ} {P : (Fin k → ℕ) → Prop} {f g bound : (Fin k → ℕ) → ℕ}

/-! ## Closure rules -/

theorem glue_bin (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound)
    (op : BinOp)
    (hop : StandardOp.bin op ∈ [StandardOp.bin .add, .bin .sub, .bin .shiftLeft, .bin .shiftRight])
    (hb : ∀ v, P v → op.eval (f v) (g v) ≤ bound v) :
    GlueComputable wordOps (fun v => op.eval (f v) (g v)) P bound := by
  obtain ⟨tf, hf⟩ := hf
  obtain ⟨tg, hg⟩ := hg
  exact (GlueComputes.binary hf hg (h := fun v => op.eval (f v) (g v))
    (⟨.bin op, hop⟩ : wordOps.Op) id (by simp [wordOps, Basis.restrict]) (fun _ _ _ => rfl) hb).computable

theorem glue_add (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound)
    (hb : ∀ v, P v → f v + g v ≤ bound v) : GlueComputable wordOps (fun v => f v + g v) P bound :=
  glue_bin hf hg .add (by simp) hb

theorem glue_sub (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound) :
    GlueComputable wordOps (fun v => f v - g v) P bound :=
  glue_bin hf hg .sub (by simp) fun v hv =>
    (Nat.sub_le _ _).trans (hf.choose_spec.1 v hv)

theorem glue_shl (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound)
    (hb : ∀ v, P v → f v * 2 ^ g v ≤ bound v) :
    GlueComputable wordOps (fun v => f v * 2 ^ g v) P bound := by
  have h := glue_bin hf hg .shiftLeft (by simp) (by simpa [BinOp.eval, Nat.shiftLeft_eq] using hb)
  simpa only [BinOp.eval, Nat.shiftLeft_eq] using h

theorem glue_shr (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound) :
    GlueComputable wordOps (fun v => f v / 2 ^ g v) P bound := by
  have h := glue_bin hf hg .shiftRight (by simp) fun v hv => by
    simp only [BinOp.eval, Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans (hf.choose_spec.1 v hv)
  simpa only [BinOp.eval, Nat.shiftRight_eq_div_pow] using h

theorem glue_half (hf : GlueComputable wordOps f P bound) (hb : ∀ v, P v → 1 ≤ bound v) :
    GlueComputable wordOps (fun v => f v / 2) P bound := by
  simpa only [pow_one] using glue_shr hf (GlueComputable.const 1 hb)

/-- The last binary digit. -/
theorem glue_mod_two (hf : GlueComputable wordOps f P bound) (hb : ∀ v, P v → 1 ≤ bound v) :
    GlueComputable wordOps (fun v => f v % 2) P bound := by
  have hh := glue_half hf hb
  have h := glue_sub hf (glue_add hh hh fun v hv => by
    have := hf.choose_spec.1 v hv
    omega)
  refine (funext fun v => ?_ : (fun v => f v - (f v / 2 + f v / 2)) = fun v => f v % 2) ▸ h
  omega

/-- Restrict a formula to fewer registers' values. -/
theorem glue_dom {Q : (Fin k → ℕ) → Prop} (hf : GlueComputable wordOps f P bound)
    (h : ∀ v, Q v → P v) : GlueComputable wordOps f Q bound := by
  obtain ⟨t, hf⟩ := hf
  exact (hf.reindex id h fun _ _ => le_rfl).computable

/-! ## From formulas to programs -/

/-- A list of formulas is a program that takes `O(1)` steps. -/
theorem computes_of_glue {X Y : Type*} {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → Prop}
    {size : X → ℕ} (f : Fin B.words → (Fin A.words → ℕ) → ℕ) (P : (Fin A.words → ℕ) → Prop)
    (bound : (Fin A.words → ℕ) → ℕ) (K : ℕ) (hf : ∀ i, GlueComputable wordOps (f i) P bound)
    (hP : ∀ x v s, dom x → A.Holds x v s → P v)
    (hfit : ∀ x v s w, dom x → A.Holds x v s → K * (size x + 1) ≤ w → (∀ i, Fits w (v i)) →
      Fits w (bound v))
    (hB : ∀ x v s, dom x → A.Holds x v s → B.Holds (F x) (fun i => f i v) s) :
    Computes A B F dom size (fun _ => 0) := by
  have h := Realizes.pure₀ (B := wordOps) (.refl (Fin A.words → ℕ)) (.refl (Fin B.words → ℕ))
    (fun v i => f i v) f (P := P) (bound := bound) (fun w v => Fits w (bound v)) (fun _ _ => rfl) hf
    (fun _ _ _ _ h => h)
  refine ⟨fun v => pure fun i => f i v, K, fun _ _ => 0, h.consequence ?_ fun _ _ => le_rfl, ?_⟩
  · rintro w v s hv - ⟨x, hx, hA, hr⟩
    exact ⟨hP x v s hx hA, hfit x v s w hx hA hr.1 hv⟩
  · intro x v s w hx hA hr hv hw
    exact ⟨trivial, hB x v s hx hA, ⟨le_rfl, fun _ _ => rfl⟩, Nat.le_add_right _ _, Nat.zero_le _⟩

/-! ## Sizes -/

/-- A number fits in a word if it is at most `2 ^ (c + s)` and the word has `(c + 1) (s + 1)` bits. -/
theorem fits_pow {a c s w : ℕ} (ha : a ≤ 2 ^ c * 2 ^ s) (hw : (c + 1) * (s + 1) ≤ w) : Fits w a := by
  have h : c + s < w := by
    have : (c + 1) * (s + 1) = c * s + (c + s) + 1 := by ring
    omega
  rw [← pow_add] at ha
  exact ha.trans_lt (Nat.pow_lt_pow_right (by norm_num) h)

theorem succ_le_pow_size (a : ℕ) : a + 1 ≤ 2 ^ Nat.size a := Nat.lt_size_self a

/-- The bound for all formulas in two numbers. -/
theorem mul_le_pow_size (a b : ℕ) : a * b + a + b + 1 ≤ 2 ^ (Nat.size a + Nat.size b) := by
  rw [pow_add]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul (succ_le_pow_size a) (succ_le_pow_size b))
  ring

theorem size_le_self (a : ℕ) : Nat.size a ≤ a := Nat.size_le.2 Nat.lt_two_pow_self

theorem size_half {a : ℕ} (h : a ≠ 0) : Nat.size a = Nat.size (a / 2) + 1 := by
  refine le_antisymm (Nat.size_le.2 ?_) ?_
  · have := Nat.lt_size_self (a / 2)
    rw [pow_succ]
    omega
  · refine Nat.succ_le_of_lt (Nat.lt_size.2 ?_)
    rcases Nat.eq_zero_or_pos (a / 2) with h0 | h0
    · simp [h0]
      omega
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.2 h0).ne'
      have h1 : 2 ^ n ≤ a / 2 := Nat.lt_size.1 (by omega)
      rw [hn, Nat.succ_eq_add_one, pow_succ]
      omega

/-! ## Integers

The word of an integer is twice its absolute value, plus one if it is negative. -/

/-- The word of `-x`. -/
def negW (a : ℕ) : ℕ := if a = 0 then 0 else if a % 2 = 0 then a + 1 else a - 1

/-- The word of `x + y` for `0 ≤ x` and `y < 0`. -/
def diffW (a b : ℕ) : ℕ := if b < a then a + 1 - b else if b = a + 1 then 0 else b - a

/-- The word of `x + y`. -/
def addW (a b : ℕ) : ℕ :=
  if a % 2 = b % 2 then a + b - a % 2 else if a % 2 < b % 2 then diffW a b else diffW b a

theorem encode_cases (x : ℤ) :
    (0 ≤ x ∧ ∃ n : ℕ, x = n ∧ Signed.encode x = 2 * n) ∨
      (x < 0 ∧ ∃ n : ℕ, x = -n ∧ 0 < n ∧ Signed.encode x = 2 * n + 1) := by
  rcases lt_or_ge x 0 with h | h
  · exact .inr ⟨h, x.natAbs, by omega, by omega, by simp [Signed.encode, h]⟩
  · exact .inl ⟨h, x.natAbs, by omega, by simp [Signed.encode, h.not_gt]⟩

theorem negW_encode (x : ℤ) : negW (Signed.encode x) = Signed.encode (-x) := by
  unfold negW
  rcases encode_cases x with ⟨h, n, hn, e⟩ | ⟨h, n, hn, hp, e⟩ <;>
  rcases encode_cases (-x) with ⟨h', n', hn', e'⟩ | ⟨h', n', hn', hp', e'⟩ <;>
  rw [e, e'] <;> split_ifs <;> first | contradiction | omega

theorem addW_encode (x y : ℤ) :
    addW (Signed.encode x) (Signed.encode y) = Signed.encode (x + y) := by
  unfold addW diffW
  rcases encode_cases x with ⟨h, n, hn, e⟩ | ⟨h, n, hn, hp, e⟩ <;>
  rcases encode_cases y with ⟨h', n', hn', e'⟩ | ⟨h', n', hn', hp', e'⟩ <;>
  rcases encode_cases (x + y) with ⟨h'', n'', hn'', e''⟩ | ⟨h'', n'', hn'', hp'', e''⟩ <;>
  rw [e, e', e''] <;> split_ifs <;> omega

theorem glue_negW (hf : GlueComputable wordOps f P bound) (hb : ∀ v, P v → f v + 1 ≤ bound v) :
    GlueComputable wordOps (fun v => negW (f v)) P bound := by
  have h0 : GlueComputable wordOps (fun _ => 0) P bound := .const 0 fun _ _ => Nat.zero_le _
  have h1 : GlueComputable wordOps (fun _ => 1) P bound := .const 1 fun v hv => by
    have := hb v hv
    omega
  have hm := glue_mod_two hf fun v hv => by have := hb v hv; omega
  unfold negW
  refine .ite_eq_staged hf h0 (glue_dom h0 fun _ h => h.1) (.ite_eq_staged
    (glue_dom hm fun _ h => h.1) (glue_dom h0 fun _ h => h.1) ?_ ?_)
  · exact glue_dom (glue_add hf h1 hb) fun _ h => h.1.1
  · exact glue_dom (glue_sub hf h1) fun _ h => h.1.1

theorem glue_diffW (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound)
    (hb : ∀ v, P v → f v + g v + 1 ≤ bound v) :
    GlueComputable wordOps (fun v => diffW (f v) (g v)) P bound := by
  have h0 : GlueComputable wordOps (fun _ => 0) P bound := .const 0 fun _ _ => Nat.zero_le _
  have h1 : GlueComputable wordOps (fun _ => 1) P bound := .const 1 fun v hv => by
    have := hb v hv
    omega
  have hs := glue_add hf h1 fun v hv => by have := hb v hv; omega
  unfold diffW
  refine .ite_lt_staged hg hf (glue_dom (glue_sub hs hg) fun _ h => h.1) (.ite_eq_staged
    (glue_dom hg fun _ h => h.1) (glue_dom hs fun _ h => h.1) ?_ ?_)
  · exact glue_dom h0 fun _ h => h.1.1
  · exact glue_dom (glue_sub hg hf) fun _ h => h.1.1

theorem glue_addW (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound)
    (hb : ∀ v, P v → f v + g v + 1 ≤ bound v) :
    GlueComputable wordOps (fun v => addW (f v) (g v)) P bound := by
  have h1 : ∀ v, P v → 1 ≤ bound v := fun v hv => by have := hb v hv; omega
  have hf2 := glue_mod_two hf h1
  have hg2 := glue_mod_two hg h1
  have hs := glue_add hf hg fun v hv => by have := hb v hv; omega
  unfold addW
  refine .ite_eq_staged hf2 hg2 (glue_dom (glue_sub hs hf2) fun _ h => h.1) (.ite_lt_staged
    (glue_dom hf2 fun _ h => h.1) (glue_dom hg2 fun _ h => h.1) ?_ ?_)
  · exact glue_dom (glue_diffW hf hg hb) fun _ h => h.1.1
  · exact glue_dom (glue_diffW hg hf fun v hv => by have := hb v hv; omega) fun _ h => h.1.1

theorem negW_le (a : ℕ) : negW a ≤ a + 1 := by
  unfold negW
  split_ifs <;> omega

theorem encode_le (x : ℤ) : Signed.encode x ≤ 2 * x.natAbs + 1 :=
  Signed.encode_le_two_mul_add_one le_rfl

end Arith

end MinCostFlowRandomizedNearLinear
