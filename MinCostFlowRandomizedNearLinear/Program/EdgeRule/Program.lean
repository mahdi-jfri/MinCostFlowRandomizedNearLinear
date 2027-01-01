module

public import MinCostFlowRandomizedNearLinear.Program.EdgeRule.Formula
public import MinCostFlowRandomizedNearLinear.Program.Section7.Num

/-!
# The program for the edge rule

All numbers of the fraction in `EdgeRule/Formula.lean` have `O(h)` bits, and all exponents are `O(h)`. So
the closure rules `Amt` and `Num` build the program. It takes `O(h)` word operations.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EdgeRuleProgram

open BoxProgram

/-- How the input is stored. -/
abbrev inp : Layout (ℕ × ℕ × ℤ × ℤ) := Layout.nat.prod (Layout.nat.prod (Layout.int.prod .int))

/-- The inputs of the program. -/
def Dom (x : ℕ × ℕ × ℤ × ℤ) : Prop :=
  x.1 = 256 * x.2.1 ∧ |x.2.2.1| ≤ 2 ^ (62 * x.2.1) ∧ |x.2.2.2| ≤ 2 ^ (1400 * x.1)

/-- A number that is computed in `O(h)` steps and is `O(h)`. -/
abbrev A (f : ℕ × ℕ × ℤ × ℤ → ℕ) : Prop := Amt inp Dom (fun x => x.1) (fun x => x.1) f

/-- An integer that is computed in `O(h)` steps and has `O(h)` bits. -/
abbrev N (f : ℕ × ℕ × ℤ × ℤ → ℤ) : Prop := Num inp Dom (fun x => x.1) (fun x => x.1) f

/-- The number of digits of an integer. -/
theorem A.size {f : ℕ × ℕ × ℤ × ℤ → ℤ} (hf : N f) : A fun x => Nat.size (f x).natAbs := by
  obtain ⟨hf, k, hk⟩ := hf
  exact ⟨comp computes_size (comp computes_natAbs hf k (fun _ _ => trivial) hk
    fun _ _ => Nat.zero_le _) k (fun _ _ => trivial) hk hk, k, hk⟩

/-- Half of a number, rounded down. -/
theorem A.half {f : ℕ × ℕ × ℤ × ℤ → ℕ} (hf : A f) : A fun x => f x / 2 := by
  obtain ⟨hf, k, hk⟩ := hf
  have h1 : Computes inp .nat (fun x => f x / 2 ^ 1) Dom (fun x => x.1) (fun x => x.1) :=
    comp computes_shiftRight (pair hf (natConst 1 _ _ _)) (k + 1) (fun _ _ => trivial)
      (fun x hx => by
        have h2 : f x ≤ k * (x.1 + 1) := hk x hx
        have h3 := size_le_self (f x)
        have h4 : Nat.size 1 = 1 := by simp
        simp only [bits₂, Nat.add_mul, h4]
        omega) fun _ _ => Nat.zero_le _
  exact ⟨BoxProgram.congr h1 fun _ _ => by rw [pow_one], k, fun x hx =>
    (Nat.div_le_self _ _).trans (hk x hx)⟩

/-- An integer of magnitude at most `2 ^ k` has at most `k + 1` digits. -/
theorem size_natAbs_le {z : ℤ} {k : ℕ} (hz : |z| ≤ 2 ^ k) : Nat.size z.natAbs ≤ k + 1 := by
  refine Nat.size_le.2 (lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)))
  zify
  exact hz

/-! ### The input -/

theorem a_big : A fun x => x.1 :=
  ⟨fst (ident inp _ _ _), 1, fun _ _ => by omega⟩

theorem a_h : A fun x => x.2.1 :=
  ⟨fst (snd (ident inp _ _ _)), 1, fun x hx => by
    have := hx.1
    dsimp only
    omega⟩

theorem n_s : N fun x => x.2.2.1 :=
  ⟨fst (snd (snd (ident inp _ _ _))), 1, fun x hx => by
    have := size_natAbs_le hx.2.1
    have := hx.1
    dsimp only
    omega⟩

theorem n_z : N fun x => x.2.2.2 :=
  ⟨snd (snd (snd (ident inp _ _ _))), 1400, fun x hx => by
    have := size_natAbs_le hx.2.2
    dsimp only
    omega⟩

theorem N.times {f g : ℕ × ℕ × ℤ × ℤ → ℤ} (hf : N f) (hg : N g) : N fun x => f x * g x :=
  Num.mul hf hg fun _ _ => le_rfl

/-! ### The exponents -/

theorem a_kExp : A fun x => kExp x.2.1 := by
  have h1 : A fun x => 256 * x.2.1 - 1 := (a_h.cmul 256).sub (.const 1)
  obtain ⟨h1, k, hk⟩ := h1
  have h2 : N fun x => ((256 * x.2.1 - 1 : ℕ) : ℤ) :=
    Num.ofNat h1 k fun x hx => (size_le_self _).trans (hk x hx)
  exact A.size h2

theorem a_qExp : A fun x => qExp x.2.1 :=
  A.half ((Amt.const 69).add (a_kExp.cmul 5))

theorem a_aExp : A fun x => aExp x.2.1 x.2.2.1 :=
  (A.size (((Num.pow (a_h.cmul 22)).add (n_s.max .zero)).sub .one)).sub (a_h.cmul 22)

theorem a_pExp : A fun x => pExp x.2.1 x.2.2.1 := a_aExp.add a_qExp

theorem a_base : A fun x => 1100 * x.1 + aExp x.2.1 x.2.2.1 := (a_big.cmul 1100).add a_aExp

theorem a_tExp : A fun x => tExp x.1 x.2.1 x.2.2.1 :=
  (a_base.add (a_h.cmul 22)).add (a_pExp.cmul 2)

/-! ### The fraction -/

theorem n_neg : N fun x => max (-x.2.2.1) 0 := n_s.neg.max .zero

theorem n_tNum : N fun x => tNum x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((n_neg.shift (a_base.add (a_pExp.cmul 2))).add
    (n_z.shift ((a_h.cmul 22).add (a_pExp.cmul 2)))).sub (n_s.shift a_base)

theorem n_rNum : N fun x => rNum x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (Num.pow ((a_base.add (a_h.cmul 22)).add a_pExp)).add (n_tNum.max n_tNum.neg)

theorem n_factor : N fun x => 2 ^ (2 * pExp x.2.1 x.2.2.1) + 1 :=
  (Num.pow (a_pExp.cmul 2)).add .one

theorem n_uNum : N fun x => uNum x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((((N.times (n_tNum.max .zero) n_rNum).shift (a_pExp.cmul 2)).add (Num.pow (a_tExp.cmul 2))).sub
    (N.times (N.times (n_neg.shift (a_base.add (a_pExp.cmul 2))) n_rNum) n_factor)).shift
      (a_aExp.add (a_big.cmul 8))

theorem n_uDen : N fun x => uDen x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (N.times n_rNum n_factor).shift a_tExp

/-- The program: all numbers of the fraction, and one long division. -/
theorem num_approx : N approx :=
  Num.div n_uNum n_uDen (fun _ _ => uDen_pos _ _ _ _) fun _ _ => le_rfl

end EdgeRuleProgram

end MinCostFlowRandomizedNearLinear
