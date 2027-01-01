module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree

/-!
# The preparation of Algorithm 2: tools

Rules that build a program from its parts, with one bound `size` on the number of bits and one bound `time`
on the number of word operations for all parts.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PrepareProgram

open Cslib.WordRAM

variable {X Y Z V : Type*} {A : Layout X} {B : Layout Y} {C : Layout Z} {dom : X → Prop}
  {size time : X → ℕ}

/-! ## Rules -/

/-- Use the result of `F` in a program for `G`. -/
theorem op {F : X → Y} {G : Y → Z} {dom' : Y → Prop} {sz tm : Y → ℕ}
    (hG : Computes B C G dom' sz tm) (hF : Computes A B F dom size time) (hdom : ∀ x, dom x → dom' (F x))
    (K : ℕ) (hsz : ∀ x, dom x → sz (F x) ≤ K * (size x + 1))
    (htm : ∀ x, dom x → tm (F x) ≤ K * (time x + 1)) :
    Computes A C (fun x => G (F x)) dom size time := by
  have h2 : ∀ n, K * (n + 1) + (n + 1) = (K + 1) * (n + 1) := fun n => by ring
  have h4 := Computes.comp hG (hF.weaken (size' := fun x => (K + 1) * (size x + 1))
    (time' := time) 1 (fun _ h => h) (fun _ _ => rfl) (fun x _ => by have := h2 (size x); omega)
    fun _ _ => by omega) hdom fun x hx => by have := hsz x hx; have := h2 (size x); omega
  refine h4.weaken (K + 1) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_rfl) fun x hx => ?_
  have := htm x hx
  have := h2 (time x)
  omega

theorem pr {F : X → Y} {G : X → Z} (hF : Computes A B F dom size time)
    (hG : Computes A C G dom size time) : Computes A (B.prod C) (fun x => (F x, G x)) dom size time :=
  (Computes.pair hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- Less time is also enough. -/
theorem slow {F : X → Y} (hF : TreeFast A B F dom size) : Computes A B F dom size time :=
  hF.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => Nat.zero_le _

/-- Fewer inputs, and another form of the function. -/
theorem sub {F F' : X → Y} {dom' : X → Prop} (hF : Computes A B F dom size time)
    (h : ∀ x, dom' x → dom x) (h' : ∀ x, dom' x → F' x = F x) : Computes A B F' dom' size time :=
  hF.weaken 1 h h' (fun _ _ => by omega) fun _ _ => by omega

/-- A program with `O(1)` word operations after another program. -/
theorem fast {F : X → Y} {G : Y → Z} {dom' : Y → Prop} (hG : TreeFast B C G dom' fun _ => 0)
    (hF : Computes A B F dom size time) (hdom : ∀ x, dom x → dom' (F x)) :
    Computes A C (fun x => G (F x)) dom size time :=
  op hG hF hdom 0 (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem p1 {F : X → Y × Z} (hF : Computes A (B.prod C) F dom size time) :
    Computes A B (fun x => (F x).1) dom size time :=
  fast (TreeFast.id (B.prod C) (fun _ => True) fun _ => 0).fst hF fun _ _ => trivial

theorem p2 {F : X → Y × Z} (hF : Computes A (B.prod C) F dom size time) :
    Computes A C (fun x => (F x).2) dom size time :=
  fast (TreeFast.id (B.prod C) (fun _ => True) fun _ => 0).snd hF fun _ _ => trivial

theorem cond {c : X → Bool} {F G : X → Y} (hc : Computes A .bool c dom size time)
    (hF : Computes A B F (fun x => dom x ∧ c x = true) size time)
    (hG : Computes A B G (fun x => dom x ∧ c x = false) size time) :
    Computes A B (fun x => if c x then F x else G x) dom size time :=
  (Computes.ite hc hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- Whether a number is positive. -/
theorem isPos {F : X → ℕ} (hF : Computes A .nat F dom size time) :
    Computes A .bool (fun x => decide (0 < F x)) dom size time :=
  fast (G := fun n : ℕ => decide (0 < n))
    (((TreeFast.natConst 0).lt (TreeFast.id .nat (fun _ => True) fun _ => 0))) hF fun _ _ => trivial

/-- Read an optional object. If there is none, the result is `z`. -/
theorem elim {F : X → Option Y} {G : Y → Z} (z : Z) (y₀ : Y) (hF : Computes A B.option F dom size time)
    (hG : TreeFast B C G (fun _ => True) fun _ => 0) (hz : TreeFast A C (fun _ => z) dom size) :
    Computes A C (fun x => (F x).elim z G) dom size time := by
  have h1 : Computes A .bool (fun x => (F x).isSome) dom size time :=
    fast (B := B.option) (C := .bool) (G := Option.isSome) (dom' := fun _ => True)
      (Computes.rewire _ (fun _ => Fin.last B.words) fun x v s _ hs => by
        have h1 : v (Fin.last B.words) = if x.isSome then 1 else 0 := hs.1
        change v (Fin.last B.words) = x.isSome.toNat
        rw [h1]
        cases x <;> rfl) hF fun _ _ => trivial
  have h2 : Computes A B (fun x => (F x).getD y₀) (fun x => dom x ∧ (F x).isSome = true) size time :=
    fast (B := B.option) (C := B) (G := fun o => o.getD y₀) (dom' := fun o => o.isSome = true)
      (Computes.rewire _ (fun i => i.castSucc) fun x v s hx hs => by
        cases x with
        | none => simp at hx
        | some z => exact hs.2 z rfl) (sub hF (fun _ h => h.1) fun _ _ => rfl) fun _ h => h.2
  refine sub (cond h1 (fast hG h2 fun _ _ => trivial) (sub (slow hz) (fun _ h => h.1) fun _ _ => rfl))
    (fun _ h => h) fun x _ => ?_
  cases F x <;> rfl

/-! ## Natural numbers with `O(size)` bits -/

theorem size_le_of_le {n a : ℕ} (h : n ≤ 2 ^ a) : Nat.size n ≤ a + 1 :=
  Nat.size_le.2 (h.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self a)))

theorem two_pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right Nat.two_pos h

/-- The number `F` can be computed and has at most `K (size + 1)` bits. -/
structure Num (A : Layout X) (F : X → ℕ) (dom : X → Prop) (size time : X → ℕ) (K : ℕ) : Prop where
  prog : Computes A .nat F dom size time
  le : ∀ x, dom x → F x ≤ 2 ^ (K * (size x + 1))

/-- The integer `F` can be computed and has at most `K (size + 1)` bits. -/
structure IntNum (A : Layout X) (F : X → ℤ) (dom : X → Prop) (size time : X → ℕ) (K : ℕ) : Prop where
  prog : Computes A .int F dom size time
  le : ∀ x, dom x → (F x).natAbs ≤ 2 ^ (K * (size x + 1))

theorem two_bounds {a b K K' s : ℕ} (ha : a ≤ 2 ^ (K * (s + 1))) (hb : b ≤ 2 ^ (K' * (s + 1))) :
    Nat.size a + Nat.size b ≤ (K + K' + 2) * (s + 1) ∧ a + b ≤ 2 ^ ((K + K' + 1) * (s + 1)) := by
  have h1 := size_le_of_le ha
  have h2 := size_le_of_le hb
  have e1 : (K + K' + 2) * (s + 1) = K * (s + 1) + K' * (s + 1) + 2 * (s + 1) := by ring
  have e2 : (K + K' + 1) * (s + 1) = K * (s + 1) + K' * (s + 1) + (s + 1) := by ring
  refine ⟨by omega, ?_⟩
  have h3 := ha.trans (two_pow_mono (Nat.le_add_right _ (K' * (s + 1))))
  have h4 := hb.trans (two_pow_mono (Nat.le_add_left _ (K * (s + 1))))
  have h5 : 2 ^ (K * (s + 1) + K' * (s + 1) + 1) ≤ 2 ^ ((K + K' + 1) * (s + 1)) :=
    two_pow_mono (by omega)
  rw [pow_succ] at h5
  omega

namespace Num

variable {F G : X → ℕ} {K K' : ℕ}

theorem const (n : ℕ) : Num A (fun _ => n) dom size time n where
  prog := slow (TreeFast.natConst n)
  le _ _ := Nat.lt_two_pow_self.le.trans (two_pow_mono (Nat.le_mul_of_pos_right n (Nat.succ_pos _)))

theorem congr (hF : Num A F dom size time K) (h : ∀ x, dom x → G x = F x) : Num A G dom size time K :=
  ⟨sub hF.prog (fun _ h => h) h, fun x hx => h x hx ▸ hF.le x hx⟩

theorem mono (hF : Num A F dom size time K) {dom' : X → Prop} (h : ∀ x, dom' x → dom x) :
    Num A F dom' size time K :=
  ⟨sub hF.prog h fun _ _ => rfl, fun x hx => hF.le x (h x hx)⟩

theorem size_le (hF : Num A F dom size time K) {x : X} (hx : dom x) :
    Nat.size (F x) ≤ (K + 1) * (size x + 1) := by
  have h1 := size_le_of_le (hF.le x hx)
  have h2 : (K + 1) * (size x + 1) = K * (size x + 1) + (size x + 1) := by ring
  omega

theorem add (hF : Num A F dom size time K) (hG : Num A G dom size time K') :
    Num A (fun x => F x + G x) dom size time (K + K' + 1) where
  prog := op (F := fun x => (F x, G x)) computes_add (pr hF.prog hG.prog) (fun _ _ => trivial)
    (K + K' + 2) (fun x hx => (two_bounds (hF.le x hx) (hG.le x hx)).1) fun _ _ => Nat.zero_le _
  le x hx := (two_bounds (hF.le x hx) (hG.le x hx)).2

theorem sub' (hF : Num A F dom size time K) (hG : Num A G dom size time K') :
    Num A (fun x => F x - G x) dom size time K where
  prog := op (F := fun x => (F x, G x)) computes_sub (pr hF.prog hG.prog) (fun _ _ => trivial)
    (K + K' + 2) (fun x hx => (two_bounds (hF.le x hx) (hG.le x hx)).1) fun _ _ => Nat.zero_le _
  le x hx := (Nat.sub_le _ _).trans (hF.le x hx)

theorem max (hF : Num A F dom size time K) (hG : Num A G dom size time K') :
    Num A (fun x => max (F x) (G x)) dom size time (K + K') where
  prog := by
    have h := fast (F := fun x => (F x, G x)) (treeFast_lt fun _ => 0) (pr hF.prog hG.prog)
      fun _ _ => trivial
    refine sub (cond h (sub hG.prog (fun _ h => h.1) fun _ _ => rfl)
      (sub hF.prog (fun _ h => h.1) fun _ _ => rfl)) (fun _ h => h) fun x _ => ?_
    dsimp only
    split_ifs with h1 <;> simp only [decide_eq_true_eq] at h1 <;> omega
  le x hx := by
    refine max_le ((hF.le x hx).trans (two_pow_mono ?_)) ((hG.le x hx).trans (two_pow_mono ?_)) <;>
      exact Nat.mul_le_mul_right _ (by omega)

/-- A shift by a number that is linear in `size`. -/
theorem shl (hF : Num A F dom size time K) (hG : Num A G dom size time K') (J : ℕ)
    (hJ : ∀ x, dom x → G x ≤ J * (size x + 1)) :
    Num A (fun x => F x * 2 ^ G x) dom size time (K + J) where
  prog := op (F := fun x => (F x, G x)) computes_shiftLeft (pr hF.prog hG.prog)
    (fun _ _ => trivial) (K + J + 1) (fun x hx => by
      have h1 := hF.size_le hx
      have h2 := hJ x hx
      have h3 : (K + J + 1) * (size x + 1) = (K + 1) * (size x + 1) + J * (size x + 1) := by ring
      dsimp only
      omega) fun _ _ => Nat.zero_le _
  le x hx := by
    rw [Nat.add_mul, pow_add]
    exact Nat.mul_le_mul (hF.le x hx) (two_pow_mono (hJ x hx))

/-- A product, when there is enough time. -/
theorem mul (hF : Num A F dom size time K) (hG : Num A G dom size time K')
    (ht : ∀ x, dom x → size x ≤ time x) : Num A (fun x => F x * G x) dom size time (K + K') where
  prog := op (F := fun x => (F x, G x)) computes_mul (pr hF.prog hG.prog) (fun _ _ => trivial)
    (K + K' + 2) (fun x hx => (two_bounds (hF.le x hx) (hG.le x hx)).1) fun x hx => by
      refine (hG.size_le hx).trans (Nat.mul_le_mul (by omega) (Nat.succ_le_succ (ht x hx)))
  le x hx := by
    rw [Nat.add_mul, pow_add]
    exact Nat.mul_le_mul (hF.le x hx) (hG.le x hx)

/-- The number of binary digits, when there is enough time. -/
theorem bits (hF : Num A F dom size time K) (ht : ∀ x, dom x → size x ≤ time x) :
    Num A (fun x => Nat.size (F x)) dom size time K where
  prog := op computes_size hF.prog (fun _ _ => trivial) (K + 1) (fun _ hx => hF.size_le hx)
    fun x hx => (hF.size_le hx).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (ht x hx)))
  le x hx := (Nat.size_le.2 Nat.lt_two_pow_self).trans (hF.le x hx)

theorem toInt (hF : Num A F dom size time K) : IntNum A (fun x => (F x : ℤ)) dom size time K where
  prog := op computes_ofNat hF.prog (fun _ _ => trivial) (K + 1) (fun _ hx => hF.size_le hx)
    fun _ _ => Nat.zero_le _
  le x hx := by simpa using hF.le x hx

end Num

namespace IntNum

variable {F G : X → ℤ} {K K' : ℕ}

theorem congr (hF : IntNum A F dom size time K) (h : ∀ x, dom x → G x = F x) :
    IntNum A G dom size time K :=
  ⟨sub hF.prog (fun _ h => h) h, fun x hx => h x hx ▸ hF.le x hx⟩

theorem size_le (hF : IntNum A F dom size time K) {x : X} (hx : dom x) :
    Nat.size (F x).natAbs ≤ (K + 1) * (size x + 1) := by
  have h1 := size_le_of_le (hF.le x hx)
  have h2 : (K + 1) * (size x + 1) = K * (size x + 1) + (size x + 1) := by ring
  omega

theorem add (hF : IntNum A F dom size time K) (hG : IntNum A G dom size time K') :
    IntNum A (fun x => F x + G x) dom size time (K + K' + 1) where
  prog := op (F := fun x => (F x, G x)) computes_int_add (pr hF.prog hG.prog) (fun _ _ => trivial)
    (K + K' + 2) (fun x hx => (two_bounds (hF.le x hx) (hG.le x hx)).1) fun _ _ => Nat.zero_le _
  le x hx := (Int.natAbs_add_le _ _).trans (two_bounds (hF.le x hx) (hG.le x hx)).2

theorem neg (hF : IntNum A F dom size time K) : IntNum A (fun x => -F x) dom size time K where
  prog := op computes_neg hF.prog (fun _ _ => trivial) (K + 1) (fun _ hx => hF.size_le hx)
    fun _ _ => Nat.zero_le _
  le x hx := by simpa using hF.le x hx

theorem natAbs (hF : IntNum A F dom size time K) : Num A (fun x => (F x).natAbs) dom size time K where
  prog := op computes_natAbs hF.prog (fun _ _ => trivial) (K + 1) (fun _ hx => hF.size_le hx)
    fun _ _ => Nat.zero_le _
  le := hF.le

theorem toNat (hF : IntNum A F dom size time K) : Num A (fun x => (F x).toNat) dom size time K where
  prog := by
    have h : Computes A .bool (fun x => decide (F x < 0)) dom size time :=
      op computes_isNeg hF.prog (fun _ _ => trivial) (K + 1) (fun _ hx => hF.size_le hx)
        fun _ _ => Nat.zero_le _
    refine sub (cond h (slow (TreeFast.natConst 0))
      (sub hF.natAbs.prog (fun _ h => h.1) fun _ _ => rfl)) (fun _ h => h) fun x _ => ?_
    split_ifs with h1 <;> simp only [decide_eq_true_eq] at h1 <;> omega
  le x hx := (by omega : (F x).toNat ≤ (F x).natAbs).trans (hF.le x hx)

/-- The word that stores the integer. -/
theorem encode (hF : IntNum A F dom size time K) :
    Num A (fun x => Signed.encode (F x)) dom size time (K + 2) where
  prog := fast (B := .int) (C := .nat) (dom' := fun _ => True)
    (Computes.rewire _ id fun _ _ _ _ h => h) hF.prog fun _ _ => trivial
  le x hx := by
    have h1 : Signed.encode (F x) ≤ 2 * (F x).natAbs + 1 := by
      unfold Signed.encode
      split_ifs <;> omega
    have h2 := (two_bounds (hF.le x hx) (hF.le x hx)).2
    have h3 := hF.le x hx
    have h4 : 2 ^ (K * (size x + 1) + 2) ≤ 2 ^ ((K + 2) * (size x + 1)) := two_pow_mono (by
      have : (K + 2) * (size x + 1) = K * (size x + 1) + 2 * (size x + 1) := by ring
      omega)
    have h5 : 1 ≤ 2 ^ (K * (size x + 1)) := Nat.one_le_two_pow
    rw [pow_add] at h4
    omega

end IntNum

/-! ## Search trees -/

/-- The operations of a search tree that the preparation uses. -/
structure Ops (W : Layout V) (D : Layout (List (ℕ × V))) : Prop where
  empty : Computes .unit D (fun _ => []) (fun _ => True) (fun _ => 0) (fun _ => 0)
  find : Computes (D.prod .nat) W.option (fun x => keyedFind x.1 x.2) (fun x => IsKeyed x.1)
    (fun x => keyBits x.1) (fun x => keyBits x.1)
  insert : Computes (D.prod (.prod .nat W)) D (fun x => keyedInsert x.1 x.2.1 x.2.2)
    (fun x => IsKeyed x.1) (fun x => keyBits x.1) (fun x => keyBits x.1)
  list : Computes D (Layout.prod .nat W).list (fun l => l) IsKeyed keyBits List.length

theorem exists_ops (W : Layout V) : ∃ D : Layout (List (ℕ × V)), Ops W D := by
  obtain ⟨D, h1, h2, h3, -, -, h6⟩ := exists_searchTree W
  exact ⟨D, h1, h2, h3, h6⟩

namespace Ops

variable {W : Layout V} {D : Layout (List (ℕ × V))} {l : X → List (ℕ × V)} {k : X → ℕ} {v : X → V}

theorem nil (o : Ops W D) : TreeFast A D (fun _ => []) dom size :=
  TreeFast.comp (B := .unit) (F := fun _ => ()) (dom' := fun _ => True)
    (fun _ => o.empty.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => Nat.zero_le _)
      fun _ _ => Nat.zero_le _)
    (Computes.const () (fun i => i.elim0) (fun _ => trivial) _ _) fun _ _ => trivial

theorem get (o : Ops W D) (hl : Computes A D l dom size time) (hk : Computes A .nat k dom size time)
    (h1 : ∀ x, dom x → IsKeyed (l x)) (h2 : ∀ x, dom x → keyBits (l x) ≤ time x)
    (h3 : ∀ x, dom x → time x ≤ size x) :
    Computes A W.option (fun x => keyedFind (l x) (k x)) dom size time :=
  op (F := fun x => (l x, k x)) o.find (pr hl hk) h1 1
    (fun x hx => by have := h2 x hx; have := h3 x hx; dsimp only; omega)
    fun x hx => by have := h2 x hx; dsimp only; omega

theorem set (o : Ops W D) (hl : Computes A D l dom size time) (hk : Computes A .nat k dom size time)
    (hv : Computes A W v dom size time)
    (h1 : ∀ x, dom x → IsKeyed (l x)) (h2 : ∀ x, dom x → keyBits (l x) ≤ time x)
    (h3 : ∀ x, dom x → time x ≤ size x) :
    Computes A D (fun x => keyedInsert (l x) (k x) (v x)) dom size time :=
  op (F := fun x => (l x, k x, v x)) o.insert (pr hl (pr hk hv)) h1 1
    (fun x hx => by have := h2 x hx; have := h3 x hx; dsimp only; omega)
    fun x hx => by have := h2 x hx; dsimp only; omega

end Ops

end PrepareProgram

end MinCostFlowRandomizedNearLinear
