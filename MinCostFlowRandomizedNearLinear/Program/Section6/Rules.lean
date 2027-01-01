module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Fast

/-!
# Lemma 5.6(b): rules for formulas with hidden constants

The program of Algorithm 4 evaluates many short formulas on numbers with `O(h)` bits. The rules of this file
build such formulas from their parts. `PN`, `PE`, `PI` and `PB` say that a formula with values in the natural
numbers, the small natural numbers (exponents), the integers and the truth values can be computed in `O(sz)`
word operations, and they hide the constants. `PN` and `PI` also say that the values have `O(sz)` bits, and
`PE` says that the values are `O(sz)`. So the rules need no side conditions.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization

variable {X Y Z V : Type*} {A : Layout X} {B : Layout Y} {C : Layout Z}

/-! ## General rules -/

section General

variable {dom : X → Prop} {sz tm : X → ℕ}

/-- One function after another, with the bounds of the first one up to a constant factor. -/
theorem comp' {F : X → Y} {G : Y → Z} {dom' : Y → Prop} {sz' tm' : Y → ℕ}
    (hG : Computes B C G dom' sz' tm') (hF : Computes A B F dom sz tm) (K : ℕ)
    (h : ∀ x, dom x → dom' (F x) ∧ sz' (F x) ≤ K * (sz x + 1) ∧ tm' (F x) ≤ K * (tm x + 1)) :
    Computes A C (fun x => G (F x)) dom sz tm := by
  have h1 : ∀ a : ℕ, a ≤ (K + 1) * (a + 1) := fun a =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
  have h2 : Computes A B F dom (fun x => (K + 1) * (sz x + 1)) tm :=
    hF.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun x _ => by have := h1 (sz x); omega)
      fun x _ => by omega
  refine (Computes.comp hG h2 (fun x hx => (h x hx).1) fun x hx => (h x hx).2.1.trans
    (Nat.mul_le_mul_right _ (Nat.le_succ K))).weaken (K + 1) (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => le_rfl) fun x hx => ?_
  have := (h x hx).2.2
  rw [Nat.add_mul]
  omega

theorem pair' {F : X → Y} {G : X → Z} (hF : Computes A B F dom sz tm)
    (hG : Computes A C G dom sz tm) : Computes A (B.prod C) (fun x => (F x, G x)) dom sz tm :=
  (Computes.pair hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- Compute `F` first, and use its result in `G`. -/
theorem let' {F : X → Y} {G : X × Y → Z} (hF : Computes A B F dom sz tm)
    (hG : Computes (A.prod B) C G (fun p => dom p.1 ∧ p.2 = F p.1) (fun p => sz p.1)
      fun p => tm p.1) : Computes A C (fun x => G (x, F x)) dom sz tm :=
  (Computes.bind hF hG fun _ hx => ⟨hx, rfl⟩).weaken 2 (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => by omega) fun _ _ => by dsimp only; omega

theorem ite' {c : X → Bool} {F G : X → Y} (hc : Computes A Layout.bool c dom sz tm)
    (hF : Computes A B F (fun x => dom x ∧ c x = true) sz tm)
    (hG : Computes A B G (fun x => dom x ∧ c x = false) sz tm) :
    Computes A B (fun x => if c x then F x else G x) dom sz tm :=
  (Computes.ite hc hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- Fewer inputs. -/
theorem sub' {F : X → Y} {dom' : X → Prop} (h : Computes A B F dom sz tm)
    (hd : ∀ x, dom' x → dom x) : Computes A B F dom' sz tm :=
  h.weaken 1 hd (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

/-- The same function in another form. -/
theorem congr' {F F' : X → Y} (h : Computes A B F dom sz tm) (hF : ∀ x, dom x → F' x = F x) :
    Computes A B F' dom sz tm :=
  h.weaken 1 (fun _ h => h) hF (fun _ _ => by omega) fun _ _ => by omega

/-- More time. -/
theorem slow' {F : X → Y} {tm' : X → ℕ} (h : Computes A B F dom sz tm) (K : ℕ)
    (ht : ∀ x, dom x → tm x ≤ K * (tm' x + 1)) : Computes A B F dom sz tm' :=
  h.weaken (K + 1) (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)))
    fun x hx => (ht x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

theorem zero' {F : X → Y} (h : Computes A B F dom sz fun _ => 0) : Computes A B F dom sz tm :=
  slow' h 0 fun _ _ => Nat.zero_le _

theorem id' : Computes A A (fun x => x) dom sz tm :=
  zero' (Computes.rewire sz _root_.id fun _ _ _ _ h => h)

theorem fst' {F : X → Y × Z} (hF : Computes A (B.prod C) F dom sz tm) :
    Computes A B (fun x => (F x).1) dom sz tm :=
  comp' (B := B.prod C) (C := B) (G := Prod.fst) (dom' := fun _ => True) (sz' := fun _ => 0)
    (tm' := fun _ => 0)
    (Computes.rewire _ (fun i => Fin.castAdd C.words i) fun _ _ _ _ h => And.left h) hF 0
    fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩

theorem snd' {F : X → Y × Z} (hF : Computes A (B.prod C) F dom sz tm) :
    Computes A C (fun x => (F x).2) dom sz tm :=
  comp' (B := B.prod C) (C := C) (G := Prod.snd) (dom' := fun _ => True) (sz' := fun _ => 0)
    (tm' := fun _ => 0)
    (Computes.rewire _ (fun i => Fin.natAdd B.words i) fun _ _ _ _ h => And.right h) hF 0
    fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩

/-- A function of the first input only. -/
theorem lift' {F : X → Z} {dom' : X × Y → Prop} (hF : Computes A C F dom sz tm)
    (h : ∀ p, dom' p → dom p.1) :
    Computes (A.prod B) C (fun p => F p.1) dom' (fun p => sz p.1) fun p => tm p.1 :=
  (Computes.comp hF (Computes.rewire (A := A.prod B) (B := A) (F := Prod.fst) (dom := dom')
      (fun p => sz p.1) (fun i => Fin.castAdd B.words i) fun _ _ _ _ h => And.left h) h
    fun _ _ => le_rfl).weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- An empty list. -/
theorem nil' : Computes A B.list (fun _ => []) dom sz tm :=
  zero' (Computes.const (B := B.list) [] (fun _ => 0)
    (fun _ => ⟨rfl, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩) dom sz)

/-- No object. -/
theorem none' : Computes A B.option (fun _ => none) dom sz tm :=
  zero' (Computes.const (B := B.option) none (fun _ => 0)
    (fun _ => ⟨rfl, fun _ h => by cases h⟩) dom sz)

/-- An object, as an optional object. -/
theorem some' {F : X → Y} (hF : Computes A B F dom sz tm) :
    Computes A B.option (fun x => some (F x)) dom sz tm := by
  have h1 : Computes A Layout.nat (fun _ => 1) dom sz tm :=
    zero' (Computes.const (B := .nat) 1 (fun _ => 1) (fun _ => rfl) dom sz)
  refine comp' (B := B.prod .nat) (C := B.option) (G := fun p => some p.1) (dom' := fun p => p.2 = 1)
    (sz' := fun _ => 0) (tm' := fun _ => 0) (Computes.rewire _ (fun i => i) ?_) (pair' hF h1) 0
    fun _ _ => ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  rintro ⟨y, n⟩ v s hn ⟨h2, h3⟩
  dsimp only at hn h2 h3
  subst hn
  refine ⟨h3, fun y' hy' => ?_⟩
  cases hy'
  exact h2

/-- Whether there is an object. -/
theorem isSome' {F : X → Option Y} (hF : Computes A B.option F dom sz tm) :
    Computes A .bool (fun x => (F x).isSome) dom sz tm := by
  refine comp' (B := B.option) (C := .bool) (G := Option.isSome) (dom' := fun _ => True)
    (sz' := fun _ => 0) (tm' := fun _ => 0) (Computes.rewire _ (fun _ => Fin.last B.words) ?_) hF 0
    fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
  rintro o v s - ⟨h, -⟩
  change v (Fin.last B.words) = _
  rw [h]
  cases o <;> rfl

/-- The object, if there is one. -/
theorem getD' {F : X → Option Y} (y₀ : Y) (hF : Computes A B.option F dom sz tm)
    (h : ∀ x, dom x → (F x).isSome = true) : Computes A B (fun x => (F x).getD y₀) dom sz tm := by
  refine comp' (B := B.option) (C := B) (G := fun o => o.getD y₀) (dom' := fun o => o.isSome = true)
    (sz' := fun _ => 0) (tm' := fun _ => 0) (Computes.rewire _ (fun i => i.castSucc) ?_) hF 0
    fun x hx => ⟨h x hx, Nat.zero_le _, Nat.zero_le _⟩
  rintro o v s ho ⟨-, h⟩
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 ho
  exact h y rfl

/-- A case distinction on an optional object. -/
theorem match' {F : X → Option Y} {G : X × Y → Z} {G₀ : X → Z} (hF : Computes A B.option F dom sz tm)
    (hG : Computes (A.prod B) C G (fun p => dom p.1 ∧ F p.1 = some p.2) (fun p => sz p.1)
      fun p => tm p.1) (hG₀ : Computes A C G₀ dom sz tm) :
    Computes A C (fun x => (F x).elim (G₀ x) fun y => G (x, y)) dom sz tm := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · refine congr' hG₀ fun x _ => ?_
    cases h : F x with
    | none => rfl
    | some y => exact isEmptyElim y
  · have h1 : Computes A B (fun x => (F x).getD y₀) (fun x => dom x ∧ (F x).isSome = true) sz tm :=
      getD' y₀ (sub' hF fun _ h => h.1) fun _ h => h.2
    refine congr' (ite' (isSome' hF) (let' h1 (sub' hG ?_)) (sub' hG₀ fun _ h => h.1)) fun x _ => ?_
    · rintro ⟨x, y⟩ ⟨⟨hx, hs⟩, h⟩
      dsimp only at hx hs h ⊢
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hs
      rw [h, hy']
      exact ⟨hx, rfl⟩
    · cases h : F x <;> rfl

/-- An entry of a list, if it exists. -/
theorem getElem?' {F : X → List Y} {G : X → ℕ} (hF : Computes A B.list F dom sz tm)
    (hG : Computes A .nat G dom sz tm) : Computes A B.option (fun x => (F x)[G x]?) dom sz tm := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · refine congr' none' fun x _ => ?_
    cases h : (F x)[G x]? with
    | none => rfl
    | some y => exact isEmptyElim y
  · have hlen : Computes A .nat (fun x => (F x).length) dom sz tm :=
      comp' (Computes.length B fun _ => 0) hF 0 fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
    have hlt : Computes A .bool (fun x => decide (G x < (F x).length)) dom sz tm :=
      comp' (treeFast_lt fun _ => 0) (pair' hG hlen) 0
        fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
    have hget : Computes A B (fun x => (F x)[G x]?.getD y₀)
        (fun x => dom x ∧ decide (G x < (F x).length) = true) sz tm :=
      comp' (Computes.get B y₀ fun _ => 0) (sub' (pair' hF hG) fun _ h => h.1) 0
        fun x hx => ⟨of_decide_eq_true hx.2, Nat.zero_le _, Nat.zero_le _⟩
    refine congr' (ite' hlt (some' hget) none') fun x _ => ?_
    by_cases h : G x < (F x).length <;> simp [h]

theorem length' {F : X → List Y} (hF : Computes A B.list F dom sz tm) :
    Computes A .nat (fun x => (F x).length) dom sz tm :=
  comp' (Computes.length B fun _ => 0) hF 0 fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩

end General

/-! ## Formulas -/

section Formulas

variable (A) in
/-- `F` is a formula for natural numbers with `O(sz)` bits. -/
def PN (F : X → ℕ) (dom : X → Prop) (sz : X → ℕ) : Prop :=
  Computes A .nat F dom sz sz ∧ ∃ K : ℕ, ∀ x, dom x → F x < 2 ^ (K * (sz x + 1))

variable (A) in
/-- `F` is a formula for natural numbers that are `O(sz)`. -/
def PE (F : X → ℕ) (dom : X → Prop) (sz : X → ℕ) : Prop :=
  Computes A .nat F dom sz sz ∧ ∃ K : ℕ, ∀ x, dom x → F x ≤ K * (sz x + 1)

variable (A) in
/-- `F` is a formula for integers with `O(sz)` bits. -/
def PI (F : X → ℤ) (dom : X → Prop) (sz : X → ℕ) : Prop :=
  Computes A .int F dom sz sz ∧ ∃ K : ℕ, ∀ x, dom x → (F x).natAbs < 2 ^ (K * (sz x + 1))

variable (A) in
/-- `F` is a formula for truth values. -/
def PB (F : X → Bool) (dom : X → Prop) (sz : X → ℕ) : Prop :=
  Computes A .bool F dom sz sz

variable {dom : X → Prop} {sz : X → ℕ}

theorem size_le {a n : ℕ} (h : a < 2 ^ n) : Nat.size a ≤ n := Nat.size_le.2 h

theorem PE.pn {F : X → ℕ} (h : PE A F dom sz) : PN A F dom sz := by
  obtain ⟨h1, K, h2⟩ := h
  exact ⟨h1, K, fun x hx => (h2 x hx).trans_lt Nat.lt_two_pow_self⟩

theorem PE.const (n : ℕ) : PE A (fun _ => n) dom sz :=
  ⟨zero' (Computes.const (B := .nat) n (fun _ => n) (fun _ => rfl) dom sz), n, fun _ _ =>
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

theorem PE.of_le {F : X → ℕ} (h : Computes A .nat F dom sz sz) (hF : ∀ x, dom x → F x ≤ sz x) :
    PE A F dom sz :=
  ⟨h, 1, fun x hx => by have := hF x hx; omega⟩

theorem PE.add {F G : X → ℕ} (hF : PE A F dom sz) (hG : PE A G dom sz) :
    PE A (fun x => F x + G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_add (pair' h1 h3) (K + K') fun x hx => ⟨trivial, ?_, Nat.zero_le _⟩,
    K + K', fun x hx => ?_⟩
  · have := h2 x hx
    have := h4 x hx
    have := Arith.size_le_self (F x)
    have := Arith.size_le_self (G x)
    simp only [bits₂, Nat.add_mul]
    omega
  · have := h2 x hx
    have := h4 x hx
    rw [Nat.add_mul]
    dsimp only
    omega

theorem PE.sub {F G : X → ℕ} (hF : PE A F dom sz) (hG : PE A G dom sz) :
    PE A (fun x => F x - G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_sub (pair' h1 h3) (K + K') fun x hx => ⟨trivial, ?_, Nat.zero_le _⟩,
    K, fun x hx => (Nat.sub_le _ _).trans (h2 x hx)⟩
  have := h2 x hx
  have := h4 x hx
  have := Arith.size_le_self (F x)
  have := Arith.size_le_self (G x)
  simp only [bits₂, Nat.add_mul]
  omega

/-- A constant multiple. -/
theorem PE.cmul (n : ℕ) {F : X → ℕ} (hF : PE A F dom sz) : PE A (fun x => n * F x) dom sz := by
  induction n with
  | zero => simpa using PE.const (A := A) (dom := dom) (sz := sz) 0
  | succ n ih => simpa [Nat.succ_mul] using ih.add hF

theorem PN.const (n : ℕ) : PN A (fun _ => n) dom sz := (PE.const n).pn

theorem PN.add {F G : X → ℕ} (hF : PN A F dom sz) (hG : PN A G dom sz) :
    PN A (fun x => F x + G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_add (pair' h1 h3) (K + K') fun x hx => ⟨trivial, ?_, Nat.zero_le _⟩,
    K + K' + 1, fun x hx => ?_⟩
  · have := size_le (h2 x hx)
    have := size_le (h4 x hx)
    simp only [bits₂, Nat.add_mul]
    omega
  · have a1 := h2 x hx
    have a2 := h4 x hx
    have a3 : 2 ^ (K * (sz x + 1)) ≤ 2 ^ ((K + K') * (sz x + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have a4 : 2 ^ (K' * (sz x + 1)) ≤ 2 ^ ((K + K') * (sz x + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have a5 : 2 ^ ((K + K') * (sz x + 1) + 1) ≤ 2 ^ ((K + K' + 1) * (sz x + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_mul (K + K') 1]; omega)
    rw [pow_succ] at a5
    dsimp only
    omega

theorem PN.sub {F G : X → ℕ} (hF : PN A F dom sz) (hG : PN A G dom sz) :
    PN A (fun x => F x - G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_sub (pair' h1 h3) (K + K') fun x hx => ⟨trivial, ?_, Nat.zero_le _⟩,
    K, fun x hx => (Nat.sub_le _ _).trans_lt (h2 x hx)⟩
  have := size_le (h2 x hx)
  have := size_le (h4 x hx)
  simp only [bits₂, Nat.add_mul]
  omega

theorem mul_bound {a b K K' s : ℕ} (ha : a < 2 ^ (K * s)) (hb : b < 2 ^ (K' * s)) :
    a * b < 2 ^ ((K + K') * s) := by
  rw [Nat.add_mul, pow_add]
  exact Nat.mul_lt_mul'' ha hb

theorem PN.mul {F G : X → ℕ} (hF : PN A F dom sz) (hG : PN A G dom sz) :
    PN A (fun x => F x * G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_mul (pair' h1 h3) (K + K') fun x hx => ⟨trivial, ?_, ?_⟩,
    K + K', fun x hx => mul_bound (h2 x hx) (h4 x hx)⟩
  · have := size_le (h2 x hx)
    have := size_le (h4 x hx)
    simp only [bits₂, Nat.add_mul]
    omega
  · have := size_le (h4 x hx)
    simp only [Nat.add_mul]
    omega

/-- A shift to the left. -/
theorem PN.shl {F G : X → ℕ} (hF : PN A F dom sz) (hG : PE A G dom sz) :
    PN A (fun x => F x * 2 ^ G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_shiftLeft (pair' h1 h3) (K + K') fun x hx => ⟨trivial, ?_, Nat.zero_le _⟩,
    K + K', fun x hx => ?_⟩
  · have := size_le (h2 x hx)
    have := h4 x hx
    simp only [Nat.add_mul]
    omega
  · rw [Nat.add_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (h2 x hx) (Nat.pow_le_pow_right (by norm_num) (h4 x hx))
      (Nat.two_pow_pos _)

theorem PN.pow {G : X → ℕ} (hG : PE A G dom sz) : PN A (fun x => 2 ^ G x) dom sz := by
  simpa using (PN.const (A := A) (dom := dom) (sz := sz) 1).shl hG

/-- A shift to the right. -/
theorem PN.shr {F G : X → ℕ} (hF : PN A F dom sz) (hG : PE A G dom sz) :
    PN A (fun x => F x / 2 ^ G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_shiftRight (pair' h1 h3) (K + K') fun x hx => ⟨trivial, ?_, Nat.zero_le _⟩,
    K, fun x hx => (Nat.div_le_self _ _).trans_lt (h2 x hx)⟩
  have := size_le (h2 x hx)
  have := h4 x hx
  have := Arith.size_le_self (G x)
  simp only [bits₂, Nat.add_mul]
  omega

theorem PN.congr {F F' : X → ℕ} (hF : PN A F dom sz) (h : ∀ x, F' x = F x) : PN A F' dom sz := by
  rwa [show F' = F from funext h]

theorem PI.congr {F F' : X → ℤ} (hF : PI A F dom sz) (h : ∀ x, F' x = F x) : PI A F' dom sz := by
  rwa [show F' = F from funext h]

/-- The remainder for a power of two. -/
theorem PN.modPow {F G : X → ℕ} (hF : PN A F dom sz) (hG : PE A G dom sz) :
    PN A (fun x => F x % 2 ^ G x) dom sz :=
  (hF.sub ((hF.shr hG).shl hG)).congr fun x => by
    have := Nat.div_add_mod (F x) (2 ^ G x)
    rw [Nat.mul_comm] at this
    omega

theorem PB.lt {F G : X → ℕ} (hF : PN A F dom sz) (hG : PN A G dom sz) :
    PB A (fun x => decide (F x < G x)) dom sz :=
  comp' (treeFast_lt fun _ => 0) (pair' hF.1 hG.1) 0
    fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩

theorem PB.const (b : Bool) : PB A (fun _ => b) dom sz :=
  zero' (Computes.const (B := .bool) b (fun _ => b.toNat) (fun _ => rfl) dom sz)

theorem PB.congr {F F' : X → Bool} (hF : PB A F dom sz) (h : ∀ x, F' x = F x) : PB A F' dom sz := by
  rwa [show F' = F from funext h]

theorem PB.sub {F : X → Bool} {dom' : X → Prop} (hF : PB A F dom sz) (h : ∀ x, dom' x → dom x) :
    PB A F dom' sz := sub' hF h

theorem PB.and {F G : X → Bool} (hF : PB A F dom sz) (hG : PB A G dom sz) :
    PB A (fun x => F x && G x) dom sz :=
  congr' (ite' hF (hG.sub fun _ h => h.1) (PB.const false)) fun x _ => by cases F x <;> rfl

theorem PB.not {F : X → Bool} (hF : PB A F dom sz) : PB A (fun x => !F x) dom sz :=
  congr' (ite' hF (PB.const false) (PB.const true)) fun x _ => by cases F x <;> rfl

theorem PB.le {F G : X → ℕ} (hF : PN A F dom sz) (hG : PN A G dom sz) :
    PB A (fun x => decide (F x ≤ G x)) dom sz :=
  (PB.lt hG hF).not.congr fun x => by
    by_cases h : F x ≤ G x
    · simp only [h, not_lt.2 h, decide_true, decide_false, Bool.not_false]
    · simp only [h, not_le.1 h, decide_true, decide_false, Bool.not_true]

theorem PN.sub_dom {F : X → ℕ} {dom' : X → Prop} (hF : PN A F dom sz) (h : ∀ x, dom' x → dom x) :
    PN A F dom' sz :=
  ⟨sub' hF.1 h, hF.2.imp fun _ hK x hx => hK x (h x hx)⟩

theorem PI.sub_dom {F : X → ℤ} {dom' : X → Prop} (hF : PI A F dom sz) (h : ∀ x, dom' x → dom x) :
    PI A F dom' sz :=
  ⟨sub' hF.1 h, hF.2.imp fun _ hK x hx => hK x (h x hx)⟩

theorem pow_mono_left {K K' s : ℕ} : 2 ^ (K * s) ≤ 2 ^ ((K + K') * s) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))

theorem pow_mono_right {K K' s : ℕ} : 2 ^ (K' * s) ≤ 2 ^ ((K + K') * s) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))

theorem PN.ite {c : X → Bool} {F G : X → ℕ} (hc : PB A c dom sz)
    (hF : PN A F (fun x => dom x ∧ c x = true) sz) (hG : PN A G (fun x => dom x ∧ c x = false) sz) :
    PN A (fun x => if c x then F x else G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨ite' hc h1 h3, K + K', fun x hx => ?_⟩
  dsimp only
  split_ifs with h
  · exact (h2 x ⟨hx, h⟩).trans_le pow_mono_left
  · exact (h4 x ⟨hx, by simpa using h⟩).trans_le pow_mono_right

theorem PI.ite {c : X → Bool} {F G : X → ℤ} (hc : PB A c dom sz)
    (hF : PI A F (fun x => dom x ∧ c x = true) sz) (hG : PI A G (fun x => dom x ∧ c x = false) sz) :
    PI A (fun x => if c x then F x else G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨ite' hc h1 h3, K + K', fun x hx => ?_⟩
  dsimp only
  split_ifs with h
  · exact (h2 x ⟨hx, h⟩).trans_le pow_mono_left
  · exact (h4 x ⟨hx, by simpa using h⟩).trans_le pow_mono_right

/-- A branch in which both sides are formulas everywhere. -/
theorem PN.ite₀ {c : X → Bool} {F G : X → ℕ} (hc : PB A c dom sz) (hF : PN A F dom sz)
    (hG : PN A G dom sz) : PN A (fun x => if c x then F x else G x) dom sz :=
  .ite hc (hF.sub_dom fun _ h => h.1) (hG.sub_dom fun _ h => h.1)

theorem PI.ite₀ {c : X → Bool} {F G : X → ℤ} (hc : PB A c dom sz) (hF : PI A F dom sz)
    (hG : PI A G dom sz) : PI A (fun x => if c x then F x else G x) dom sz :=
  .ite hc (hF.sub_dom fun _ h => h.1) (hG.sub_dom fun _ h => h.1)

theorem PB.ite₀ {c : X → Bool} {F G : X → Bool} (hc : PB A c dom sz) (hF : PB A F dom sz)
    (hG : PB A G dom sz) : PB A (fun x => if c x then F x else G x) dom sz :=
  ite' hc (hF.sub fun _ h => h.1) (hG.sub fun _ h => h.1)

theorem PN.min {F G : X → ℕ} (hF : PN A F dom sz) (hG : PN A G dom sz) :
    PN A (fun x => min (F x) (G x)) dom sz :=
  (PN.ite₀ (PB.le hF hG) hF hG).congr fun x => by simp [min_def]

theorem PN.max {F G : X → ℕ} (hF : PN A F dom sz) (hG : PN A G dom sz) :
    PN A (fun x => max (F x) (G x)) dom sz :=
  (PN.ite₀ (PB.le hF hG) hG hF).congr fun x => by simp [max_def]

theorem PE.minLeft {F G : X → ℕ} (hF : PN A F dom sz) (hG : PE A G dom sz) :
    PE A (fun x => min (F x) (G x)) dom sz :=
  ⟨(hF.min hG.pn).1, hG.2.imp fun _ hK x hx => (min_le_right _ _).trans (hK x hx)⟩

/-- Division. The quotient by zero is zero. -/
theorem PN.div {F G : X → ℕ} (hF : PN A F dom sz) (hG : PN A G dom sz) :
    PN A (fun x => F x / G x) dom sz := by
  have h0 : PN A (fun x => F x / G x) (fun x => dom x ∧ decide (0 < G x) = true) sz := by
    obtain ⟨h1, K, h2⟩ := hF
    obtain ⟨h3, K', h4⟩ := hG
    refine ⟨fst' (comp' computes_divMod (sub' (pair' h1 h3) fun _ h => h.1) (K + K')
      fun x hx => ⟨of_decide_eq_true hx.2, ?_, ?_⟩), K, fun x hx =>
        (Nat.div_le_self _ _).trans_lt (h2 x hx.1)⟩
    · have := size_le (h2 x hx.1)
      have := size_le (h4 x hx.1)
      simp only [bits₂, Nat.add_mul]
      omega
    · have := size_le (h2 x hx.1)
      simp only [Nat.add_mul]
      omega
  refine (PN.ite (PB.lt (.const 0) hG) h0 (.const 0)).congr fun x => ?_
  by_cases h : 0 < G x
  · simp [h]
  · simp [Nat.eq_zero_of_not_pos h]

/-- The number of binary digits. -/
theorem PE.size {F : X → ℕ} (hF : PN A F dom sz) : PE A (fun x => Nat.size (F x)) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  exact ⟨comp' computes_size h1 K fun x hx => ⟨trivial, size_le (h2 x hx), size_le (h2 x hx)⟩, K,
    fun x hx => size_le (h2 x hx)⟩

/-- Half of a small number. -/
theorem PE.half {F : X → ℕ} (hF : PE A F dom sz) : PE A (fun x => F x / 2) dom sz :=
  ⟨by simpa using (hF.pn.shr (PE.const 1)).1, hF.2.imp fun _ hK x hx =>
    (Nat.div_le_self _ _).trans (hK x hx)⟩

/-! ### Integers -/

theorem PI.ofNat {F : X → ℕ} (hF : PN A F dom sz) : PI A (fun x => (F x : ℤ)) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  exact ⟨comp' computes_ofNat h1 K fun x hx => ⟨trivial, size_le (h2 x hx), Nat.zero_le _⟩, K,
    fun x hx => by simpa using h2 x hx⟩

theorem PI.zero : PI A (fun _ => 0) dom sz := by
  simpa using PI.ofNat (PN.const (A := A) (dom := dom) (sz := sz) 0)

theorem PN.natAbs {F : X → ℤ} (hF : PI A F dom sz) : PN A (fun x => (F x).natAbs) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  exact ⟨comp' computes_natAbs h1 K fun x hx => ⟨trivial, size_le (h2 x hx), Nat.zero_le _⟩, K, h2⟩

theorem PB.isNeg {F : X → ℤ} (hF : PI A F dom sz) : PB A (fun x => decide (F x < 0)) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  exact comp' computes_isNeg h1 K fun x hx => ⟨trivial, size_le (h2 x hx), Nat.zero_le _⟩

theorem PI.neg {F : X → ℤ} (hF : PI A F dom sz) : PI A (fun x => -F x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  exact ⟨comp' computes_neg h1 K fun x hx => ⟨trivial, size_le (h2 x hx), Nat.zero_le _⟩, K,
    fun x hx => by simpa using h2 x hx⟩

theorem PI.add {F G : X → ℤ} (hF : PI A F dom sz) (hG : PI A G dom sz) :
    PI A (fun x => F x + G x) dom sz := by
  have hs := (PN.natAbs hF).add (PN.natAbs hG)
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_int_add (pair' h1 h3) (K + K') fun x hx => ⟨trivial, ?_, Nat.zero_le _⟩,
    hs.2.imp fun _ hK x hx => (Int.natAbs_add_le _ _).trans_lt (hK x hx)⟩
  have := size_le (h2 x hx)
  have := size_le (h4 x hx)
  simp only [intBits₂, Nat.add_mul]
  omega

theorem PI.sub {F G : X → ℤ} (hF : PI A F dom sz) (hG : PI A G dom sz) :
    PI A (fun x => F x - G x) dom sz :=
  (hF.add hG.neg).congr fun _ => sub_eq_add_neg _ _

theorem PI.mul {F G : X → ℤ} (hF : PI A F dom sz) (hG : PI A G dom sz) :
    PI A (fun x => F x * G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_int_mul (pair' h1 h3) (K + K') fun x hx => ⟨trivial, ?_, ?_⟩,
    K + K', fun x hx => by rw [Int.natAbs_mul]; exact mul_bound (h2 x hx) (h4 x hx)⟩
  · have := size_le (h2 x hx)
    have := size_le (h4 x hx)
    simp only [intBits₂, Nat.add_mul]
    omega
  · have := size_le (h4 x hx)
    simp only [Nat.add_mul]
    omega

theorem PI.shl {F : X → ℤ} {G : X → ℕ} (hF : PI A F dom sz) (hG : PE A G dom sz) :
    PI A (fun x => F x * 2 ^ G x) dom sz :=
  (hF.mul (PI.ofNat (PN.pow hG))).congr fun x => by push_cast; rfl

theorem PI.shr {F : X → ℤ} {G : X → ℕ} (hF : PI A F dom sz) (hG : PE A G dom sz) :
    PI A (fun x => F x / 2 ^ G x) dom sz := by
  obtain ⟨h1, K, h2⟩ := hF
  obtain ⟨h3, K', h4⟩ := hG
  refine ⟨comp' computes_int_shiftRight (pair' h1 h3) (K + K')
    fun x hx => ⟨trivial, ?_, Nat.zero_le _⟩, K + 1, fun x hx => ?_⟩
  · have := size_le (h2 x hx)
    have := h4 x hx
    simp only [Nat.add_mul]
    omega
  · have h5 : (F x / 2 ^ G x).natAbs ≤ (F x).natAbs := by
      have := Int.natAbs_ediv_le_natAbs (F x) (2 ^ G x)
      exact this
    exact (h5.trans_lt (h2 x hx)).trans_le pow_mono_left

theorem PB.ilt {F G : X → ℤ} (hF : PI A F dom sz) (hG : PI A G dom sz) :
    PB A (fun x => decide (F x < G x)) dom sz :=
  (PB.isNeg (hF.sub hG)).congr fun x => by simp

/-! ### Cutting off numbers with too many bits -/

/-- `z` if it has at most `k` binary digits, and zero otherwise. -/
def cut (k : ℕ) (z : ℤ) : ℤ := if z.natAbs < 2 ^ k then z else 0

/-- `n` if it has at most `k` binary digits, and zero otherwise. -/
def cutN (k n : ℕ) : ℕ := if n < 2 ^ k then n else 0

theorem cut_eq {k : ℕ} {z : ℤ} (h : z.natAbs < 2 ^ k) : cut k z = z := ite_eq_left h

theorem cutN_eq {k n : ℕ} (h : n < 2 ^ k) : cutN k n = n := ite_eq_left h

theorem natAbs_cut_lt (k : ℕ) (z : ℤ) : (cut k z).natAbs < 2 ^ k := by
  unfold cut
  split_ifs with h
  · exact h
  · simp

theorem cutN_lt (k n : ℕ) : cutN k n < 2 ^ k := by
  unfold cutN
  split_ifs with h
  · exact h
  · simp

/-- Any word can be cut off. -/
theorem computes_cutN : Computes (.prod .nat .nat) .nat (fun x : ℕ × ℕ => cutN x.1 x.2) (fun _ => True)
    (fun x => x.1) (fun _ => 0) := by
  have h1 : Computes .nat .nat (fun k => 2 ^ k) (fun _ => True) (fun k => k) fun _ => 0 := by
    have := Computes.comp (F := fun k : ℕ => (1, k)) (size := fun k => 1 + k) computes_shiftLeft
      (Computes.pair (Computes.const (B := .nat) 1 (fun _ => 1) (fun _ => rfl) (fun _ => True) _)
        (Computes.rewire (A := .nat) (B := .nat) (F := fun x => x) _ _root_.id fun _ _ _ _ h => h))
      (fun _ _ => trivial) fun k _ => by simp
    exact this.weaken 1 (fun _ h => h) (fun _ _ => by simp) (fun _ _ => by omega) fun _ _ => by simp
  have h2 : Computes (Layout.nat.prod .nat) .nat (fun x : ℕ × ℕ => 2 ^ x.1) (fun _ => True)
      (fun x => x.1) fun _ => 0 := lift' h1 fun _ _ => trivial
  have h3 : Computes (Layout.nat.prod .nat) .nat (fun x : ℕ × ℕ => x.2) (fun _ => True)
      (fun x => x.1) fun _ => 0 := snd' id'
  exact congr' (ite' (comp' (treeFast_lt fun _ => 0) (pair' h3 h2) 0
    fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩) (sub' h3 fun _ h => h.1)
    (Computes.const 0 (fun _ => 0) (fun _ => rfl) _ _)) fun x _ => by simp [cutN]

theorem computes_cut : Computes (.prod .nat .int) .int (fun x : ℕ × ℤ => cut x.1 x.2) (fun _ => True)
    (fun x => x.1) (fun _ => 0) := by
  -- the word of `z` is less than `2 ^ (k + 1)` if and only if `z` has at most `k` digits
  have h1 : Computes (Layout.nat.prod .int) (Layout.nat.prod .nat)
      (fun x : ℕ × ℤ => (x.1, Signed.encode x.2)) (fun _ => True) (fun x => x.1) fun _ => 0 :=
    Computes.rewire _ _root_.id fun _ _ _ _ h => h
  have h2 : Computes (Layout.nat.prod .int) .nat (fun x : ℕ × ℤ => x.1 + 1) (fun _ => True)
      (fun x => x.1) fun _ => 0 :=
    comp' (F := fun x : ℕ × ℤ => (x.1, 1)) computes_add
      (pair' (fst' (F := fun x : ℕ × ℤ => (x.1, Signed.encode x.2)) h1) (Computes.const (B := .nat) 1 (fun _ => 1) (fun _ => rfl) _ _)) 2
      fun x _ => ⟨trivial, by
        have h2 := Arith.size_le_self x.1
        have h3 : Nat.size 1 = 1 := by simp
        change Nat.size x.1 + Nat.size 1 ≤ 2 * (x.1 + 1)
        omega, Nat.zero_le _⟩
  have h3 := comp' (F := fun x : ℕ × ℤ => (x.1 + 1, Signed.encode x.2)) computes_cutN
    (pair' h2 (snd' (F := fun x : ℕ × ℤ => (x.1, Signed.encode x.2)) h1)) 1 fun x _ => ⟨trivial, by dsimp only; omega, Nat.zero_le _⟩
  have h4 : Computes .nat .int Signed.decode (fun v => ∃ z : ℤ, v = Signed.encode z) (fun _ => 0)
      fun _ => 0 := by
    refine Computes.rewire _ _root_.id ?_
    rintro _ (v : Fin 1 → ℕ) s ⟨z, rfl⟩ hv
    change v 0 = Signed.encode (Signed.decode _)
    rw [Signed.decode_encode]
    exact hv
  refine congr' (comp' h4 h3 0 fun x _ => ⟨?_, Nat.zero_le _, Nat.zero_le _⟩) fun x _ => ?_
  · dsimp only
    unfold cutN
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, rfl⟩
  · have h4 : Signed.encode x.2 < 2 ^ (x.1 + 1) ↔ x.2.natAbs < 2 ^ x.1 := by
      unfold Signed.encode
      rw [pow_succ]
      split_ifs <;> omega
    dsimp only
    unfold cut cutN
    simp only [h4]
    split_ifs
    · rw [Signed.decode_encode]
    · rfl

/-- Any integer that is one word can be cut off. -/
theorem PI.cut {F : X → ℤ} {G : X → ℕ} (hG : PE A G dom sz) (hF : Computes A .int F dom sz sz) :
    PI A (fun x => cut (G x) (F x)) dom sz := by
  obtain ⟨h3, K, h4⟩ := hG
  exact ⟨comp' computes_cut (pair' h3 hF) K fun x hx => ⟨trivial, h4 x hx, Nat.zero_le _⟩, K,
    fun x hx => (natAbs_cut_lt _ _).trans_le (Nat.pow_le_pow_right (by norm_num) (h4 x hx))⟩

theorem PN.cut {F : X → ℕ} {G : X → ℕ} (hG : PE A G dom sz) (hF : Computes A .nat F dom sz sz) :
    PN A (fun x => cutN (G x) (F x)) dom sz := by
  obtain ⟨h3, K, h4⟩ := hG
  exact ⟨comp' computes_cutN (pair' h3 hF) K fun x hx => ⟨trivial, h4 x hx, Nat.zero_le _⟩, K,
    fun x hx => (cutN_lt _ _).trans_le (Nat.pow_le_pow_right (by norm_num) (h4 x hx))⟩

/-- The balanced remainder for a power of two. -/
theorem PI.bmod {F : X → ℤ} {G : X → ℕ} (hF : PI A F dom sz) (hG : PE A G dom sz) :
    PI A (fun x => (F x).bmod (2 ^ (G x + 1))) dom sz := by
  have hG1 := hG.add (PE.const 1)
  have h1 := hF.sub ((hF.shr hG1).shl hG1)
  refine (PI.ite₀ (PB.ilt h1 (PI.ofNat (PN.pow hG))) h1
    (h1.sub (PI.ofNat (PN.pow hG1)))).congr fun x => ?_
  have h2 : F x - F x / 2 ^ (G x + 1) * 2 ^ (G x + 1) = F x % ((2 ^ (G x + 1) : ℕ) : ℤ) := by
    push_cast
    rw [Int.emod_def, Int.mul_comm]
  have h3 : ((2 ^ (G x + 1) : ℕ) + 1 : ℤ) / 2 = ((2 ^ G x : ℕ) : ℤ) := by
    rw [pow_succ]
    push_cast
    omega
  simp only [h2, Int.bmod, h3, decide_eq_true_eq]

end Formulas

end CalcProgram

end MinCostFlowRandomizedNearLinear
