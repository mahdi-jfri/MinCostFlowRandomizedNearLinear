module

public import Mathlib.Data.List.GetD
public import MinCostFlowRandomizedNearLinear.Program.Arithmetic
public import MinCostFlowRandomizedNearLinear.Program.Rules

/-!
# Numbers with `O(ℓ)` bits

`Num` says that an integer is computed and has `O(h)` bits. It is closed under the operations of a pass
of Algorithm 5, so only the numbers that are kept from pass to pass need explicit bounds.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace BoxProgram

open Cslib.WordRAM

variable {X Y Z Γ : Type*}

/-! ### Rules in a more flexible form -/

/-- Composition, with bounds up to a constant factor. -/
theorem comp {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Y} {G : Y → Z}
    {dom : X → Prop} {dom' : Y → Prop} {h T : X → ℕ} {size' time' : Y → ℕ}
    (hG : Computes B C G dom' size' time') (hF : Computes A B F dom h T) (k : ℕ)
    (hdom : ∀ x, dom x → dom' (F x)) (hsize : ∀ x, dom x → size' (F x) ≤ k * (h x + 1))
    (htime : ∀ x, dom x → time' (F x) ≤ k * (T x + 1)) :
    Computes A C (fun x => G (F x)) dom h T := by
  have h1 : Computes A B F dom (fun x => (k + 1) * (h x + 1)) T :=
    hF.weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun x _ => by
        have : (k + 1) * (h x + 1) = k * (h x + 1) + (h x + 1) := by ring
        omega) (fun x _ => by omega)
  refine (hG.comp h1 hdom fun x hx => (hsize x hx).trans ?_).weaken (k + 1) (fun _ h => h)
    (fun _ _ => rfl) (fun x _ => le_rfl) (fun x hx => ?_)
  · exact Nat.mul_le_mul_right _ (Nat.le_succ k)
  · have := htime x hx
    have e : (k + 1) * (T x + 1) = k * (T x + 1) + (T x + 1) := by ring
    omega

/-- A larger time, and fewer inputs. -/
theorem mono {A : Layout X} {B : Layout Y} {F : X → Y} {dom dom' : X → Prop} {h T T' : X → ℕ}
    (hF : Computes A B F dom h T) (hd : ∀ x, dom' x → dom x) (k : ℕ)
    (hT : ∀ x, dom' x → T x ≤ k * (T' x + 1)) : Computes A B F dom' h T' :=
  hF.weaken (k + 1) hd (fun _ _ => rfl) (fun x _ => by
    have : (k + 1) * (h x + 1) = k * (h x + 1) + (h x + 1) := by ring
    omega) fun x hx => (hT x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ k))

/-- Another name for the same function on the inputs that count. -/
theorem congr {A : Layout X} {B : Layout Y} {F F' : X → Y} {dom : X → Prop} {h T : X → ℕ}
    (hF : Computes A B F dom h T) (e : ∀ x, dom x → F' x = F x) : Computes A B F' dom h T :=
  hF.weaken 1 (fun _ h => h) e (fun x _ => by omega) fun x _ => by omega

theorem pair {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Y} {G : X → Z}
    {dom : X → Prop} {h T : X → ℕ} (hF : Computes A B F dom h T) (hG : Computes A C G dom h T) :
    Computes A (B.prod C) (fun x => (F x, G x)) dom h T :=
  mono (hF.pair hG) (fun _ h => h) 2 fun x _ => by omega

theorem ite {A : Layout X} {B : Layout Y} {c : X → Bool} {F G : X → Y} {dom : X → Prop}
    {h T : X → ℕ} (hc : Computes A Layout.bool c dom h T) (hF : Computes A B F dom h T)
    (hG : Computes A B G dom h T) : Computes A B (fun x => if c x then F x else G x) dom h T :=
  mono (hc.ite (mono (T' := T) hF (fun _ h => h.1) 1 fun x _ => by omega)
    (mono (T' := T) hG (fun _ h => h.1) 1 fun x _ => by omega)) (fun _ h => h) 2 fun x _ => by omega

theorem ident (A : Layout X) (dom : X → Prop) (h T : X → ℕ) :
    Computes A A (fun x => x) dom h T :=
  mono (Computes.rewire h (fun i => i) fun _ _ _ _ hA => hA) (fun _ h => h) 0 fun _ _ => by omega

theorem fst {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Y × Z} {dom : X → Prop}
    {h T : X → ℕ} (hF : Computes A (B.prod C) F dom h T) :
    Computes A B (fun x => (F x).1) dom h T :=
  comp (Computes.rewire (A := B.prod C) (B := B) (F := Prod.fst) (dom := fun _ => True) (fun _ => 0)
    (fun i => Fin.castAdd C.words i) fun _ _ _ _ hA => hA.1) hF 0 (fun _ _ => trivial)
    (fun _ _ => by omega) fun _ _ => by omega

theorem snd {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Y × Z} {dom : X → Prop}
    {h T : X → ℕ} (hF : Computes A (B.prod C) F dom h T) :
    Computes A C (fun x => (F x).2) dom h T :=
  comp (Computes.rewire (A := B.prod C) (B := C) (F := Prod.snd) (dom := fun _ => True) (fun _ => 0)
    (fun i => Fin.natAdd B.words i) fun _ _ _ _ hA => hA.2) hF 0 (fun _ _ => trivial)
    (fun _ _ => by omega) fun _ _ => by omega

/-- An object that is stored like its image under `f`. -/
theorem uncomap {A : Layout X} {B : Layout Y} (f : Z → Y) {F : X → Z} {dom : X → Prop}
    {h T : X → ℕ} (hF : Computes A (B.comap f) F dom h T) :
    Computes A B (fun x => f (F x)) dom h T :=
  comp (Computes.rewire (A := B.comap f) (F := f) (dom := fun _ => True) (fun _ => 0)
    (fun i => i) fun _ _ _ _ hA => hA) hF 0 (fun _ _ => trivial)
    (fun _ _ => by omega) fun _ _ => by omega

/-- The other direction of `uncomap`. -/
theorem tocomap {A : Layout X} {B : Layout Y} (f : Z → Y) {F : X → Z} {dom : X → Prop}
    {h T : X → ℕ} (hF : Computes A B (fun x => f (F x)) dom h T) :
    Computes A (B.comap f) F dom h T := by
  obtain ⟨p, C, work, hp, hrun⟩ := hF
  exact ⟨p, C, work, hp, hrun⟩

theorem natConst {A : Layout X} (c : ℕ) (dom : X → Prop) (h T : X → ℕ) :
    Computes A .nat (fun _ => c) dom h T :=
  mono (Computes.const c (fun _ => c) (fun _ => rfl) dom h) (fun _ h => h) 0 fun _ _ => by omega

/-! ### Sizes -/

theorem size_le_of_lt {a k : ℕ} (h : a < 2 ^ k) : Nat.size a ≤ k := Nat.size_le.2 h

theorem size_add_le (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  refine Nat.size_le.2 ?_
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have h3 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right two_pos (by omega)
  have h4 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_succ]
  omega

theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  refine Nat.size_le.2 ?_
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_shift_le (a b : ℕ) : Nat.size (a * 2 ^ b) ≤ Nat.size a + b := by
  refine Nat.size_le.2 ?_
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)

theorem size_le_self (a : ℕ) : Nat.size a ≤ a := Nat.size_le.2 Nat.lt_two_pow_self

/-! ### Natural numbers that are `O(h)` -/

/-- The number `f x` is computed in `O(τ)` steps and is at most `O(h)`. These numbers are used as amounts
of shifts. -/
def Amt (A : Layout X) (dom : X → Prop) (h τ : X → ℕ) (f : X → ℕ) : Prop :=
  Computes A .nat f dom h τ ∧ ∃ k, ∀ x, dom x → f x ≤ k * (h x + 1)

/-- The integer `f x` is computed in `O(τ)` steps and has `O(h)` bits. -/
def Num (A : Layout X) (dom : X → Prop) (h τ : X → ℕ) (f : X → ℤ) : Prop :=
  Computes A .int f dom h τ ∧ ∃ k, ∀ x, dom x → Nat.size (f x).natAbs ≤ k * (h x + 1)

variable {A : Layout X} {dom : X → Prop} {h τ : X → ℕ}

theorem Amt.const (c : ℕ) : Amt A dom h τ fun _ => c :=
  ⟨natConst c dom h τ, c, fun _ _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

theorem Amt.add {f g : X → ℕ} (hf : Amt A dom h τ f) (hg : Amt A dom h τ g) :
    Amt A dom h τ fun x => f x + g x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨hg, l, hl⟩ := hg
  refine ⟨comp computes_add (pair hf hg) (k + l) (fun _ _ => trivial) (fun x hx => ?_)
    (fun _ _ => Nat.zero_le _), k + l, fun x hx => ?_⟩
  · have := hk x hx; have := hl x hx
    have := size_le_self (f x); have := size_le_self (g x)
    simp only [bits₂, Nat.add_mul]; omega
  · have := hk x hx; have := hl x hx
    simp only [Nat.add_mul]; omega

theorem Amt.sub {f g : X → ℕ} (hf : Amt A dom h τ f) (hg : Amt A dom h τ g) :
    Amt A dom h τ fun x => f x - g x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨hg, l, hl⟩ := hg
  refine ⟨comp computes_sub (pair hf hg) (k + l) (fun _ _ => trivial) (fun x hx => ?_)
    (fun _ _ => Nat.zero_le _), k, fun x hx => (Nat.sub_le _ _).trans (hk x hx)⟩
  have := hk x hx; have := hl x hx
  have := size_le_self (f x); have := size_le_self (g x)
  simp only [bits₂, Nat.add_mul]; omega

/-- A constant multiple, by repeated addition. -/
theorem Amt.cmul (c : ℕ) {f : X → ℕ} (hf : Amt A dom h τ f) : Amt A dom h τ fun x => c * f x := by
  induction c with
  | zero => simpa only [Nat.zero_mul] using Amt.const 0
  | succ c ih => simpa only [Nat.succ_mul] using ih.add hf

theorem Num.mono {f : X → ℤ} {dom' : X → Prop} (hf : Num A dom h τ f) (hd : ∀ x, dom' x → dom x) :
    Num A dom' h τ f :=
  ⟨BoxProgram.mono hf.1 hd 1 fun _ _ => by omega, hf.2.imp fun _ hk x hx => hk x (hd x hx)⟩

theorem Num.congr {f g : X → ℤ} (hf : Num A dom h τ f) (e : ∀ x, dom x → g x = f x) :
    Num A dom h τ g :=
  ⟨BoxProgram.congr hf.1 e, hf.2.imp fun _ hk x hx => by rw [e x hx]; exact hk x hx⟩

theorem Num.ofNat {f : X → ℕ} (hf : Computes A .nat f dom h τ) (k : ℕ)
    (hk : ∀ x, dom x → Nat.size (f x) ≤ k * (h x + 1)) : Num A dom h τ fun x => (f x : ℤ) :=
  ⟨comp computes_ofNat hf k (fun _ _ => trivial) hk fun _ _ => Nat.zero_le _, k, by simpa using hk⟩

theorem Num.neg {f : X → ℤ} (hf : Num A dom h τ f) : Num A dom h τ fun x => -f x := by
  obtain ⟨hf, k, hk⟩ := hf
  exact ⟨comp computes_neg hf k (fun _ _ => trivial) hk fun _ _ => Nat.zero_le _, k, by
    simpa using hk⟩

theorem Num.add {f g : X → ℤ} (hf : Num A dom h τ f) (hg : Num A dom h τ g) :
    Num A dom h τ fun x => f x + g x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨hg, l, hl⟩ := hg
  refine ⟨comp computes_int_add (pair hf hg) (k + l) (fun _ _ => trivial) (fun x hx => ?_)
    (fun _ _ => Nat.zero_le _), k + l + 1, fun x hx => ?_⟩
  · have := hk x hx; have := hl x hx
    simp only [intBits₂, Nat.add_mul]; omega
  · have h1 := hk x hx; have h2 := hl x hx
    have h3 := Nat.size_le_size (Int.natAbs_add_le (f x) (g x))
    have h4 := size_add_le (f x).natAbs (g x).natAbs
    simp only [Nat.add_mul]; omega

theorem Num.sub {f g : X → ℤ} (hf : Num A dom h τ f) (hg : Num A dom h τ g) :
    Num A dom h τ fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A product needs `O(h)` steps. -/
theorem Num.mul {f g : X → ℤ} (hf : Num A dom h τ f) (hg : Num A dom h τ g)
    (hτ : ∀ x, dom x → h x ≤ τ x) : Num A dom h τ fun x => f x * g x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨hg, l, hl⟩ := hg
  refine ⟨comp computes_int_mul (pair hf hg) (k + l) (fun _ _ => trivial) (fun x hx => ?_)
    (fun x hx => ?_), k + l, fun x hx => ?_⟩
  · have := hk x hx; have := hl x hx
    simp only [intBits₂, Nat.add_mul]; omega
  · refine (hl x hx).trans (Nat.mul_le_mul (by omega) ?_)
    have := hτ x hx
    omega
  · rw [Int.natAbs_mul]
    have := hk x hx; have := hl x hx
    have := size_mul_le (f x).natAbs (g x).natAbs
    simp only [Nat.add_mul]; omega

theorem Num.shift {f : X → ℤ} {e : X → ℕ} (hf : Num A dom h τ f) (he : Amt A dom h τ e) :
    Num A dom h τ fun x => f x * 2 ^ e x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨he, l, hl⟩ := he
  refine ⟨comp computes_int_shiftLeft (pair hf he) (k + l) (fun _ _ => trivial) (fun x hx => ?_)
    (fun _ _ => Nat.zero_le _), k + l, fun x hx => ?_⟩
  · have := hk x hx; have := hl x hx
    simp only [Nat.add_mul]; omega
  · have e1 : (f x * 2 ^ e x).natAbs = (f x).natAbs * 2 ^ e x := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [e1]
    have := hk x hx; have := hl x hx
    have := size_shift_le (f x).natAbs (e x)
    simp only [Nat.add_mul]; omega

theorem Num.one : Num A dom h τ fun _ => 1 :=
  (Num.ofNat (natConst 1 dom h τ) 1 fun x _ => by simp).congr fun _ _ => by simp

theorem Num.zero : Num A dom h τ fun _ => 0 :=
  (Num.ofNat (natConst 0 dom h τ) 1 fun x _ => by simp).congr fun _ _ => by simp

/-- A power of two. -/
theorem Num.pow {e : X → ℕ} (he : Amt A dom h τ e) : Num A dom h τ fun x => 2 ^ e x := by
  simpa only [one_mul] using Num.one.shift he

theorem isNeg {f : X → ℤ} (hf : Num A dom h τ f) :
    Computes A .bool (fun x => decide (f x < 0)) dom h τ := by
  obtain ⟨hf, k, hk⟩ := hf
  exact comp computes_isNeg hf k (fun _ _ => trivial) hk fun _ _ => Nat.zero_le _

theorem lt {f g : X → ℤ} (hf : Num A dom h τ f) (hg : Num A dom h τ g) :
    Computes A .bool (fun x => decide (f x < g x)) dom h τ := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨hg, l, hl⟩ := hg
  refine comp computes_int_lt (pair hf hg) (k + l) (fun _ _ => trivial) (fun x hx => ?_)
    fun _ _ => Nat.zero_le _
  have := hk x hx; have := hl x hx
  simp only [intBits₂, Nat.add_mul]; omega

theorem Num.ite {c : X → Bool} {f g : X → ℤ} (hc : Computes A .bool c dom h τ)
    (hf : Num A dom h τ f) (hg : Num A dom h τ g) :
    Num A dom h τ fun x => if c x then f x else g x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨hg, l, hl⟩ := hg
  refine ⟨BoxProgram.ite hc hf hg, k + l, fun x hx => ?_⟩
  have := hk x hx; have := hl x hx
  simp only [Nat.add_mul]
  split_ifs <;> omega

theorem Num.max {f g : X → ℤ} (hf : Num A dom h τ f) (hg : Num A dom h τ g) :
    Num A dom h τ fun x => max (f x) (g x) :=
  (Num.ite (lt hf hg) hg hf).congr fun x _ => by
    simp only [decide_eq_true_eq]
    split_ifs with h1
    · exact max_eq_right h1.le
    · exact max_eq_left (not_lt.1 h1)

theorem Num.min {f g : X → ℤ} (hf : Num A dom h τ f) (hg : Num A dom h τ g) :
    Num A dom h τ fun x => min (f x) (g x) :=
  (Num.ite (lt hf hg) hf hg).congr fun x _ => by
    simp only [decide_eq_true_eq]
    split_ifs with h1
    · exact min_eq_left h1.le
    · exact min_eq_right (not_lt.1 h1)

/-- Division by a positive number, rounded down. The divisor is an integer that is positive on all
inputs that count. -/
theorem Num.div {f g : X → ℤ} (hf : Num A dom h τ f) (hg : Num A dom h τ g)
    (hpos : ∀ x, dom x → 0 < g x) (hτ : ∀ x, dom x → h x ≤ τ x) :
    Num A dom h τ fun x => f x / g x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨hg, l, hl⟩ := hg
  have hd : Computes A .nat (fun x => (g x).natAbs) dom h τ :=
    comp computes_natAbs hg l (fun _ _ => trivial) hl fun _ _ => Nat.zero_le _
  have e : ∀ x, dom x → ((g x).natAbs : ℤ) = g x := fun x hx =>
    Int.natAbs_of_nonneg (hpos x hx).le
  refine ⟨BoxProgram.congr (comp computes_int_div (pair hf hd) (k + l)
    (fun x hx => Int.natAbs_pos.2 (hpos x hx).ne') (fun x hx => ?_) fun x hx => ?_)
    (fun x hx => by simp only [e x hx]), k + 1, fun x hx => ?_⟩
  · have := hk x hx; have := hl x hx
    simp only [Nat.add_mul]; omega
  · refine (hk x hx).trans (Nat.mul_le_mul (by omega) ?_)
    have := hτ x hx
    omega
  · have h1 : (f x / g x).natAbs ≤ (f x).natAbs + 1 := by
      have h2 := hpos x hx
      have h3 := Int.natAbs_ediv_le_natAbs (f x) (g x)
      omega
    have h2 := hk x hx
    have h3 := Nat.size_le_size h1
    have h4 := size_add_le (f x).natAbs 1
    have h5 : Nat.size 1 = 1 := by simp
    have h6 : Nat.size (f x / g x).natAbs ≤ Nat.size (f x).natAbs :=
      Nat.size_le_size (Int.natAbs_ediv_le_natAbs (f x) (g x))
    simp only [Nat.add_mul]; omega

/-- Division by a positive number, rounded toward zero. -/
def tdiv (a b : ℤ) : ℤ := if a < 0 then -(-a / b) else a / b

theorem Num.tdiv {f g : X → ℤ} (hf : Num A dom h τ f) (hg : Num A dom h τ g)
    (hpos : ∀ x, dom x → 0 < g x) (hτ : ∀ x, dom x → h x ≤ τ x) :
    Num A dom h τ fun x => tdiv (f x) (g x) :=
  (Num.ite (isNeg hf) (hf.neg.div hg hpos hτ).neg (hf.div hg hpos hτ)).congr fun x _ => by
    simp only [BoxProgram.tdiv, decide_eq_true_eq]

/-! ### Lists of integers -/

/-- The list `f x` is computed in `O(W)` steps. It has `n x` entries, all with `O(h)` bits. -/
def Vec (A : Layout X) (dom : X → Prop) (h W n : X → ℕ) (f : X → List ℤ) : Prop :=
  Computes A Layout.int.list f dom h W ∧ (∀ x, dom x → (f x).length = n x) ∧
    ∃ k, ∀ x, dom x → ∀ z ∈ f x, Nat.size z.natAbs ≤ k * (h x + 1)

theorem size_getD {l : List ℤ} {B : ℕ} (hl : ∀ z ∈ l, Nat.size z.natAbs ≤ B) (i : ℕ) :
    Nat.size (l.getD i 0).natAbs ≤ B := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    simp

/-- Entry `i x` of a stored list. -/
theorem Num.get {l : X → List ℤ} {i : X → ℕ} (hl : Computes A Layout.int.list l dom h τ)
    (hi : Computes A .nat i dom h τ) (hlt : ∀ x, dom x → i x < (l x).length) (k : ℕ)
    (hk : ∀ x, dom x → ∀ z ∈ l x, Nat.size z.natAbs ≤ k * (h x + 1)) :
    Num A dom h τ fun x => (l x).getD (i x) 0 :=
  ⟨comp (Computes.get .int 0 fun _ => 0) (pair hl hi) 0 hlt (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _, k, fun x hx => size_getD (hk x hx) _⟩

/-- A list that is computed entry by entry. The function `g` first computes what all entries use. -/
theorem Vec.tab {G : Layout Γ} {g : X → Γ} {W n : X → ℕ} {h' : Γ → ℕ} {b : Γ × ℕ → ℤ}
    (hg : Computes A G g dom h W) (hn : Computes A .nat n dom h W)
    (hb : Num (G.prod .nat) (fun y => ∃ x, dom x ∧ y.1 = g x ∧ y.2 < n x) (fun y => h' y.1)
      (fun y => h' y.1) b)
    (hh : ∀ x, dom x → h' (g x) = h x) (K : ℕ)
    (hW : ∀ x, dom x → n x * (h x + 1) ≤ K * (W x + 1)) :
    Vec A dom h W n fun x => (List.range (n x)).map fun i => b (g x, i) := by
  obtain ⟨hb, k, hk⟩ := hb
  have hn' : ∀ x, dom x → n x ≤ K * (W x + 1) := fun x hx =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hW x hx)
  have hr : Computes A Layout.nat.list (fun x => List.range (n x)) dom h W :=
    comp (Computes.range fun _ => 0) hn K (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) hn'
  refine ⟨comp (hb.map (fun y => h' y.1) fun _ _ _ _ => le_rfl) (pair hg hr) (K + 1) ?_ ?_ ?_,
    fun x _ => by simp, k, fun x hx z hz => ?_⟩
  · intro x hx i hi
    exact ⟨x, hx, rfl, List.mem_range.1 hi⟩
  · intro x hx
    simp only [hh x hx]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · intro x hx
    simp only [hh x hx, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    exact (hW x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    have := hk (g x, i) ⟨x, hx, rfl, List.mem_range.1 hi⟩
    simpa only [hh x hx] using this

end BoxProgram

end MinCostFlowRandomizedNearLinear
