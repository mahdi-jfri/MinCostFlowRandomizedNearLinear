module

public import MinCostFlowRandomizedNearLinear.Program.Arithmetic
public import MinCostFlowRandomizedNearLinear.Program.Arrays

/-!
# A small language for programs with arrays

The program of Lemma 4.15 has several loops that share registers and arrays. We write it in a small
language with `r` registers, `q` arrays that can be overwritten, and `p` read-only inputs. `Ev` says what
a program does and how many steps it takes. `Ev.updates` turns every program of the language into a
program of the machine, and `computes_of_ev` allocates the arrays and returns the start of one of them.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure ArrayRuns

variable {r q p : ℕ}

/-- The registers and the arrays. -/
abbrev St (r q : ℕ) : Type := (Fin r → ℕ) × (Fin q → List ℕ)

/-- The read-only inputs: entry `i < len k` of input `k` is `val k i`. -/
structure Env (p : ℕ) where
  /-- The entries. -/
  val : Fin p → ℕ → ℕ
  /-- The lengths. -/
  len : Fin p → ℕ

/-- Expressions. -/
inductive Ex (r q p : ℕ) : Type
  | reg (i : Fin r)
  | num (c : ℕ)
  | inp (k : Fin p) (e : Ex r q p)
  | get (i : Fin q) (e : Ex r q p)
  | add (e e' : Ex r q p)
  | sub (e e' : Ex r q p)
  | half (e : Ex r q p)
  | shl (e e' : Ex r q p)

/-- The value of an expression. -/
def Ex.eval (E : Env p) (s : St r q) : Ex r q p → ℕ
  | .reg i => s.1 i
  | .num c => c
  | .inp k e => E.val k (e.eval E s)
  | .get i e => (s.2 i).getD (e.eval E s) 0
  | .add e e' => e.eval E s + e'.eval E s
  | .sub e e' => e.eval E s - e'.eval E s
  | .half e => e.eval E s / 2
  | .shl e e' => e.eval E s * 2 ^ e'.eval E s

/-- All accesses are in range, and all numbers that can grow have at most `h` bits. -/
def Ex.Ok (h : ℕ) (E : Env p) (s : St r q) : Ex r q p → Prop
  | .reg _ => True
  | .num _ => True
  | .inp k e => e.Ok h E s ∧ e.eval E s < E.len k
  | .get i e => e.Ok h E s ∧ e.eval E s < (s.2 i).length
  | .add e e' => e.Ok h E s ∧ e'.Ok h E s ∧ e.eval E s + e'.eval E s < 2 ^ h
  | .sub e e' => e.Ok h E s ∧ e'.Ok h E s
  | .half e => e.Ok h E s
  | .shl e e' => e.Ok h E s ∧ e'.Ok h E s ∧ e.eval E s * 2 ^ e'.eval E s < 2 ^ h ∧ e'.eval E s ≤ h

/-- Programs. The conditions of branches and loops are comparisons `e < e'`. -/
inductive Cmd (r q p : ℕ) : Type
  | skip
  | set (d : Fin r) (e : Ex r q p)
  | put (i : Fin q) (e e' : Ex r q p)
  | seq (c c' : Cmd r q p)
  | ite (e e' : Ex r q p) (c c' : Cmd r q p)
  | while (e e' : Ex r q p) (c : Cmd r q p)

/-- Set a register. -/
def setReg (s : St r q) (d : Fin r) (v : ℕ) : St r q := (Function.update s.1 d v, s.2)

/-- Overwrite an entry of an array. -/
def setArr (s : St r q) (i : Fin q) (j v : ℕ) : St r q :=
  (s.1, Function.update s.2 i ((s.2 i).set j v))

/-- `Ev h E c s s' t`: the program `c` takes the state `s` to `s'` in `t` steps. -/
inductive Ev (h : ℕ) (E : Env p) : Cmd r q p → St r q → St r q → ℕ → Prop
  | skip {s} : Ev h E .skip s s 0
  | set {s d e} (he : e.Ok h E s) : Ev h E (.set d e) s (setReg s d (e.eval E s)) 0
  | put {s i e e'} (he : e.Ok h E s) (he' : e'.Ok h E s) (hi : e.eval E s < (s.2 i).length) :
      Ev h E (.put i e e') s (setArr s i (e.eval E s) (e'.eval E s)) 0
  | seq {c c' s s₁ s₂ t t'} (h₁ : Ev h E c s s₁ t) (h₂ : Ev h E c' s₁ s₂ t') :
      Ev h E (.seq c c') s s₂ (t + t')
  | iteT {e e' c c' s s₁ t} (he : e.Ok h E s) (he' : e'.Ok h E s) (hc : e.eval E s < e'.eval E s)
      (h₁ : Ev h E c s s₁ t) : Ev h E (.ite e e' c c') s s₁ t
  | iteF {e e' c c' s s₁ t} (he : e.Ok h E s) (he' : e'.Ok h E s) (hc : ¬ e.eval E s < e'.eval E s)
      (h₁ : Ev h E c' s s₁ t) : Ev h E (.ite e e' c c') s s₁ t
  | whileF {e e' c s} (he : e.Ok h E s) (he' : e'.Ok h E s) (hc : ¬ e.eval E s < e'.eval E s) :
      Ev h E (.while e e' c) s s 1
  | whileT {e e' c s s₁ s₂ t t'} (he : e.Ok h E s) (he' : e'.Ok h E s)
      (hc : e.eval E s < e'.eval E s) (h₁ : Ev h E c s s₁ t) (h₂ : Ev h E (.while e e' c) s₁ s₂ t') :
      Ev h E (.while e e' c) s s₂ (t + 1 + t')

/-- A program has one result and one running time. -/
theorem Ev.unique {h : ℕ} {E : Env p} {c : Cmd r q p} {s s₁ s₂ : St r q} {t₁ t₂ : ℕ}
    (h₁ : Ev h E c s s₁ t₁) (h₂ : Ev h E c s s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing s₂ t₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | set => cases h₂; exact ⟨rfl, rfl⟩
  | put => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih ih' =>
    cases h₂ with
    | seq a b =>
      obtain ⟨rfl, rfl⟩ := ih a
      obtain ⟨rfl, rfl⟩ := ih' b
      exact ⟨rfl, rfl⟩
  | iteT _ _ hc _ ih =>
    cases h₂ with
    | iteT _ _ _ a => exact ih a
    | iteF _ _ hc' _ => exact absurd hc hc'
  | iteF _ _ hc _ ih =>
    cases h₂ with
    | iteT _ _ hc' _ => exact absurd hc' hc
    | iteF _ _ _ a => exact ih a
  | whileF _ _ hc =>
    cases h₂ with
    | whileF => exact ⟨rfl, rfl⟩
    | whileT _ _ hc' => exact absurd hc' hc
  | whileT _ _ hc _ _ ih ih' =>
    cases h₂ with
    | whileF _ _ hc' => exact absurd hc hc'
    | whileT _ _ _ a b =>
      obtain ⟨rfl, rfl⟩ := ih a
      obtain ⟨rfl, rfl⟩ := ih' b
      exact ⟨rfl, rfl⟩

/-- The program ends without a fault. -/
def Halts (h : ℕ) (E : Env p) (c : Cmd r q p) (s : St r q) : Prop :=
  ∃ x : St r q × ℕ, Ev h E c s x.1 x.2

open Classical in
/-- The result and the number of steps. -/
noncomputable def out (h : ℕ) (E : Env p) (c : Cmd r q p) (s : St r q) : St r q × ℕ :=
  if H : Halts h E c s then H.choose else (s, 0)

theorem out_spec {h : ℕ} {E : Env p} {c : Cmd r q p} {s : St r q} (H : Halts h E c s) :
    Ev h E c s (out h E c s).1 (out h E c s).2 := by
  rw [out, dite_eq_left H]
  exact H.choose_spec

theorem out_eq {h : ℕ} {E : Env p} {c : Cmd r q p} {s s' : St r q} {t : ℕ} (H : Ev h E c s s' t) :
    out h E c s = (s', t) := by
  obtain ⟨h1, h2⟩ := (out_spec ⟨(s', t), H⟩).unique H
  exact Prod.ext h1 h2

/-! ### Rules for `Updates` in a more flexible form -/

theorem le1 (a : ℕ) : a ≤ 1 * (a + 1) := by omega

/-- Fewer inputs, larger bounds, and another name for the same function. -/
theorem umono {X Y : Type*} {A : Layout X} {B : Layout Y}
    {F F' : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)} {dom dom' : X → (Fin q → List ℕ) → Prop}
    {size time size' time' : X → (Fin q → List ℕ) → ℕ} (hF : Updates A B F dom size time) (K : ℕ)
    (hd : ∀ x a, dom' x a → dom x a) (e : ∀ x a, dom' x a → F' x a = F x a)
    (hs : ∀ x a, dom' x a → size x a ≤ K * (size' x a + 1))
    (ht : ∀ x a, dom' x a → time x a ≤ K * (time' x a + 1)) : Updates A B F' dom' size' time' :=
  updates_precomp hF id id K (fun _ _ _ h => h) hd e hs ht

/-- A value that is computed from the input and the arrays in constant time. -/
def Val {X Y : Type*} (A : Layout X) (B : Layout Y) (dom : X → (Fin q → List ℕ) → Prop) (h : X → ℕ)
    (f : X → (Fin q → List ℕ) → Y) : Prop :=
  Updates A B (fun x a => (f x a, a)) dom (fun x _ => h x) (fun _ _ => 0)

section Val

variable {X Y Z : Type*} {A : Layout X} {B : Layout Y} {C : Layout Z}
  {dom : X → (Fin q → List ℕ) → Prop} {h : X → ℕ}

theorem Val.mono {dom' : X → (Fin q → List ℕ) → Prop} {f : X → (Fin q → List ℕ) → Y}
    (hf : Val A B dom h f) (hd : ∀ x a, dom' x a → dom x a) : Val A B dom' h f :=
  umono hf 1 hd (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun _ _ _ => le1 _

/-- A program after a value. -/
theorem Val.then {f : X → (Fin q → List ℕ) → Y}
    {G : Y → (Fin q → List ℕ) → Z × (Fin q → List ℕ)} {dom' : Y → (Fin q → List ℕ) → Prop}
    {size' time' : Y → (Fin q → List ℕ) → ℕ} (hf : Val A B dom h f)
    (hG : Updates B C G dom' size' time') (hd : ∀ x a, dom x a → dom' (f x a) a) (K : ℕ)
    (hs : ∀ x a, dom x a → size' (f x a) a ≤ K * (h x + 1))
    (ht : ∀ x a, dom x a → time' (f x a) a ≤ K) :
    Updates A C (fun x a => G (f x a) a) dom (fun x _ => h x) (fun _ _ => 0) := by
  have h1 : Updates (A.prod B) C (fun y a => G y.2 a)
      (fun y a => dom y.1 a ∧ y.2 = f y.1 a) (fun y _ => h y.1) (fun _ _ => 0) :=
    updates_precomp hG Prod.snd (Fin.natAdd A.words) K (fun _ _ _ h => h.2)
      (fun y a h => by rw [h.2]; exact hd _ _ h.1) (fun _ _ _ => rfl)
      (fun y a h => by rw [h.2]; exact hs _ _ h.1)
      fun y a h => by rw [h.2]; have := ht _ _ h.1; omega
  exact umono (Updates.bind hf h1 fun x a hx => ⟨⟨hx, rfl⟩, le_rfl⟩) 1 (fun _ _ h => h)
    (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun _ _ _ => le1 _

/-- Two values. -/
theorem Val.pair {f : X → (Fin q → List ℕ) → Y} {g : X → (Fin q → List ℕ) → Z}
    (hf : Val A B dom h f) (hg : Val A C dom h g) :
    Val A (B.prod C) dom h fun x a => (f x a, g x a) := by
  have h1 : Updates (A.prod B) C (fun y a => (g y.1 a, a)) (fun y a => dom y.1 a) (fun y _ => h y.1)
      (fun _ _ => 0) :=
    updates_precomp hg Prod.fst (Fin.castAdd B.words) 1 (fun _ _ _ h => h.1) (fun _ _ h => h)
      (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun _ _ _ => le1 _
  have h2 : Updates (q := q) ((A.prod B).prod C) (B.prod C) (fun y a => ((y.1.2, y.2), a))
      (fun _ _ => True) (fun y _ => h y.1.1) (fun _ _ => 0) := by
    refine .rewire _ (Fin.addCases (fun i => Fin.castAdd C.words (Fin.natAdd A.words i))
      fun i => Fin.natAdd (A.words + B.words) i) fun x v s _ _ h => ⟨?_, ?_⟩
    · exact holds_congr h.1.2 fun i => congrArg v (Fin.addCases_left i)
    · exact holds_congr h.2 fun i => congrArg v (Fin.addCases_right i)
  exact umono (Updates.bind hf (h1.bind h2 fun _ _ _ => ⟨trivial, le_rfl⟩) fun x a hx =>
    ⟨hx, le_rfl⟩) 1 (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun _ _ _ => le1 _

/-- A function of a value. -/
theorem Val.app (hC : C.IsWords) {f : X → (Fin q → List ℕ) → Y} {g : Y → Z} {dom' : Y → Prop}
    {size' : Y → ℕ} (hf : Val A B dom h f) (hg : Computes B C g dom' size' (fun _ => 0))
    (hd : ∀ x a, dom x a → dom' (f x a)) (K : ℕ)
    (hs : ∀ x a, dom x a → size' (f x a) ≤ K * (h x + 1)) :
    Val A C dom h fun x a => g (f x a) := by
  have h1 := Updates.of_computes (q := q) hC hg
  have h2 := Val.then hf h1 hd K hs fun _ _ _ => K.zero_le
  exact h2

end Val

/-! ### Arithmetic with one bound for all word sizes -/

theorem computes_sub₀ : Computes (.prod .nat .nat) .nat (fun x : ℕ × ℕ => x.1 - x.2) (fun _ => True)
    (fun _ => 0) (fun _ => 0) :=
  Arith.computes_of_glue (fun _ (v : Fin 2 → ℕ) => v 0 - v 1) (fun _ => True)
    (fun v : Fin 2 → ℕ => max (v 0) (v 1)) 0
    (fun _ => Arith.glue_sub (.proj (0 : Fin 2) fun _ _ => le_max_left _ _)
      (.proj (1 : Fin 2) fun _ _ => le_max_right _ _)) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ hv => max_lt (hv (0 : Fin 2)) (hv (1 : Fin 2)))
    fun _ _ _ _ hA => congrArg₂ (· - ·) hA.1 hA.2

theorem computes_half₀ : Computes .nat .nat (fun x : ℕ => x / 2) (fun _ => True)
    (fun _ => 0) (fun _ => 0) :=
  Arith.computes_of_glue (fun _ (v : Fin 1 → ℕ) => v 0 / 2) (fun _ => True)
    (fun v : Fin 1 → ℕ => max (v 0) 1) 1
    (fun _ => Arith.glue_half (.proj (0 : Fin 1) fun _ _ => le_max_left _ _) fun _ _ =>
      le_max_right _ _) (fun _ _ _ _ _ => trivial)
    (fun _ v _ w _ _ hw hv => max_lt (hv (0 : Fin 1)) (Nat.one_lt_two_pow (by omega)))
    fun _ _ _ _ hA => congrArg (· / 2) hA

/-! ### Expressions -/

/-- A vector of registers. -/
def regs (r : ℕ) : Layout (Fin r → ℕ) where
  words := r
  Holds x v _ := v = x
  mono h _ := h

theorem isWords_nat : Layout.nat.IsWords := fun _ _ _ _ h => h
theorem isWords_bool : Layout.bool.IsWords := fun _ _ _ _ h => h
theorem isWords_regs (r : ℕ) : (regs r).IsWords := fun _ _ _ _ h => h

section Compile

variable {X : Type*} {A : Layout X} {D : X → Prop} {h : X → ℕ} {E : X → Env p}

/-- The read-only inputs can be read in constant time. -/
def EnvOk (A : Layout X) (D : X → Prop) (h : X → ℕ) (E : X → Env p) : Prop :=
  ∀ k, Computes (A.prod .nat) .nat (fun y => (E y.1).val k y.2)
    (fun y => D y.1 ∧ y.2 < (E y.1).len k) (fun y => h y.1) (fun _ => 0)

/-- The inputs on which the expression `e` is defined. -/
def eDom (D : X → Prop) (h : X → ℕ) (E : X → Env p) (e : Ex r q p) (x : X × (Fin r → ℕ))
    (a : Fin q → List ℕ) : Prop := D x.1 ∧ e.Ok (h x.1) (E x.1) (x.2, a)

theorem size_add_le' {a b h : ℕ} (hab : a + b < 2 ^ h) : Nat.size a + Nat.size b ≤ 2 * (h + 1) := by
  have h1 : Nat.size a ≤ h := Nat.size_le.2 (by omega)
  have h2 : Nat.size b ≤ h := Nat.size_le.2 (by omega)
  omega

/-- Every expression is a program of the machine. -/
theorem Ex.val (hE : EnvOk A D h E) (e : Ex r q p) :
    Val (A.prod (regs r)) .nat (eDom D h E e) (fun x => h x.1)
      fun x a => e.eval (E x.1) (x.2, a) := by
  induction e with
  | reg i =>
    exact .rewire _ (fun _ => Fin.natAdd A.words i) fun _ _ _ _ _ hA => congrFun hA.2 i
  | num c =>
    exact umono (Updates.of_computes isWords_nat (.const (A := A.prod (regs r)) (B := .nat) c
      (fun _ => c) (fun _ => rfl) (fun _ => True) fun x => h x.1)) 1 (fun _ _ _ => trivial)
      (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun _ _ _ => le1 _
  | inp k e ih =>
    have h1 : Val (q := q) (A.prod (regs r)) A (eDom D h E (.inp k e)) (fun x => h x.1)
        fun x _ => x.1 := .rewire _ (Fin.castAdd r) fun x v s a _ hA => hA.1
    exact (h1.pair (ih.mono fun x a hx => ⟨hx.1, hx.2.1⟩)).app isWords_nat (hE k)
      (fun x a hx => ⟨hx.1, hx.2.2⟩) 1 fun x a _ => by change h x.1 ≤ _; omega
  | get i e ih =>
    exact umono (Val.then (ih.mono (dom' := eDom D h E (.get i e)) fun x a hx => ⟨hx.1, hx.2.1⟩)
      (Updates.read i fun _ _ => 0) (fun x a hx => hx.2.2) 0 (fun _ _ _ => Nat.zero_le _)
      fun _ _ _ => le_rfl) 1 (fun _ _ h => h) (fun _ _ _ => by simp [Ex.eval, List.getD])
      (fun _ _ _ => le1 _) fun _ _ _ => le1 _
  | add e e' ih ih' =>
    exact ((ih.mono (dom' := eDom D h E (.add e e')) fun x a hx => ⟨hx.1, hx.2.1⟩).pair
      (ih'.mono fun x a hx => ⟨hx.1, hx.2.2.1⟩)).app isWords_nat computes_add
      (fun _ _ _ => trivial) 2 fun x a hx => size_add_le' hx.2.2.2
  | sub e e' ih ih' =>
    exact ((ih.mono (dom' := eDom D h E (.sub e e')) fun x a hx => ⟨hx.1, hx.2.1⟩).pair
      (ih'.mono fun x a hx => ⟨hx.1, hx.2.2⟩)).app isWords_nat computes_sub₀
      (fun _ _ _ => trivial) 0 fun x a hx => Nat.zero_le _
  | half e ih =>
    exact (ih.mono (dom' := eDom D h E (.half e)) fun x a hx => hx).app isWords_nat computes_half₀
      (fun _ _ _ => trivial) 0 fun x a hx => Nat.zero_le _
  | shl e e' ih ih' =>
    refine ((ih.mono (dom' := eDom D h E (.shl e e')) fun x a hx => ⟨hx.1, hx.2.1⟩).pair
      (ih'.mono fun x a hx => ⟨hx.1, hx.2.2.1⟩)).app isWords_nat computes_shiftLeft
      (fun _ _ _ => trivial) 2 fun x a hx => ?_
    have h1 := hx.2.2.2.1
    have h2 := hx.2.2.2.2
    have h3 : Nat.size (e.eval (E x.1) (x.2, a)) ≤ h x.1 := Nat.size_le.2
      (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) h1)
    dsimp only
    omega

/-! ### Programs -/

/-- The inputs on which the program `c` halts. -/
def cDom (D : X → Prop) (h : X → ℕ) (E : X → Env p) (c : Cmd r q p) (x : X × (Fin r → ℕ))
    (a : Fin q → List ℕ) : Prop := D x.1 ∧ Halts (h x.1) (E x.1) c (x.2, a)

/-- The program `c` as a program of the machine. -/
def Compiles (A : Layout X) (D : X → Prop) (h : X → ℕ) (E : X → Env p) (c : Cmd r q p) : Prop :=
  Updates (A.prod (regs r)) (regs r) (fun x a => (out (h x.1) (E x.1) c (x.2, a)).1)
    (cDom D h E c) (fun x _ => h x.1) (fun x a => (out (h x.1) (E x.1) c (x.2, a)).2)

/-- The test of a branch or a loop. -/
theorem cond_val (hE : EnvOk A D h E) (e e' : Ex r q p) :
    Val (A.prod (regs r)) .bool (fun x a => eDom D h E e x a ∧ eDom D h E e' x a) (fun x => h x.1)
      fun x a => decide (e.eval (E x.1) (x.2, a) < e'.eval (E x.1) (x.2, a)) :=
  (((e.val hE).mono fun _ _ h => h.1).pair ((e'.val hE).mono fun _ _ h => h.2)).app isWords_bool
    (Computes.ltBit (fun _ => True) fun _ => 0) (fun _ _ _ => trivial) 0 fun _ _ _ => Nat.zero_le _

theorem compiles_set (hE : EnvOk A D h E) (d : Fin r) (e : Ex r q p) :
    Compiles A D h E (.set d e) := by
  have hok : ∀ x a, cDom D h E (.set d e) x a → eDom D h E e x a := by
    rintro x a ⟨hx, y, hy⟩
    generalize y.1 = s', y.2 = t at hy
    cases hy with
    | set he => exact ⟨hx, he⟩
  have h1 : Updates (q := q) ((A.prod (regs r)).prod .nat) (regs r)
      (fun y a => (Function.update y.1.2 d y.2, a)) (fun _ _ => True) (fun y _ => h y.1.1)
      (fun _ _ => 0) := by
    refine .rewire _ (fun i : Fin r => if i = d then Fin.natAdd (A.words + r) (0 : Fin 1) else
      Fin.castAdd 1 (Fin.natAdd A.words i)) fun x v s a _ hA => ?_
    funext i
    have h1 : v (Fin.natAdd (A.words + r) (0 : Fin 1)) = x.2 := hA.2
    have h2 : v (Fin.castAdd 1 (Fin.natAdd A.words i)) = x.1.2 i := congrFun hA.1.2 i
    by_cases hi : i = d
    · subst hi
      exact (congrArg v (ite_eq_left rfl)).trans (h1.trans
        (Function.update_self (β := fun _ => ℕ) i x.2 x.1.2).symm)
    · exact (congrArg v (ite_eq_right hi)).trans (h2.trans (Function.update_of_ne hi _ _).symm)
  refine umono (Updates.bind ((e.val hE).mono hok) h1 fun _ _ _ => ⟨trivial, le_rfl⟩) 1
    (fun _ _ h => h) (fun x a hx => ?_) (fun _ _ _ => le1 _) fun _ _ _ => Nat.zero_le _
  rw [out_eq (Ev.set (hok x a hx).2)]
  rfl

theorem compiles_put (hE : EnvOk A D h E) (i : Fin q) (e e' : Ex r q p) :
    Compiles A D h E (.put i e e') := by
  have hok : ∀ x a, cDom D h E (.put i e e') x a → eDom D h E e x a ∧ eDom D h E e' x a ∧
      e.eval (E x.1) (x.2, a) < (a i).length := by
    rintro x a ⟨hx, y, hy⟩
    generalize y.1 = s', y.2 = t at hy
    cases hy with
    | put he he' hi => exact ⟨⟨hx, he⟩, ⟨hx, he'⟩, hi⟩
  have h1 := Val.then (((e.val hE).mono fun x a hx => (hok x a hx).1).pair
    ((e'.val hE).mono fun x a hx => (hok x a hx).2.1)) (Updates.write i fun _ _ => 0)
    (fun x a hx => (hok x a hx).2.2) 0 (fun _ _ _ => Nat.zero_le _) fun _ _ _ => le_rfl
  have h2 : Updates (q := q) ((A.prod (regs r)).prod .unit) (regs r) (fun y a => (y.1.2, a))
      (fun _ _ => True) (fun y _ => h y.1.1) (fun _ _ => 0) :=
    .rewire _ (fun i => Fin.castAdd 0 (Fin.natAdd A.words i)) fun x v s a _ hA => hA.1.2
  refine umono (Updates.bind h1 h2 fun _ _ _ => ⟨trivial, le_rfl⟩) 1
    (fun _ _ h => h) (fun x a hx => ?_) (fun _ _ _ => le1 _) fun _ _ _ => Nat.zero_le _
  obtain ⟨g1, g2, g3⟩ := hok x a hx
  rw [out_eq (Ev.put g1.2 g2.2 g3)]
  rfl

/-- The program `c` started from a state that an earlier program computed. -/
theorem Compiles.after {c : Cmd r q p} (hc : Compiles A D h E c) :
    Updates ((A.prod (regs r)).prod (regs r)) (regs r)
      (fun y a => (out (h y.1.1) (E y.1.1) c (y.2, a)).1) (fun y a => cDom D h E c (y.1.1, y.2) a)
      (fun y _ => h y.1.1) (fun y a => (out (h y.1.1) (E y.1.1) c (y.2, a)).2) := by
  refine updates_precomp hc (fun y => (y.1.1, y.2))
    (Fin.append (fun i => Fin.castAdd r (Fin.castAdd r i)) (Fin.natAdd (A.words + r))) 1
    (fun x v s hA => ⟨?_, ?_⟩) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => le1 _)
    fun _ _ _ => le1 _
  · exact holds_congr hA.1.1 fun i => congrArg v (Fin.append_left _ _ i)
  · refine Eq.trans (funext fun i => ?_) hA.2
    exact congrArg v (Fin.append_right _ _ i)

theorem compiles_seq {c c' : Cmd r q p} (hc : Compiles A D h E c) (hc' : Compiles A D h E c') :
    Compiles A D h E (.seq c c') := by
  have key : ∀ x a, cDom D h E (.seq c c') x a → ∃ s₁ s₂ t t', Ev (h x.1) (E x.1) c (x.2, a) s₁ t ∧
      Ev (h x.1) (E x.1) c' s₁ s₂ t' := by
    rintro x a ⟨hx, y, hy⟩
    generalize y.1 = s', y.2 = t at hy
    cases hy with
    | seq h1 h2 => exact ⟨_, _, _, _, h1, h2⟩
  refine umono (Updates.bind (dom := cDom D h E (.seq c c')) (umono hc 1 (fun x a hx => ?_)
    (time' := fun x a => (out (h x.1) (E x.1) c (x.2, a)).2)
    (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun _ _ _ => le1 _) hc'.after
    fun x a hx => ?_) 1 (fun _ _ h => h) (fun x a hx => ?_) (fun _ _ _ => le1 _) fun x a hx => ?_
  · obtain ⟨s₁, s₂, t, t', h1, h2⟩ := key x a hx
    exact ⟨hx.1, (s₁, t), h1⟩
  · obtain ⟨s₁, s₂, t, t', h1, h2⟩ := key x a hx
    rw [out_eq h1]
    exact ⟨⟨hx.1, (s₂, t'), h2⟩, le_rfl⟩
  · obtain ⟨s₁, s₂, t, t', h1, h2⟩ := key x a hx
    rw [out_eq h1, out_eq (h1.seq h2)]
    dsimp only
    rw [out_eq h2]
  · obtain ⟨s₁, s₂, t, t', h1, h2⟩ := key x a hx
    rw [out_eq h1, out_eq (h1.seq h2)]
    dsimp only
    rw [out_eq h2]
    dsimp only
    omega

theorem compiles_ite (hE : EnvOk A D h E) (e e' : Ex r q p) {c c' : Cmd r q p}
    (hc : Compiles A D h E c) (hc' : Compiles A D h E c') : Compiles A D h E (.ite e e' c c') := by
  have key : ∀ x a, cDom D h E (.ite e e' c c') x a → (eDom D h E e x a ∧ eDom D h E e' x a) ∧
      (e.eval (E x.1) (x.2, a) < e'.eval (E x.1) (x.2, a) → cDom D h E c x a ∧
        out (h x.1) (E x.1) (.ite e e' c c') (x.2, a) = out (h x.1) (E x.1) c (x.2, a)) ∧
      (¬ e.eval (E x.1) (x.2, a) < e'.eval (E x.1) (x.2, a) → cDom D h E c' x a ∧
        out (h x.1) (E x.1) (.ite e e' c c') (x.2, a) = out (h x.1) (E x.1) c' (x.2, a)) := by
    rintro x a ⟨hx, y, hy⟩
    generalize y.1 = s', y.2 = t at hy
    cases hy with
    | iteT he he' hlt h1 =>
      exact ⟨⟨⟨hx, he⟩, hx, he'⟩, fun _ => ⟨⟨hx, (_, _), h1⟩, by
        rw [out_eq (Ev.iteT he he' hlt h1), out_eq h1]⟩, fun hn => absurd hlt hn⟩
    | iteF he he' hlt h1 =>
      exact ⟨⟨⟨hx, he⟩, hx, he'⟩, fun hn => absurd hn hlt, fun _ => ⟨⟨hx, (_, _), h1⟩, by
        rw [out_eq (Ev.iteF he he' hlt h1), out_eq h1]⟩⟩
  refine umono (Updates.ite (dom := cDom D h E (.ite e e' c c'))
    (time' := fun x a => (out (h x.1) (E x.1) (.ite e e' c c') (x.2, a)).2)
    ((cond_val hE e e').mono fun x a hx => (key x a hx).1)
    (umono hc 1 (fun x a hx => ((key x a hx.1).2.1 (of_decide_eq_true hx.2)).1)
      (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun x a hx => ?_)
    (umono hc' 1 (fun x a hx => ((key x a hx.1).2.2 (of_decide_eq_false hx.2)).1)
      (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun x a hx => ?_)) 1 (fun _ _ h => h)
    (fun x a hx => ?_) (fun _ _ _ => le1 _) fun _ _ _ => by simp
  · rw [((key x a hx.1).2.1 (of_decide_eq_true hx.2)).2]
    omega
  · rw [((key x a hx.1).2.2 (of_decide_eq_false hx.2)).2]
    omega
  · by_cases hlt : e.eval (E x.1) (x.2, a) < e'.eval (E x.1) (x.2, a)
    · rw [((key x a hx).2.1 hlt).2]
      simp [hlt]
    · rw [((key x a hx).2.2 hlt).2]
      simp [hlt]

theorem compiles_while (hE : EnvOk A D h E) (e e' : Ex r q p) {c : Cmd r q p}
    (hc : Compiles A D h E c) : Compiles A D h E (.while e e' c) := by
  have key : ∀ x a, cDom D h E (.while e e' c) x a → (eDom D h E e x a ∧ eDom D h E e' x a) ∧
      (e.eval (E x.1) (x.2, a) < e'.eval (E x.1) (x.2, a) → ∃ s₁ s₂ t t',
        Ev (h x.1) (E x.1) c (x.2, a) s₁ t ∧ Ev (h x.1) (E x.1) (.while e e' c) s₁ s₂ t') := by
    rintro x a ⟨hx, y, hy⟩
    generalize y.1 = s', y.2 = t at hy
    cases hy with
    | whileT he he' hlt h1 h2 => exact ⟨⟨⟨hx, he⟩, hx, he'⟩, fun _ => ⟨_, _, _, _, h1, h2⟩⟩
    | whileF he he' hlt => exact ⟨⟨⟨hx, he⟩, hx, he'⟩, fun hn => absurd hn hlt⟩
  let tm : X × (Fin r → ℕ) → (Fin q → List ℕ) → ℕ := fun x a =>
    if e.eval (E x.1) (x.2, a) < e'.eval (E x.1) (x.2, a) then
      (out (h x.1) (E x.1) c (x.2, a)).2 else 0
  refine Updates.loop (isWords_regs r) (t := tm)
    (go := fun x a => decide (e.eval (E x.1) (x.2, a) < e'.eval (E x.1) (x.2, a)))
    (f := fun x a => (out (h x.1) (E x.1) c (x.2, a)).1)
    (umono (cond_val hE e e') 1 (fun x a hx => (key x a hx).1) (fun _ _ _ => rfl)
      (fun _ _ _ => le1 _) fun _ _ _ => Nat.zero_le _)
    (umono hc 1 (fun x a hx => ?_) (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun x a hx => ?_)
    ?_ ?_ ?_
  · obtain ⟨s₁, s₂, t, t', h1, h2⟩ := (key x a hx.1).2 (of_decide_eq_true hx.2)
    exact ⟨hx.1.1, (_, _), h1⟩
  · simp only [tm, ite_eq_left (of_decide_eq_true hx.2)]
    omega
  · intro x a hx hg
    obtain ⟨s₁, s₂, t, t', h1, h2⟩ := (key x a hx).2 (of_decide_eq_true hg)
    rw [out_eq h1]
    exact ⟨⟨hx.1, (_, _), h2⟩, le_rfl⟩
  · intro x a hx hg
    have hg := of_decide_eq_false hg
    obtain ⟨⟨⟨_, he⟩, _, he'⟩, -⟩ := key x a hx
    simp only [tm, ite_eq_right hg]
    rw [out_eq (Ev.whileF he he' hg)]
    exact ⟨rfl, le_rfl⟩
  · intro x a hx hg
    have hg := of_decide_eq_true hg
    obtain ⟨⟨⟨_, he⟩, _, he'⟩, h3⟩ := key x a hx
    obtain ⟨s₁, s₂, t, t', h1, h2⟩ := h3 hg
    simp only [tm, ite_eq_left hg]
    rw [out_eq (Ev.whileT he he' hg h1 h2), out_eq h1]
    dsimp only
    rw [out_eq h2]
    exact ⟨rfl, le_rfl⟩

/-- Every program of the language is a program of the machine. -/
theorem compiles (hE : EnvOk A D h E) (c : Cmd r q p) : Compiles A D h E c := by
  induction c with
  | skip =>
    refine umono (.rewire (F := Prod.snd) (dom := fun _ _ => True) (fun x _ => h x.1)
      (Fin.natAdd A.words) fun x v s a _ hA => hA.2) 1 (fun _ _ _ => trivial) (fun x a _ => ?_)
      (fun _ _ _ => le1 _) fun _ _ _ => Nat.zero_le _
    rw [out_eq Ev.skip]
  | set d e => exact compiles_set hE d e
  | put i e e' => exact compiles_put hE i e e'
  | seq c c' ih ih' => exact compiles_seq ih ih'
  | ite e e' c c' ih ih' => exact compiles_ite hE e e' ih ih'
  | «while» e e' c ih => exact compiles_while hE e e' ih

/-- The state in which a program starts: all registers and all entries are zero. -/
def zeroSt (r : ℕ) (n : Fin q → ℕ) : St r q := (fun _ => 0, fun i => List.replicate (n i) 0)

/-- Allocate arrays of zeros, run a program of the language, and return the first `m x` entries of
array `i`. -/
theorem computes_of_ev (hE : EnvOk A D h E) (c : Cmd r q p) {n : X → Fin q → ℕ} {m T : X → ℕ}
    (i : Fin q) (hn : ∀ i, Computes A .nat (fun x => n x i) D h T) (hm : Computes A .nat m D h T)
    (K : ℕ) (hnT : ∀ x, D x → ∀ i, n x i ≤ K * (T x + 1))
    (hc : ∀ x, D x → ∃ s' t, Ev (h x) (E x) c (zeroSt r (n x)) s' t ∧ t ≤ K * (T x + 1) ∧
      m x ≤ (s'.2 i).length) :
    Computes A Layout.nat.list
      (fun x => ((out (h x) (E x) c (zeroSt r (n x))).1.2 i).take (m x)) D h T := by
  have h1 : Updates (q := q) A (A.prod (regs r)) (fun x a => ((x, fun _ => 0), a))
      (fun x _ => D x) (fun x _ => h x) (fun _ _ => 0) := by
    refine updates_wires _ (Fin.append some fun _ => none) fun _ v _ _ _ hA => ⟨?_, ?_⟩
    · exact holds_congr hA fun i => congrArg (fun o => Option.elim o 0 v) (Fin.append_left _ _ i)
    · funext i
      exact congrArg (fun o => Option.elim o 0 v) (Fin.append_right _ _ i)
  have h2 : Updates (A.prod (A.prod (regs r))) (regs r)
      (fun y a => (out (h y.2.1) (E y.2.1) c (y.2.2, a)).1) (fun y a => cDom D h E c y.2 a)
      (fun y _ => h y.2.1) (fun y a => (out (h y.2.1) (E y.2.1) c (y.2.2, a)).2) :=
    updates_precomp (compiles hE c) Prod.snd (Fin.natAdd A.words) 1 (fun _ _ _ h => h.2)
      (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun _ _ _ => le1 _
  have h3 : Updates A (regs r) (fun x a => (out (h x) (E x) c (fun _ => 0, a)).1)
      (fun x a => cDom D h E c (x, fun _ => 0) a) (fun x _ => h x)
      (fun x a => (out (h x) (E x) c (fun _ => 0, a)).2) :=
    umono (Updates.bind (dom := fun x a => cDom D h E c (x, fun _ => 0) a)
      (umono h1 1 (fun _ _ h => h.1) (fun _ _ _ => rfl) (fun _ _ _ => le1 _)
        (time' := fun _ _ => 0) fun _ _ _ => le1 _) h2 fun x a hx => ⟨hx, le_rfl⟩) 1
      (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => le1 _) fun _ _ _ => by
        dsimp only; omega
  have h4 := Updates.run (isWords_regs r) h3 hn fun x hx => by
    obtain ⟨s', t, g1, -, -⟩ := hc x hx
    exact ⟨⟨hx, (s', t), g1⟩, le_rfl⟩
  have h5 : Computes ((regs r).prod (.vec q Layout.nat.list)) Layout.nat.list (fun y => y.2 i)
      (fun _ => True) (fun _ => 0) (fun _ => 0) := by
    have g1 : Computes ((regs r).prod (.vec q Layout.nat.list)) (Layout.nat.list.list.prod .nat)
        (fun y => (List.ofFn y.2, (i : ℕ))) (fun _ => True) (fun _ => 0) (fun _ => 0) :=
      Computes.pair₀ (.rewire _ (Fin.natAdd r) fun _ _ _ _ hA => hA.2)
        (.const (B := .nat) (i : ℕ) (fun _ => i) (fun _ => rfl) _ _)
    refine ((Computes.get Layout.nat.list [] fun _ => 0).comp g1 (fun y _ => ?_)
      fun _ _ => le_rfl).weaken 1 (fun _ h => h) (fun y _ => ?_) (fun _ _ => by omega)
      fun _ _ => by omega
    · simp
    · simp
  have h6 := (Computes.take .nat fun _ => 0).comp ((h5.comp h4 (fun _ _ => trivial)
    fun _ _ => Nat.zero_le _).pair hm) (fun x hx => by
      obtain ⟨s', t, g1, -, g2⟩ := hc x hx
      change m x ≤ ((out (h x) (E x) c (zeroSt r (n x))).1.2 i).length
      rw [out_eq g1]
      exact g2) fun _ _ => Nat.zero_le _
  refine h6.weaken (q * K + K + 2) (fun _ h => h) (fun _ _ => rfl) (fun x _ => ?_) fun x hx => ?_
  · have : (q * K + K + 2) * (h x + 1) = (q * K + K) * (h x + 1) + 2 * h x + 2 := by ring
    omega
  · obtain ⟨s', t, g1, g2, -⟩ := hc x hx
    have g3 : (out (h x) (E x) c ((fun _ => 0, fun i => List.replicate (n x i) 0) : St r q)).2 =
        t := by
      have := out_eq g1
      rw [zeroSt] at this
      rw [this]
    have g4 : ∑ i, n x i ≤ q * (K * (T x + 1)) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hnT x hx i).trans ?_
      simp
    have e1 : (q * K + K + 2) * (T x + 1) = q * (K * (T x + 1)) + K * (T x + 1) + 2 * T x + 2 := by
      ring
    rw [g3]
    omega

end Compile

end EulerProgram

end MinCostFlowRandomizedNearLinear
