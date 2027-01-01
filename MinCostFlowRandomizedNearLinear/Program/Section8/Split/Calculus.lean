module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree

/-!
# Building programs with a time budget (for Lemma 8.7)

`Lin A B F dom ℓ N k` says that `F` can be computed in `O((N + 1) (ℓ + 1)^k)` word operations on words of
`Ω(ℓ)` bits. The lemmas build such functions from their parts, always as functions of the same input `x`.
A layout says which functions of `x` are stored. So a table that is used often is computed once and then
added to the layout (`Lin.bring`).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

variable {X Y Z W σ : Type*}

/-- `F` can be computed in `O((N + 1) (ℓ + 1)^k)` word operations on words of `Ω(ℓ)` bits. -/
abbrev Lin (A : Layout X) (B : Layout Y) (F : X → Y) (dom : X → Prop) (ℓ N : X → ℕ) (k : ℕ) : Prop :=
  Computes A B F dom ℓ fun x => (N x + 1) * (ℓ x + 1) ^ k

/-- The numbers `f x` have `O(ℓ)` bits. -/
def Bnd (dom : X → Prop) (ℓ f : X → ℕ) : Prop :=
  ∃ K, ∀ x, dom x → f x < 2 ^ (K * (ℓ x + 1))

namespace Bnd

variable {dom : X → Prop} {ℓ f g : X → ℕ}

theorem of_le (h : Bnd dom ℓ g) (hle : ∀ x, dom x → f x ≤ g x) : Bnd dom ℓ f := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun x hx => (hle x hx).trans_lt (hK x hx)⟩

theorem mono {dom' : X → Prop} (h : Bnd dom ℓ g) (hd : ∀ x, dom' x → dom x) : Bnd dom' ℓ g := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun x hx => hK x (hd x hx)⟩

theorem lift {dom' : Y → Prop} {p : Y → X} (h : Bnd dom ℓ g) (hd : ∀ y, dom' y → dom (p y)) :
    Bnd dom' (fun y => ℓ (p y)) (fun y => g (p y)) := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun x hx => hK _ (hd x hx)⟩

theorem pow {e : X → ℕ} (K : ℕ) (h : ∀ x, dom x → e x ≤ K * (ℓ x + 1)) : Bnd dom ℓ fun x => 2 ^ e x :=
  ⟨K + 1, fun x hx => Nat.pow_lt_pow_right one_lt_two (by have := h x hx; rw [Nat.add_mul]; omega)⟩

theorem mul (hf : Bnd dom ℓ f) (hg : Bnd dom ℓ g) : Bnd dom ℓ fun x => f x * g x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨K', hK'⟩ := hg
  refine ⟨K + K', fun x hx => ?_⟩
  rw [Nat.add_mul, pow_add]
  exact Nat.mul_lt_mul'' (hK x hx) (hK' x hx)

theorem add (hf : Bnd dom ℓ f) (hg : Bnd dom ℓ g) : Bnd dom ℓ fun x => f x + g x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨K', hK'⟩ := hg
  refine ⟨K + K' + 1, fun x hx => ?_⟩
  have h1 : 2 ^ (K * (ℓ x + 1)) ≤ 2 ^ ((K + K') * (ℓ x + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have h2 : 2 ^ (K' * (ℓ x + 1)) ≤ 2 ^ ((K + K') * (ℓ x + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have h3 : 2 ^ ((K + K') * (ℓ x + 1)) * 2 ≤ 2 ^ ((K + K' + 1) * (ℓ x + 1)) := by
    rw [← pow_succ]
    refine Nat.pow_le_pow_right two_pos ?_
    rw [Nat.add_mul _ 1]; omega
  have := hK x hx
  have := hK' x hx
  change f x + g x < _
  omega

theorem const (c : ℕ) : Bnd dom ℓ fun _ => c :=
  ⟨c, fun _ _ => Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))⟩

theorem self : Bnd dom ℓ ℓ :=
  ⟨1, fun _ _ => Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))⟩

theorem size_le (h : Bnd dom ℓ f) : ∃ K, ∀ x, dom x → Nat.size (f x) ≤ K * (ℓ x + 1) := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun x hx => Nat.size_le.2 (hK x hx)⟩

end Bnd

/-! ## Layouts of functions of the same input -/

/-- Both `A` and `A'` store the same object. -/
def both (A A' : Layout X) : Layout X := (A.prod A').comap fun x => (x, x)

namespace Lin

variable {A A' : Layout X} {B : Layout Y} {C : Layout Z} {D : Layout W} {dom : X → Prop}
  {ℓ N : X → ℕ} {k : ℕ}

theorem of_zero {F : X → Y} (h : Computes A B F dom ℓ fun _ => 0) : Lin A B F dom ℓ N k :=
  h.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => Nat.zero_le _

/-- Fewer inputs, and an equal function. -/
theorem congr {F F' : X → Y} {dom' : X → Prop} (h : Lin A B F dom ℓ N k)
    (hdom : ∀ x, dom' x → dom x) (hF : ∀ x, dom' x → F' x = F x) : Lin A B F' dom' ℓ N k :=
  h.weaken 1 hdom hF (fun _ _ => by omega) fun _ _ => by omega

theorem sub {F : X → Y} {dom' : X → Prop} (h : Lin A B F dom ℓ N k)
    (hdom : ∀ x, dom' x → dom x) : Lin A B F dom' ℓ N k :=
  h.congr hdom fun _ _ => rfl

/-- A larger budget. -/
theorem up {F : X → Y} {N' : X → ℕ} {k' : ℕ} (h : Lin A B F dom ℓ N k) (K : ℕ)
    (hN : ∀ x, dom x → N x ≤ K * (N' x + 1)) (hk : k ≤ k') : Lin A B F dom ℓ N' k' := by
  refine h.weaken (K + 1) (fun _ h => h) (fun _ _ => rfl)
    (fun x _ => by have := Nat.zero_le (K * (ℓ x + 1)); rw [Nat.add_mul]; omega) fun x hx => ?_
  have h1 : (ℓ x + 1) ^ k ≤ (ℓ x + 1) ^ k' := Nat.pow_le_pow_right (Nat.succ_pos _) hk
  calc (N x + 1) * (ℓ x + 1) ^ k ≤ ((K + 1) * (N' x + 1)) * (ℓ x + 1) ^ k' :=
        Nat.mul_le_mul (by have := hN x hx; rw [Nat.add_mul]; omega) h1
    _ = (K + 1) * ((N' x + 1) * (ℓ x + 1) ^ k') := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- A small budget is below every other budget. -/
theorem small {F : X → Y} {k' : ℕ} (h : Lin A B F dom ℓ (fun _ => 0) k) (hk : k ≤ k') :
    Lin A B F dom ℓ N k' :=
  h.up 0 (fun _ _ => Nat.zero_le _) hk

/-- A budget `N = O(ℓ)` counts as one more factor. -/
theorem absorb {F : X → Y} {N' : X → ℕ} (h : Lin A B F dom ℓ N k) (K : ℕ)
    (hN : ∀ x, dom x → N x ≤ K * (ℓ x + 1)) : Lin A B F dom ℓ N' (k + 1) := by
  refine h.weaken (K + 1) (fun _ h => h) (fun _ _ => rfl)
    (fun x _ => by have := Nat.zero_le (K * (ℓ x + 1)); rw [Nat.add_mul]; omega) fun x hx => ?_
  calc (N x + 1) * (ℓ x + 1) ^ k ≤ ((K + 1) * (ℓ x + 1)) * (ℓ x + 1) ^ k :=
        Nat.mul_le_mul_right _ (by have := hN x hx; rw [Nat.add_mul]; omega)
    _ = (K + 1) * (1 * (ℓ x + 1) ^ (k + 1)) := by ring
    _ ≤ (K + 1) * ((N' x + 1) * (ℓ x + 1) ^ (k + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem pair {F : X → Y} {G : X → Z} (hF : Lin A B F dom ℓ N k) (hG : Lin A C G dom ℓ N k) :
    Lin A (B.prod C) (fun x => (F x, G x)) dom ℓ N k :=
  (Computes.pair hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- One function after another. -/
theorem comp {F : X → Y} {G : Y → Z} {dom' : Y → Prop} {ℓ' N' : Y → ℕ} (hG : Lin B C G dom' ℓ' N' k)
    (hF : Lin A B F dom ℓ N k) (hdom : ∀ x, dom x → dom' (F x)) (K : ℕ)
    (hℓ : ∀ x, dom x → ℓ' (F x) ≤ K * (ℓ x + 1)) (hN : ∀ x, dom x → N' (F x) ≤ K * (N x + 1)) :
    Lin A C (fun x => G (F x)) dom ℓ N k := by
  have hF' : Computes A B F dom (fun x => (K + 1) * (ℓ x + 1)) fun x => (N x + 1) * (ℓ x + 1) ^ k :=
    hF.weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun x _ => by rw [Nat.add_mul]; omega) fun _ _ => by omega
  refine (Computes.comp hG hF' hdom fun x hx => (hℓ x hx).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ K))).weaken ((K + 1) * (K + 1) ^ k + 1 + (K + 1))
    (fun _ h => h) (fun _ _ => rfl) (fun x _ => Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) fun x hx => ?_
  have h1 : (N' (F x) + 1) * (ℓ' (F x) + 1) ^ k ≤
      ((K + 1) * (K + 1) ^ k) * ((N x + 1) * (ℓ x + 1) ^ k) := by
    calc (N' (F x) + 1) * (ℓ' (F x) + 1) ^ k ≤
          ((K + 1) * (N x + 1)) * ((K + 1) * (ℓ x + 1)) ^ k :=
          Nat.mul_le_mul (by have := hN x hx; rw [Nat.add_mul]; omega)
            (Nat.pow_le_pow_left (by have := hℓ x hx; rw [Nat.add_mul]; omega) k)
      _ = _ := by rw [Nat.mul_pow]; ring
  generalize (N x + 1) * (ℓ x + 1) ^ k = T at *
  generalize (K + 1) * (K + 1) ^ k = M at *
  calc T + _ ≤ T + M * T := Nat.add_le_add_left h1 _
    _ = (M + 1) * T := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_succ _)

/-- After a function that takes constant time on all words. -/
theorem comp₀ {F : X → Y} {G : Y → Z} {dom' : Y → Prop} (hG : Computes B C G dom' (fun _ => 0) fun _ => 0)
    (hF : Lin A B F dom ℓ N k) (hdom : ∀ x, dom x → dom' (F x)) : Lin A C (fun x => G (F x)) dom ℓ N k :=
  comp (N' := fun _ => 0) (Lin.of_zero hG) hF hdom 0 (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

/-! ### Reading what is stored -/

theorem rew {F : X → Y} (ix : Fin B.words → Fin A.words)
    (h : ∀ x v s, dom x → A.Holds x v s → B.Holds (F x) (v ∘ ix) s) : Lin A B F dom ℓ N k :=
  of_zero (Computes.rewire ℓ ix h)

theorem id : Lin A A (fun x => x) dom ℓ N k := rew _root_.id fun _ _ _ _ h => h

/-- The object `x` is stored as its image under `F`. -/
theorem here {F : X → Y} : Lin (B.comap F) B F dom ℓ N k := rew _root_.id fun _ _ _ _ h => h

/-- Change the layout of the input. -/
theorem pre {F : X → Y} (hF : Lin A' B F dom ℓ N k) (h : Lin A A' (fun x => x) dom ℓ N k) :
    Lin A B F dom ℓ N k :=
  comp hF h (fun _ h => h) 1 (fun _ _ => by omega) fun _ _ => by omega

theorem left {F : X → Y} (hF : Lin A B F dom ℓ N k) : Lin (both A A') B F dom ℓ N k :=
  hF.pre (rew (B := A) (fun i => Fin.castAdd A'.words i) fun _ _ _ _ h => And.left h)

theorem right {F : X → Y} (hF : Lin A' B F dom ℓ N k) : Lin (both A A') B F dom ℓ N k :=
  hF.pre (rew (B := A') (fun i => Fin.natAdd A.words i) fun _ _ _ _ h => And.right h)

/-- Compute `G` first and store it. -/
theorem bring {F : X → Y} {G : X → Z} (hG : Lin A C G dom ℓ N k)
    (hF : Lin (both A (C.comap G)) B F dom ℓ N k) : Lin A B F dom ℓ N k := by
  have h : Lin A (both A (C.comap G)) (fun x => x) dom ℓ N k := by
    have h1 := (Lin.id (A := A) (dom := dom) (ℓ := ℓ) (N := N) (k := k)).pair hG
    exact Lin.comp₀ (B := A.prod C) (C := both A (C.comap G)) (dom' := fun y => ∃ x, y = (x, G x))
      (G := Prod.fst) (Computes.rewire _ _root_.id fun y v s hy hs => by
        obtain ⟨x, rfl⟩ := hy
        exact hs) h1 fun x _ => ⟨x, rfl⟩
  exact hF.pre h

theorem fst {F : X → Y × Z} (hF : Lin A (B.prod C) F dom ℓ N k) : Lin A B (fun x => (F x).1) dom ℓ N k :=
  comp₀ (B := B.prod C) (C := B) (dom' := fun _ => True) (G := Prod.fst)
    (Computes.rewire _ (fun i => Fin.castAdd C.words i) fun _ _ _ _ h => And.left h) hF
    fun _ _ => trivial

theorem snd {F : X → Y × Z} (hF : Lin A (B.prod C) F dom ℓ N k) : Lin A C (fun x => (F x).2) dom ℓ N k :=
  comp₀ (B := B.prod C) (C := C) (dom' := fun _ => True) (G := Prod.snd)
    (Computes.rewire _ (fun i => Fin.natAdd B.words i) fun _ _ _ _ h => And.right h) hF
    fun _ _ => trivial

/-- A function of the first part of the input. -/
theorem lift {F : X → Z} {dom' : X × Y → Prop} {N' : X × Y → ℕ} (hF : Lin A C F dom ℓ N k)
    (hd : ∀ p, dom' p → dom p.1) (hN : ∀ p, dom' p → N p.1 ≤ N' p) :
    Lin (A.prod B) C (fun p => F p.1) dom' (fun p => ℓ p.1) N' k :=
  comp hF (Lin.id (A := A.prod B)).fst hd 1 (fun _ _ => by omega) fun p hp => by have := hN p hp; omega

/-- A function of the first part of the input, with a small budget. -/
theorem lift₀ {F : X → Z} {dom' : X × Y → Prop} (hF : Lin A C F dom ℓ (fun _ => 0) k)
    (hd : ∀ p, dom' p → dom p.1) :
    Lin (A.prod B) C (fun p => F p.1) dom' (fun p => ℓ p.1) (fun _ => 0) k :=
  hF.lift hd fun _ _ => le_rfl

/-- A stored function of the first part of the input. -/
theorem liftT {F : X → Z} {dom' : X × Y → Prop} (hF : Lin A C F (fun _ => True) ℓ (fun _ => 0) k) :
    Lin (A.prod B) C (fun p => F p.1) dom' (fun p => ℓ p.1) (fun _ => 0) k :=
  hF.lift₀ fun _ _ => trivial

/-- One factor `ℓ` of the number of steps can be counted in the exponent. -/
theorem pull {F : X → Y} (h : Lin A B F dom ℓ (fun x => (N x + 1) * (ℓ x + 1)) k) :
    Lin A B F dom ℓ N (k + 1) := by
  refine h.weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x _ => ?_
  have h1 : 1 ≤ (N x + 1) * (ℓ x + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  calc ((N x + 1) * (ℓ x + 1) + 1) * (ℓ x + 1) ^ k ≤ (2 * ((N x + 1) * (ℓ x + 1))) * (ℓ x + 1) ^ k :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((N x + 1) * (ℓ x + 1) ^ (k + 1)) := by ring
    _ ≤ _ := by omega

/-- The second part of the input. -/
theorem arg {dom' : X × Y → Prop} {ℓ' N' : X × Y → ℕ} :
    Lin (A.prod B) B (fun p => p.2) dom' ℓ' N' k := (Lin.id (A := A.prod B)).snd

/-! ### Branches and constants -/

theorem natConst (n : ℕ) : Lin A .nat (fun _ => n) dom ℓ N k :=
  of_zero (Computes.const n (fun _ => n) (fun _ => rfl) dom ℓ)

theorem boolConst (b : Bool) : Lin A .bool (fun _ => b) dom ℓ N k :=
  of_zero (Computes.const b (fun _ => b.toNat) (fun _ => rfl) dom ℓ)

theorem nil : Lin A B.list (fun _ => []) dom ℓ N k :=
  of_zero (Computes.const (B := B.list) [] (fun _ => 0)
    (fun s => ⟨rfl, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩) dom ℓ)

theorem ite {c : X → Bool} {F G : X → Y} (hc : Lin A .bool c dom ℓ N k)
    (hF : Lin A B F (fun x => dom x ∧ c x = true) ℓ N k)
    (hG : Lin A B G (fun x => dom x ∧ c x = false) ℓ N k) :
    Lin A B (fun x => if c x then F x else G x) dom ℓ N k :=
  (Computes.ite hc hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- A branch on a decidable statement. -/
theorem dite {p : X → Prop} [DecidablePred p] {F G : X → Y}
    (hc : Lin A .bool (fun x => decide (p x)) dom ℓ N k)
    (hF : Lin A B F (fun x => dom x ∧ p x) ℓ N k) (hG : Lin A B G (fun x => dom x ∧ ¬p x) ℓ N k) :
    Lin A B (fun x => if p x then F x else G x) dom ℓ N k :=
  (hc.ite (hF.sub fun x h => ⟨h.1, of_decide_eq_true h.2⟩)
    (hG.sub fun x h => ⟨h.1, of_decide_eq_false h.2⟩)).congr (fun _ h => h) fun x _ => by
      by_cases h : p x <;> simp [h]

theorem some {F : X → Y} (hF : Lin A B F dom ℓ N k) :
    Lin A B.option (fun x => Option.some (F x)) dom ℓ N k :=
  comp₀ (dom' := fun _ => True) (TreeFast.some (TreeFast.id B _ _)) hF fun _ _ => trivial

theorem none : Lin A B.option (fun _ => Option.none) dom ℓ N k := of_zero TreeFast.none

/-! ### Comparisons and truth values -/

theorem lt {F G : X → ℕ} (hF : Lin A .nat F dom ℓ N k) (hG : Lin A .nat G dom ℓ N k) :
    Lin A .bool (fun x => decide (F x < G x)) dom ℓ N k :=
  comp₀ (F := fun x => (F x, G x)) (treeFast_lt _) (hF.pair hG) fun _ _ => trivial

theorem eq {F G : X → ℕ} (hF : Lin A .nat F dom ℓ N k) (hG : Lin A .nat G dom ℓ N k) :
    Lin A .bool (fun x => decide (F x = G x)) dom ℓ N k :=
  comp₀ (B := .prod .nat .nat) (F := fun x => (F x, G x)) (dom' := fun _ => True)
    (G := fun p : ℕ × ℕ => decide (p.1 = p.2))
    (TreeFast.eq (TreeFast.id (Layout.nat.prod .nat) _ _).fst (TreeFast.id (Layout.nat.prod .nat) _ _).snd)
    (hF.pair hG) fun _ _ => trivial

theorem not {c : X → Bool} (hc : Lin A .bool c dom ℓ N k) : Lin A .bool (fun x => !c x) dom ℓ N k :=
  comp₀ (dom' := fun _ => True) (TreeFast.id Layout.bool _ _).not hc fun _ _ => trivial

theorem and {c d : X → Bool} (hc : Lin A .bool c dom ℓ N k) (hd : Lin A .bool d dom ℓ N k) :
    Lin A .bool (fun x => c x && d x) dom ℓ N k :=
  comp₀ (B := .prod .bool .bool) (F := fun x => (c x, d x)) (dom' := fun _ => True)
    (G := fun p : Bool × Bool => p.1 && p.2)
    (TreeFast.and (TreeFast.id (Layout.bool.prod .bool) _ _).fst (TreeFast.id (Layout.bool.prod .bool) _ _).snd)
    (hc.pair hd) fun _ _ => trivial

/-! ### Arithmetic -/

/-- After an operation from `Program/Arithmetic.lean`: its time and its size are `O(ℓ)`. -/
theorem op {F : X → Y} {G : Y → Z} {dom' : Y → Prop} {bits time : Y → ℕ}
    (hG : Computes B C G dom' bits time) (hF : Lin A B F dom ℓ N (k + 1)) (hdom : ∀ x, dom x → dom' (F x))
    (hb : ∃ K, ∀ x, dom x → bits (F x) ≤ K * (ℓ x + 1)) (ht : ∀ y, dom' y → time y ≤ bits y) :
    Lin A C (fun x => G (F x)) dom ℓ N (k + 1) := by
  obtain ⟨K, hK⟩ := hb
  have h1 : Lin B C G dom' bits (fun _ => 0) (k + 1) := hG.weaken 1 (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => by omega) fun y hy => by
      have h2 : bits y + 1 ≤ (bits y + 1) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
      have := ht y hy
      change _ ≤ 1 * ((0 + 1) * (bits y + 1) ^ (k + 1) + 1)
      omega
  exact comp h1 hF hdom K hK fun _ _ => Nat.zero_le _

theorem bits₂_le {F G : X → ℕ} (hf : Bnd dom ℓ F) (hg : Bnd dom ℓ G) :
    ∃ K, ∀ x, dom x → bits₂ (F x, G x) ≤ K * (ℓ x + 1) := by
  obtain ⟨K, hK⟩ := hf.size_le
  obtain ⟨K', hK'⟩ := hg.size_le
  exact ⟨K + K', fun x hx => by rw [Nat.add_mul]; exact Nat.add_le_add (hK x hx) (hK' x hx)⟩

theorem add {F G : X → ℕ} (hF : Lin A .nat F dom ℓ N (k + 1)) (hG : Lin A .nat G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ F) (hg : Bnd dom ℓ G) : Lin A .nat (fun x => F x + G x) dom ℓ N (k + 1) :=
  op (F := fun x => (F x, G x)) computes_add (hF.pair hG) (fun _ _ => trivial) (bits₂_le hf hg)
    fun _ _ => Nat.zero_le _

theorem tsub {F G : X → ℕ} (hF : Lin A .nat F dom ℓ N (k + 1)) (hG : Lin A .nat G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ F) (hg : Bnd dom ℓ G) : Lin A .nat (fun x => F x - G x) dom ℓ N (k + 1) :=
  op (F := fun x => (F x, G x)) computes_sub (hF.pair hG) (fun _ _ => trivial) (bits₂_le hf hg)
    fun _ _ => Nat.zero_le _

theorem mul {F G : X → ℕ} (hF : Lin A .nat F dom ℓ N (k + 1)) (hG : Lin A .nat G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ F) (hg : Bnd dom ℓ G) : Lin A .nat (fun x => F x * G x) dom ℓ N (k + 1) :=
  op (F := fun x => (F x, G x)) computes_mul (hF.pair hG) (fun _ _ => trivial) (bits₂_le hf hg)
    fun _ _ => Nat.le_add_left _ _

theorem div {F G : X → ℕ} (hF : Lin A .nat F dom ℓ N (k + 1)) (hG : Lin A .nat G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ F) (hg : Bnd dom ℓ G) (h0 : ∀ x, dom x → 0 < G x) :
    Lin A .nat (fun x => F x / G x) dom ℓ N (k + 1) :=
  (op (F := fun x => (F x, G x)) computes_divMod (hF.pair hG) h0 (bits₂_le hf hg)
    fun _ _ => Nat.le_add_right _ _).fst

theorem size {F : X → ℕ} (hF : Lin A .nat F dom ℓ N (k + 1)) (hf : Bnd dom ℓ F) :
    Lin A .nat (fun x => Nat.size (F x)) dom ℓ N (k + 1) :=
  op computes_size hF (fun _ _ => trivial) hf.size_le fun _ _ => le_rfl

theorem shiftLeft {F G : X → ℕ} (hF : Lin A .nat F dom ℓ N (k + 1)) (hG : Lin A .nat G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ F) (hg : ∃ K, ∀ x, dom x → G x ≤ K * (ℓ x + 1)) :
    Lin A .nat (fun x => F x * 2 ^ G x) dom ℓ N (k + 1) := by
  obtain ⟨K, hK⟩ := hf.size_le
  obtain ⟨K', hK'⟩ := hg
  exact op (F := fun x => (F x, G x)) computes_shiftLeft (hF.pair hG) (fun _ _ => trivial)
    ⟨K + K', fun x hx => by rw [Nat.add_mul]; exact Nat.add_le_add (hK x hx) (hK' x hx)⟩
    fun _ _ => Nat.zero_le _

theorem shiftRight {F G : X → ℕ} (hF : Lin A .nat F dom ℓ N (k + 1)) (hG : Lin A .nat G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ F) (hg : Bnd dom ℓ G) : Lin A .nat (fun x => F x / 2 ^ G x) dom ℓ N (k + 1) :=
  op (F := fun x => (F x, G x)) computes_shiftRight (hF.pair hG) (fun _ _ => trivial) (bits₂_le hf hg)
    fun _ _ => Nat.zero_le _

/-- A case distinction on an optional object. -/
theorem cases {o : X → Option Y} {G : X → Z} {H : X × Y → Z} (y₀ : Y) (ho : Lin A B.option o dom ℓ N k)
    (hG : Lin A C G (fun x => dom x ∧ o x = Option.none) ℓ N k)
    (hH : Lin (A.prod B) C H (fun p => dom p.1 ∧ o p.1 = Option.some p.2) (fun p => ℓ p.1) (fun p => N p.1) k) :
    Lin A C (fun x => (o x).elim (G x) fun y => H (x, y)) dom ℓ N k := by
  have h1 : Lin A .bool (fun x => (o x).isSome) dom ℓ N k :=
    comp₀ (dom' := fun _ => True) (G := Option.isSome) (Computes.rewire (B := .bool) _ (fun _ => Fin.last B.words)
      fun o v s _ h => by
        refine Eq.trans h.1 ?_
        cases o <;> rfl) ho fun _ _ => trivial
  have h2 : Lin A B (fun x => (o x).getD y₀) (fun x => dom x ∧ (o x).isSome = true) ℓ N k :=
    comp₀ (dom' := fun o => o.isSome = true) (G := fun o => o.getD y₀) (Computes.rewire (B := B) _ Fin.castSucc
      fun o v s ho h => by
        obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 ho
        exact h.2 y rfl) (ho.sub fun _ h => h.1) fun _ h => h.2
  have h3 := comp (F := fun x => (x, (o x).getD y₀)) hH (Lin.id.pair h2) (fun x hx => ⟨hx.1, by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx.2
    change o x = Option.some ((o x).getD y₀)
    rw [hy]; rfl⟩) 1 (fun _ _ => by dsimp only; omega) fun _ _ => by dsimp only; omega
  refine (h1.ite h3 (hG.sub fun x hx => ⟨hx.1, by simpa using hx.2⟩)).congr (fun _ h => h) fun x _ => ?_
  cases h : o x <;> simp

theorem ofNat {F : X → ℕ} (hF : Lin A .nat F dom ℓ N (k + 1)) (hf : Bnd dom ℓ F) :
    Lin A .int (fun x => (F x : ℤ)) dom ℓ N (k + 1) :=
  op computes_ofNat hF (fun _ _ => trivial) hf.size_le fun _ _ => Nat.zero_le _

theorem toNat {F : X → ℤ} (hF : Lin A .int F dom ℓ N (k + 1)) (hf : Bnd dom ℓ fun x => (F x).natAbs) :
    Lin A .nat (fun x => (F x).natAbs) dom ℓ N (k + 1) :=
  op computes_natAbs hF (fun _ _ => trivial) hf.size_le fun _ _ => Nat.zero_le _

theorem neg {F : X → ℤ} (hF : Lin A .int F dom ℓ N (k + 1)) (hf : Bnd dom ℓ fun x => (F x).natAbs) :
    Lin A .int (fun x => -F x) dom ℓ N (k + 1) :=
  op computes_neg hF (fun _ _ => trivial) hf.size_le fun _ _ => Nat.zero_le _

theorem isNeg {F : X → ℤ} (hF : Lin A .int F dom ℓ N (k + 1)) (hf : Bnd dom ℓ fun x => (F x).natAbs) :
    Lin A .bool (fun x => decide (F x < 0)) dom ℓ N (k + 1) :=
  op computes_isNeg hF (fun _ _ => trivial) hf.size_le fun _ _ => Nat.zero_le _

theorem intBits₂_le {F G : X → ℤ} (hf : Bnd dom ℓ fun x => (F x).natAbs)
    (hg : Bnd dom ℓ fun x => (G x).natAbs) :
    ∃ K, ∀ x, dom x → intBits₂ (F x, G x) ≤ K * (ℓ x + 1) :=
  bits₂_le hf hg

theorem iadd {F G : X → ℤ} (hF : Lin A .int F dom ℓ N (k + 1)) (hG : Lin A .int G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ fun x => (F x).natAbs) (hg : Bnd dom ℓ fun x => (G x).natAbs) :
    Lin A .int (fun x => F x + G x) dom ℓ N (k + 1) :=
  op (F := fun x => (F x, G x)) computes_int_add (hF.pair hG) (fun _ _ => trivial) (intBits₂_le hf hg)
    fun _ _ => Nat.zero_le _

theorem isub {F G : X → ℤ} (hF : Lin A .int F dom ℓ N (k + 1)) (hG : Lin A .int G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ fun x => (F x).natAbs) (hg : Bnd dom ℓ fun x => (G x).natAbs) :
    Lin A .int (fun x => F x - G x) dom ℓ N (k + 1) :=
  op (F := fun x => (F x, G x)) computes_int_sub (hF.pair hG) (fun _ _ => trivial) (intBits₂_le hf hg)
    fun _ _ => Nat.zero_le _

theorem ilt {F G : X → ℤ} (hF : Lin A .int F dom ℓ N (k + 1)) (hG : Lin A .int G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ fun x => (F x).natAbs) (hg : Bnd dom ℓ fun x => (G x).natAbs) :
    Lin A .bool (fun x => decide (F x < G x)) dom ℓ N (k + 1) :=
  op (F := fun x => (F x, G x)) computes_int_lt (hF.pair hG) (fun _ _ => trivial) (intBits₂_le hf hg)
    fun _ _ => Nat.zero_le _

theorem imul {F G : X → ℤ} (hF : Lin A .int F dom ℓ N (k + 1)) (hG : Lin A .int G dom ℓ N (k + 1))
    (hf : Bnd dom ℓ fun x => (F x).natAbs) (hg : Bnd dom ℓ fun x => (G x).natAbs) :
    Lin A .int (fun x => F x * G x) dom ℓ N (k + 1) :=
  op (F := fun x => (F x, G x)) computes_int_mul (hF.pair hG) (fun _ _ => trivial) (intBits₂_le hf hg)
    fun _ _ => Nat.le_add_left _ _

/-! ### Lists -/

/-- Entry `i` of a list. -/
theorem get {l : X → List Y} {i : X → ℕ} (y₀ : Y) (hl : Lin A B.list l dom ℓ N k)
    (hi : Lin A .nat i dom ℓ N k) (h : ∀ x, dom x → i x < (l x).length) :
    Lin A B (fun x => (l x).getD (i x) y₀) dom ℓ N k :=
  (comp₀ (F := fun x => (l x, i x)) (Computes.get B y₀ _) (hl.pair hi) h).congr (fun _ h => h)
    fun _ _ => List.getD_eq_getElem?_getD ..

theorem length {l : X → List Y} (hl : Lin A B.list l dom ℓ N k) :
    Lin A .nat (fun x => (l x).length) dom ℓ N k :=
  comp₀ (Computes.length B _) hl fun _ _ => trivial

theorem drop {l : X → List Y} {i : X → ℕ} (hl : Lin A B.list l dom ℓ N k)
    (hi : Lin A .nat i dom ℓ N k) (h : ∀ x, dom x → i x ≤ (l x).length) :
    Lin A B.list (fun x => (l x).drop (i x)) dom ℓ N k :=
  comp₀ (F := fun x => (l x, i x)) (Computes.drop B _) (hl.pair hi) h

theorem take {l : X → List Y} {i : X → ℕ} (hl : Lin A B.list l dom ℓ N k)
    (hi : Lin A .nat i dom ℓ N k) (h : ∀ x, dom x → i x ≤ (l x).length) :
    Lin A B.list (fun x => (l x).take (i x)) dom ℓ N k :=
  comp₀ (F := fun x => (l x, i x)) (Computes.take B _) (hl.pair hi) h

/-- After a function whose time is linear in `len`. -/
theorem linear {F : X → Y} {G : Y → Z} {dom' : Y → Prop} {len : Y → ℕ}
    (hG : Computes B C G dom' (fun _ => 0) len) (hF : Lin A B F dom ℓ N k) (hdom : ∀ x, dom x → dom' (F x))
    (K : ℕ) (hlen : ∀ x, dom x → len (F x) ≤ K * (N x + 1)) : Lin A C (fun x => G (F x)) dom ℓ N k :=
  comp (N' := len) (hG.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => Nat.zero_le _)
    fun y _ => by
      rw [zero_add, one_pow]; omega) hF hdom K (fun _ _ => Nat.zero_le _) hlen

theorem range {n : X → ℕ} (hn : Lin A .nat n dom ℓ N k) (K : ℕ) (h : ∀ x, dom x → n x ≤ K * (N x + 1)) :
    Lin A Layout.nat.list (fun x => List.range (n x)) dom ℓ N k :=
  linear (Computes.range _) hn (fun _ _ => trivial) K h

theorem append {l l' : X → List Y} (hl : Lin A B.list l dom ℓ N k) (hl' : Lin A B.list l' dom ℓ N k)
    (K : ℕ) (h : ∀ x, dom x → (l x).length + (l' x).length ≤ K * (N x + 1)) :
    Lin A B.list (fun x => l x ++ l' x) dom ℓ N k :=
  linear (F := fun x => (l x, l' x)) (Computes.append B _) (hl.pair hl') (fun _ _ => trivial) K h

theorem reverse {l : X → List Y} (hl : Lin A B.list l dom ℓ N k)
    (K : ℕ) (h : ∀ x, dom x → (l x).length ≤ K * (N x + 1)) :
    Lin A B.list (fun x => (l x).reverse) dom ℓ N k :=
  linear (Computes.reverse B _) hl (fun _ _ => trivial) K h

theorem flatten {l : X → List (List Y)} (hl : Lin A B.list.list l dom ℓ N k) (K : ℕ)
    (h : ∀ x, dom x → (l x).length + (l x).flatten.length ≤ K * (N x + 1)) :
    Lin A B.list (fun x => (l x).flatten) dom ℓ N k :=
  linear (Computes.flatten B _) hl (fun _ _ => trivial) K h

theorem singleton {F : X → Y} (hF : Lin A B F dom ℓ N k) : Lin A B.list (fun x => [F x]) dom ℓ N k :=
  comp₀ (dom' := fun _ => True) (treeFast_singleton B _) hF fun _ _ => trivial

theorem sum_cost (l : List Y) (N' : Y → ℕ) (P : ℕ) (hP : 1 ≤ P) :
    (l.map fun y => (N' y + 1) * P + 1).sum ≤ 2 * ((l.map fun y => N' y + 1).sum * P) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have h1 : 1 ≤ (N' y + 1) * P := Nat.mul_pos (Nat.succ_pos _) hP
    have h2 : (N' y + 1 + (l.map fun y => N' y + 1).sum) * P =
      (N' y + 1) * P + (l.map fun y => N' y + 1).sum * P := Nat.add_mul _ _ _
    rw [h2]
    generalize (N' y + 1) * P = a at *
    omega

/-- The common part of the rules for `map` and `filterMap`. -/
theorem mapLike {l : X → List Y} {N' : X × Y → ℕ} {F : X × List Y → Z}
    (hl : Lin A B.list l dom ℓ N k)
    (hF : Computes (A.prod B.list) C F (fun p => ∀ y ∈ p.2, dom p.1 ∧ y ∈ l p.1) (fun p => ℓ p.1)
      fun p => (p.2.map fun y => (N' (p.1, y) + 1) * (ℓ p.1 + 1) ^ k + 1).sum)
    (K : ℕ) (hN : ∀ x, dom x → ((l x).map fun y => N' (x, y) + 1).sum ≤ K * (N x + 1)) :
    Lin A C (fun x => F (x, l x)) dom ℓ N k := by
  have h1 : Lin (A.prod B.list) C F (fun p => ∀ y ∈ p.2, dom p.1 ∧ y ∈ l p.1) (fun p => ℓ p.1)
      (fun p => (p.2.map fun y => N' (p.1, y) + 1).sum) k :=
    hF.weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun p _ => by
      refine (sum_cost p.2 (fun y => N' (p.1, y)) _ (Nat.one_le_pow _ _ (Nat.succ_pos _))).trans ?_
      refine Nat.mul_le_mul_left _ ?_
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_succ _)
  exact comp h1 (Lin.id.pair hl) (fun x hx y hy => ⟨hx, hy⟩) (K + 1)
    (fun x _ => by rw [Nat.add_mul]; dsimp only; omega)
    fun x hx => (hN x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

/-- Apply a function to every entry of a list. The cost of the entries is given by `N'`. -/
theorem map {l : X → List Y} {f : X × Y → Z} {N' : X × Y → ℕ} (hl : Lin A B.list l dom ℓ N k)
    (hf : Lin (A.prod B) C f (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => ℓ p.1) N' k) (K : ℕ)
    (hN : ∀ x, dom x → ((l x).map fun y => N' (x, y) + 1).sum ≤ K * (N x + 1)) :
    Lin A C.list (fun x => (l x).map fun y => f (x, y)) dom ℓ N k :=
  mapLike (F := fun p => p.2.map fun y => f (p.1, y)) hl
    (Computes.map hf (fun p => ℓ p.1) fun _ _ _ _ => le_rfl) K hN

theorem filterMap {l : X → List Y} {f : X × Y → Option Z} {N' : X × Y → ℕ} (hl : Lin A B.list l dom ℓ N k)
    (hf : Lin (A.prod B) C.option f (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => ℓ p.1) N' k) (K : ℕ)
    (hN : ∀ x, dom x → ((l x).map fun y => N' (x, y) + 1).sum ≤ K * (N x + 1)) :
    Lin A C.list (fun x => (l x).filterMap fun y => f (x, y)) dom ℓ N k :=
  mapLike (F := fun p => p.2.filterMap fun y => f (p.1, y)) hl
    (Computes.filterMap hf (fun p => ℓ p.1) fun _ _ _ _ => le_rfl) K hN

theorem sum_const (l : List Y) : (l.map fun _ => 0 + 1).sum = l.length := by simp

/-- `map` when all entries have a small budget. -/
theorem map' {l : X → List Y} {f : X × Y → Z} (hl : Lin A B.list l dom ℓ N k)
    (hf : Lin (A.prod B) C f (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => ℓ p.1) (fun _ => 0) k) (K : ℕ)
    (hN : ∀ x, dom x → (l x).length ≤ K * (N x + 1)) :
    Lin A C.list (fun x => (l x).map fun y => f (x, y)) dom ℓ N k :=
  map hl hf K fun x hx => by rw [sum_const]; exact hN x hx

theorem filterMap' {l : X → List Y} {f : X × Y → Option Z} (hl : Lin A B.list l dom ℓ N k)
    (hf : Lin (A.prod B) C.option f (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => ℓ p.1) (fun _ => 0) k)
    (K : ℕ) (hN : ∀ x, dom x → (l x).length ≤ K * (N x + 1)) :
    Lin A C.list (fun x => (l x).filterMap fun y => f (x, y)) dom ℓ N k :=
  filterMap hl hf K fun x hx => by rw [sum_const]; exact hN x hx

/-- The entries that satisfy `f`. -/
theorem filter {l : X → List Y} {f : X × Y → Bool} (hl : Lin A B.list l dom ℓ N k)
    (hf : Lin (A.prod B) .bool f (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => ℓ p.1) (fun _ => 0) k)
    (K : ℕ) (hN : ∀ x, dom x → (l x).length ≤ K * (N x + 1)) :
    Lin A B.list (fun x => (l x).filter fun y => f (x, y)) dom ℓ N k :=
  (filterMap' (f := fun p => if f p then Option.some p.2 else Option.none) hl
    (hf.ite arg.some none) K hN).congr (fun _ h => h) fun x _ => by
      rw [← List.filterMap_eq_filter]
      rfl

/-! ### Tables -/

end Lin

/-- The table with the entries `f 0, …, f (n - 1)`. -/
def tab (n : ℕ) (f : ℕ → Y) : List Y := (List.range n).map f

@[simp] theorem length_tab (n : ℕ) (f : ℕ → Y) : (tab n f).length = n := by simp [tab]

theorem getD_tab {n i : ℕ} (f : ℕ → Y) (y₀ : Y) (h : i < n) : (tab n f).getD i y₀ = f i := by
  simp [tab, List.getD_eq_getElem?_getD, h]

theorem mem_tab {n : ℕ} {f : ℕ → Y} {y : Y} : y ∈ tab n f ↔ ∃ i < n, f i = y := by simp [tab]

theorem tab_congr {n : ℕ} {f g : ℕ → Y} (h : ∀ i < n, f i = g i) : tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

namespace Lin

variable {A : Layout X} {B : Layout Y} {S : Layout σ} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ}

/-- Make a table. The cost of the entries is given by `N'`. -/
theorem table {n : X → ℕ} {f : X → ℕ → Y} {N' : X × ℕ → ℕ} (hn : Lin A .nat n dom ℓ N k)
    (hf : Lin (A.prod .nat) B (fun p => f p.1 p.2) (fun p => dom p.1 ∧ p.2 < n p.1) (fun p => ℓ p.1) N' k)
    (K : ℕ) (hK : ∀ x, dom x → n x ≤ K * (N x + 1))
    (hN : ∀ x, dom x → ((List.range (n x)).map fun y => N' (x, y) + 1).sum ≤ K * (N x + 1)) :
    Lin A B.list (fun x => tab (n x) (f x)) dom ℓ N k :=
  map (range hn K hK) (hf.sub fun _ h => ⟨h.1, List.mem_range.1 h.2⟩) K hN

theorem table' {n : X → ℕ} {f : X → ℕ → Y} (hn : Lin A .nat n dom ℓ N k)
    (hf : Lin (A.prod .nat) B (fun p => f p.1 p.2) (fun p => dom p.1 ∧ p.2 < n p.1) (fun p => ℓ p.1)
      (fun _ => 0) k)
    (K : ℕ) (hK : ∀ x, dom x → n x ≤ K * (N x + 1)) :
    Lin A B.list (fun x => tab (n x) (f x)) dom ℓ N k :=
  table hn hf K hK fun x hx => by rw [sum_const, List.length_range]; exact hK x hx

/-- Read a table. -/
theorem read {n : X → ℕ} {f : X → ℕ → Y} {i : X → ℕ} (y₀ : Y)
    (ht : Lin A B.list (fun x => tab (n x) (f x)) dom ℓ N k) (hi : Lin A .nat i dom ℓ N k)
    (h : ∀ x, dom x → i x < n x) : Lin A B (fun x => f x (i x)) dom ℓ N k :=
  (ht.get y₀ hi fun x hx => by rw [length_tab]; exact h x hx).congr (fun _ h => h)
    fun x hx => (getD_tab _ _ (h x hx)).symm

/-! ### Loops over a list -/

theorem foldCost_le {f : X × σ × Y → σ} {N' : X × σ × Y → ℕ} {t : X × σ × Y → ℕ} {Φ : σ → ℕ} {P K : ℕ}
    (hP : 1 ≤ P) (x : X) (ht : ∀ s y, t (x, s, y) = (N' (x, s, y) + 1) * P) :
    ∀ (l : List Y) (s : σ), (∀ p y q, l = p ++ y :: q →
      let s' := p.foldl (fun s y => f (x, s, y)) s
      N' (x, s', y) + 1 + Φ (f (x, s', y)) ≤ Φ s' + K) →
    foldCost f t x s l ≤ 2 * ((Φ s + K * l.length) * P)
  | [], _, _ => Nat.zero_le _
  | y :: l, s, h => by
    have h0 := h [] y l rfl
    dsimp only [List.foldl_nil] at h0
    have h1 := foldCost_le (N' := N') (Φ := Φ) (K := K) hP x ht l (f (x, s, y)) fun p y' q e =>
      h (y :: p) y' q (by rw [e]; rfl)
    change t (x, s, y) + 1 + foldCost f t x (f (x, s, y)) l ≤ _
    rw [ht]
    have h2 : 1 ≤ (N' (x, s, y) + 1) * P := Nat.mul_pos (Nat.succ_pos _) hP
    have h3 := Nat.mul_le_mul_right P (Nat.add_le_add_right h0 (K * l.length))
    rw [List.length_cons]
    have e1 : Φ s + K * (l.length + 1) = Φ s + K + K * l.length := by ring
    have e2 : (N' (x, s, y) + 1 + Φ (f (x, s, y)) + K * l.length) * P =
      (N' (x, s, y) + 1) * P + (Φ (f (x, s, y)) + K * l.length) * P := by ring
    rw [e1]
    rw [e2] at h3
    generalize (N' (x, s, y) + 1) * P = a at *
    generalize (Φ (f (x, s, y)) + K * l.length) * P = b at *
    omega

theorem foldDom_of {f : X × σ × Y → σ} {dom' : X × σ × Y → Prop} (x : X) : ∀ (l : List Y) (s : σ),
    (∀ p y q, l = p ++ y :: q → dom' (x, p.foldl (fun s y => f (x, s, y)) s, y)) → FoldDom f dom' x s l
  | [], _, _ => trivial
  | y :: l, s, h => ⟨h [] y l rfl, foldDom_of x l _ fun p y' q e => h (y :: p) y' q (by rw [e]; rfl)⟩

/-- A loop over a list. The potential `Φ` pays for the passes. -/
theorem fold {l : X → List Y} {s₀ : X → σ} {f : X × σ × Y → σ} {dom' : X × σ × Y → Prop}
    {N' : X × σ × Y → ℕ} (hs : Lin A S s₀ dom ℓ N k) (hl : Lin A B.list l dom ℓ N k)
    (hf : Lin (A.prod (S.prod B)) S f dom' (fun p => ℓ p.1) N' k) (Φ : X → σ → ℕ) (K K' : ℕ)
    (hstep : ∀ x, dom x → ∀ p y q, l x = p ++ y :: q →
      let s := p.foldl (fun s y => f (x, s, y)) (s₀ x)
      dom' (x, s, y) ∧ N' (x, s, y) + 1 + Φ x (f (x, s, y)) ≤ Φ x s + K)
    (h0 : ∀ x, dom x → Φ x (s₀ x) + K * (l x).length ≤ K' * (N x + 1)) :
    Lin A S (fun x => (l x).foldl (fun s y => f (x, s, y)) (s₀ x)) dom ℓ N k := by
  have h1 := Computes.foldl hf
  have h2 : Computes (A.prod (S.prod B.list)) S
      (fun p => p.2.2.foldl (fun s y => f (p.1, s, y)) p.2.1)
      (fun p => dom p.1 ∧ p.2 = (s₀ p.1, l p.1)) (fun p => ℓ p.1)
      (fun p => 2 * ((K' * (N p.1 + 1)) * (ℓ p.1 + 1) ^ k)) := by
    refine h1.weaken 1 ?_ (fun _ _ => rfl) (fun _ _ => by omega) ?_
    · rintro ⟨x, s, l'⟩ ⟨hx, e⟩
      change dom x at hx
      change (s, l') = (s₀ x, l x) at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact foldDom_of x _ _ fun p y q e => (hstep x hx p y q e).1
    · rintro ⟨x, s, l'⟩ ⟨hx, e⟩
      change dom x at hx
      change (s, l') = (s₀ x, l x) at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have h3 := foldCost_le (f := f) (N' := N') (Φ := Φ x) (K := K)
        (Nat.one_le_pow k (ℓ x + 1) (Nat.succ_pos _)) x
        (t := fun p => (N' p + 1) * (ℓ p.1 + 1) ^ k) (fun _ _ => rfl) (l x) (s₀ x)
        fun p y q e => (hstep x hx p y q e).2
      have h4 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right ((ℓ x + 1) ^ k) (h0 x hx))
      have h5 := h3.trans h4
      dsimp only at h5 ⊢
      omega
  have h3 : Lin (A.prod (S.prod B.list)) S (fun p => p.2.2.foldl (fun s y => f (p.1, s, y)) p.2.1)
      (fun p => dom p.1 ∧ p.2 = (s₀ p.1, l p.1)) (fun p => ℓ p.1) (fun p => N p.1) k :=
    h2.weaken (2 * K' + 1) (fun _ h => h) (fun _ _ => rfl)
      (fun _ _ => by rw [Nat.add_mul]; omega) fun p _ => by
        dsimp only
        have : 2 * (K' * (N p.1 + 1) * (ℓ p.1 + 1) ^ k) = 2 * K' * ((N p.1 + 1) * (ℓ p.1 + 1) ^ k) := by ring
        rw [this]
        exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact comp h3 (Lin.id.pair (hs.pair hl)) (fun x hx => ⟨hx, rfl⟩) 1 (fun _ _ => by dsimp only; omega)
    fun _ _ => by dsimp only; omega

/-- A loop over a list whose passes have a small budget. -/
theorem fold' {l : X → List Y} {s₀ : X → σ} {f : X × σ × Y → σ} {dom' : X × σ × Y → Prop}
    (hs : Lin A S s₀ dom ℓ N k) (hl : Lin A B.list l dom ℓ N k)
    (hf : Lin (A.prod (S.prod B)) S f dom' (fun p => ℓ p.1) (fun _ => 0) k) (K : ℕ)
    (hstep : ∀ x, dom x → ∀ p y q, l x = p ++ y :: q →
      dom' (x, p.foldl (fun s y => f (x, s, y)) (s₀ x), y))
    (h0 : ∀ x, dom x → (l x).length ≤ K * (N x + 1)) :
    Lin A S (fun x => (l x).foldl (fun s y => f (x, s, y)) (s₀ x)) dom ℓ N k :=
  fold hs hl hf (fun _ _ => 0) 1 K (fun x hx p y q e => ⟨hstep x hx p y q e, by omega⟩)
    fun x hx => by have := h0 x hx; omega

/-- The sum of a list of integers. The bound `b` is for all sums of first entries. -/
theorem sum {l : X → List ℤ} {b : X → ℕ} (hl : Lin A Layout.int.list l dom ℓ N (k + 1)) (hb : Bnd dom ℓ b)
    (hsum : ∀ x, dom x → ((l x).map Int.natAbs).sum ≤ b x) (K : ℕ)
    (h0 : ∀ x, dom x → (l x).length ≤ K * (N x + 1)) :
    Lin A .int (fun x => (l x).sum) dom ℓ N (k + 1) := by
  have habs : ∀ p : List ℤ, p.sum.natAbs ≤ (p.map Int.natAbs).sum := fun p => by
    induction p with
    | nil => simp
    | cons a p ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  let dom' : X × ℤ × ℤ → Prop := fun p => dom p.1 ∧ p.2.1.natAbs ≤ b p.1 ∧ p.2.2.natAbs ≤ b p.1
  have hb' : Bnd dom' (fun p => ℓ p.1) fun p => b p.1 := hb.lift (p := Prod.fst) fun _ h => h.1
  have h1 : Lin A .int (fun x => (l x).foldl (fun s y => s + y) 0) dom ℓ N (k + 1) := by
    refine fold' (S := .int) (B := .int) (dom' := dom') (f := fun p => p.2.1 + p.2.2) (s₀ := fun _ => (0 : ℤ))
      (of_zero (Computes.const (B := .int) 0 (fun _ => Cslib.WordRAM.Signed.encode 0) (fun _ => rfl) dom ℓ)) hl
      (arg.fst.iadd arg.snd (hb'.of_le fun _ h => h.2.1) (hb'.of_le fun _ h => h.2.2)) K ?_ h0
    intro x hx p y q e
    have h2 := hsum x hx
    rw [e, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h2
    refine ⟨hx, ?_, ?_⟩
    · have := habs p
      rw [List.sum_eq_foldl] at this
      change _ ≤ b x
      exact this.trans (by omega)
    · change y.natAbs ≤ b x; omega
  exact h1.congr (fun _ h => h) fun _ _ => List.sum_eq_foldl

/-- A fixed integer. -/
theorem intConst (z : ℤ) : Lin A .int (fun _ => z) dom ℓ N k :=
  of_zero (Computes.const (B := .int) z (fun _ => Cslib.WordRAM.Signed.encode z) (fun _ => rfl) dom ℓ)

end Lin

/-- The object `F x` can be read from some of the registers that store `x`. -/
def Has (A : Layout X) (C : Layout Z) (F : X → Z) : Prop :=
  ∃ ix : Fin C.words → Fin A.words, ∀ x v s, A.Holds x v s → C.Holds (F x) (v ∘ ix) s

namespace Has

variable {A A' : Layout X} {B : Layout Y} {C : Layout Z}

theorem here {F : X → Z} : Has (C.comap F) C F := ⟨_root_.id, fun _ _ _ h => h⟩

theorem self : Has A A fun x => x := ⟨_root_.id, fun _ _ _ h => h⟩

theorem left {F : X → Z} (h : Has A C F) : Has (both A A') C F := by
  obtain ⟨ix, h⟩ := h
  exact ⟨fun i => Fin.castAdd A'.words (ix i), fun x v s hs => h x _ s hs.1⟩

theorem right {F : X → Z} (h : Has A' C F) : Has (both A A') C F := by
  obtain ⟨ix, h⟩ := h
  exact ⟨fun i => Fin.natAdd A.words (ix i), fun x v s hs => h x _ s hs.2⟩

theorem arg : Has (A.prod B) B fun p => p.2 := ⟨fun i => Fin.natAdd A.words i, fun _ _ _ h => h.2⟩

/-- A function that does not depend on the second part. -/
theorem lift [Inhabited Y] {F : X × Y → Z} (h : Has A C fun x => F (x, default))
    (hF : ∀ x y, F (x, y) = F (x, default)) : Has (A.prod B) C F := by
  obtain ⟨ix, h⟩ := h
  exact ⟨fun i => Fin.castAdd B.words (ix i), fun x v s hs => hF x.1 x.2 ▸ h x.1 _ s hs.1⟩

theorem lin {F : X → Z} (h : Has A C F) {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} : Lin A C F dom ℓ N k := by
  obtain ⟨ix, h⟩ := h
  exact Lin.rew ix fun x v s _ hs => h x v s hs

end Has

/-- Find a stored function in the layout. -/
syntax "has" : tactic

macro_rules
  | `(tactic| has) => `(tactic| first
      | exact Has.here
      | exact Has.arg
      | (refine Has.left ?_; has)
      | (refine Has.right ?_; has)
      | (refine Has.lift ?_ (fun _ _ => rfl); has))

/-- Read a stored function. -/
macro "stored" : tactic => `(tactic| (refine Has.lin ?_; has))

end SplitProgram

end MinCostFlowRandomizedNearLinear
