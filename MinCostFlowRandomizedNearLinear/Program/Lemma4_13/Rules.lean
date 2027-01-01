module

public import MinCostFlowRandomizedNearLinear.Program.Arithmetic
public import MinCostFlowRandomizedNearLinear.Program.Arrays

/-!
# Lemma 4.13: rules with a fixed bound on the time

The steps of Algorithm 3 are functions of its input. All of them have the same bound `h` on the word size
and the same bound `t` on the time, up to constant factors. The rules here keep these bounds fixed, so they
do not add up times.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

variable {Γ X Y Z σ : Type*} {G : Layout Γ} {A : Layout X} {B : Layout Y} {C : Layout Z}
  {D : Γ → Prop} {h t : Γ → ℕ}

/-- The input itself. -/
theorem self : Computes G G (fun x => x) D h t :=
  (Computes.self G D h).weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

/-- Another name for the same function. -/
theorem congr {F F' : Γ → Y} (hF : Computes G B F D h t) (e : ∀ x, D x → F' x = F x) :
    Computes G B F' D h t :=
  hF.weaken 1 (fun _ h => h) e (fun _ _ => by omega) fun _ _ => by omega

/-- Fewer inputs. -/
theorem restrict {F : Γ → Y} {D' : Γ → Prop} (hF : Computes G B F D h t) (e : ∀ x, D' x → D x) :
    Computes G B F D' h t :=
  hF.weaken 1 e (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

/-- More time. -/
theorem slower {F : Γ → Y} {t' : Γ → ℕ} (hF : Computes G B F D h t) (K : ℕ)
    (e : ∀ x, D x → t x ≤ K * (t' x + 1)) : Computes G B F D h t' :=
  hF.weaken (K + 1) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by rw [Nat.add_mul]; omega)
    fun x hx => (e x hx).trans (Nat.mul_le_mul_right _ (by omega))

/-- The output is in the input registers. -/
theorem wire {F : X → Y} (ix : Fin B.words → Fin A.words)
    (e : ∀ x v s, A.Holds x v s → B.Holds (F x) (v ∘ ix) s) {D : X → Prop} {h t : X → ℕ} :
    Computes A B F D h t :=
  (Computes.rewire h ix fun x v s _ hx => e x v s hx).weaken 1 (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => by omega) fun _ _ => by omega

theorem pair {F : Γ → Y} {F' : Γ → Z} (hF : Computes G B F D h t) (hF' : Computes G C F' D h t) :
    Computes G (B.prod C) (fun x => (F x, F' x)) D h t :=
  (hF.pair hF').weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

/-- Apply a program to a computed value. -/
theorem app {F : Γ → X} {g : X → Y} {dom : X → Prop} {s' t' : X → ℕ} (hg : Computes A B g dom s' t')
    (hF : Computes G A F D h t) (hdom : ∀ x, D x → dom (F x)) (K : ℕ)
    (hs : ∀ x, D x → s' (F x) ≤ K * (h x + 1)) (ht : ∀ x, D x → t' (F x) ≤ K * (t x + 1)) :
    Computes G B (fun x => g (F x)) D h t := by
  have h₁ : Computes G A F D (fun x => (K + 1) * (h x + 1)) t := hF.weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun x _ => by
      have : h x + 1 ≤ (K + 1) * (h x + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega) fun _ _ => by omega
  refine (hg.comp h₁ hdom fun x hx => (hs x hx).trans (Nat.mul_le_mul_right _ (by omega))).weaken
    (K + 1) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_rfl) fun x hx => ?_
  have := ht x hx
  have e : (K + 1) * (t x + 1) = K * (t x + 1) + (t x + 1) := by ring
  omega

theorem fst {F : Γ → Y × Z} (hF : Computes G (B.prod C) F D h t) :
    Computes G B (fun x => (F x).1) D h t := by
  have h₁ : Computes (B.prod C) B Prod.fst (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    .rewire _ (Fin.castAdd _) fun _ _ _ _ h => h.1
  exact app h₁ hF (fun _ _ => trivial) 0 (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem snd {F : Γ → Y × Z} (hF : Computes G (B.prod C) F D h t) :
    Computes G C (fun x => (F x).2) D h t := by
  have h₁ : Computes (B.prod C) C Prod.snd (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    .rewire _ (Fin.natAdd _) fun _ _ _ _ h => h.2
  exact app h₁ hF (fun _ _ => trivial) 0 (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

/-- An object that is stored like its image under `f`. -/
theorem toComap {F : Γ → Z} {f : Z → Y} (hF : Computes G B (fun x => f (F x)) D h t) :
    Computes G (B.comap f) F D h t := hF

theorem ofComap {F : Γ → Z} {f : Z → Y} (hF : Computes G (B.comap f) F D h t) :
    Computes G B (fun x => f (F x)) D h t := hF

/-- A fixed number. -/
theorem num (c : ℕ) : Computes G .nat (fun _ => c) D h t :=
  (Computes.const (B := .nat) c (fun _ => c) (fun _ => rfl) D h).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

/-- A branch. -/
theorem ite {c : Γ → Bool} {F F' : Γ → Y} (hc : Computes G .bool c D h t)
    (hF : Computes G B F (fun x => D x ∧ c x = true) h t)
    (hF' : Computes G B F' (fun x => D x ∧ c x = false) h t) :
    Computes G B (fun x => if c x then F x else F' x) D h t :=
  (Computes.ite hc hF hF').weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- Compute a value once and keep it. -/
theorem memo {F : Γ → Y} {g : Γ × Y → Z} (hF : Computes G B F D h t)
    (hg : Computes (G.prod B) C g (fun x => D x.1 ∧ x.2 = F x.1) (fun x => h x.1) fun x => t x.1) :
    Computes G C (fun x => g (x, F x)) D h t :=
  (hF.bind hg fun _ hx => ⟨hx, rfl⟩).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by dsimp only; omega

/-! ## Arithmetic -/

theorem size_le {a e : ℕ} (ha : a ≤ 2 ^ e) : Nat.size a ≤ e + 1 :=
  Nat.size_le.2 (lt_of_le_of_lt ha (Nat.pow_lt_pow_right (by norm_num) (by omega)))

theorem intSize_le {a : ℤ} {e : ℕ} (ha : |a| ≤ 2 ^ e) : Nat.size a.natAbs ≤ e + 1 :=
  size_le (by zify; exact ha)

/-- The number `a x` has at most `K (h + 1)` binary digits. -/
def Small (D : Γ → Prop) (h : Γ → ℕ) (K : ℕ) (a : Γ → ℕ) : Prop :=
  ∀ x, D x → a x ≤ 2 ^ (K * (h x + 1))

/-- The integer `a x` has at most `K (h + 1)` binary digits. -/
def IntSmall (D : Γ → Prop) (h : Γ → ℕ) (K : ℕ) (a : Γ → ℤ) : Prop :=
  ∀ x, D x → |a x| ≤ 2 ^ (K * (h x + 1))

theorem bits_le {K K' h a b : ℕ} (ha : a ≤ K * (h + 1) + 1) (hb : b ≤ K' * (h + 1) + 1) :
    a + b ≤ (K + K' + 2) * (h + 1) := by
  have e : (K + K' + 2) * (h + 1) = K * (h + 1) + K' * (h + 1) + 2 * (h + 1) := by ring
  omega

section Numbers

variable {a b : Γ → ℕ} {u v : Γ → ℤ}

theorem add (ha : Computes G .nat a D h t) (hb : Computes G .nat b D h t) {K K' : ℕ}
    (sa : Small D h K a) (sb : Small D h K' b) : Computes G .nat (fun x => a x + b x) D h t :=
  app computes_add (pair ha hb) (fun _ _ => trivial) (K + K' + 2)
    (fun x hx => bits_le (size_le (sa x hx)) (size_le (sb x hx))) fun _ _ => Nat.zero_le _

theorem sub (ha : Computes G .nat a D h t) (hb : Computes G .nat b D h t) {K K' : ℕ}
    (sa : Small D h K a) (sb : Small D h K' b) : Computes G .nat (fun x => a x - b x) D h t :=
  app computes_sub (pair ha hb) (fun _ _ => trivial) (K + K' + 2)
    (fun x hx => bits_le (size_le (sa x hx)) (size_le (sb x hx))) fun _ _ => Nat.zero_le _

theorem lt (ha : Computes G .nat a D h t) (hb : Computes G .nat b D h t) {K K' : ℕ}
    (sa : Small D h K a) (sb : Small D h K' b) :
    Computes G .bool (fun x => decide (a x < b x)) D h t :=
  app computes_lt (pair ha hb) (fun _ _ => trivial) (K + K' + 2)
    (fun x hx => bits_le (size_le (sa x hx)) (size_le (sb x hx))) fun _ _ => Nat.zero_le _

theorem eq (ha : Computes G .nat a D h t) (hb : Computes G .nat b D h t) {K K' : ℕ}
    (sa : Small D h K a) (sb : Small D h K' b) :
    Computes G .bool (fun x => decide (a x = b x)) D h t :=
  app computes_eq (pair ha hb) (fun _ _ => trivial) (K + K' + 2)
    (fun x hx => bits_le (size_le (sa x hx)) (size_le (sb x hx))) fun _ _ => Nat.zero_le _

/-- A shift to the left. The shift is `O(h)`. -/
theorem shl (ha : Computes G .nat a D h t) (hb : Computes G .nat b D h t) {K K' : ℕ}
    (sa : Small D h K a) (sb : ∀ x, D x → b x ≤ K' * (h x + 1)) :
    Computes G .nat (fun x => a x * 2 ^ b x) D h t :=
  app computes_shiftLeft (pair ha hb) (fun _ _ => trivial) (K + K' + 2)
    (fun x hx => bits_le (size_le (sa x hx)) ((sb x hx).trans (by omega))) fun _ _ => Nat.zero_le _

theorem shr (ha : Computes G .nat a D h t) (hb : Computes G .nat b D h t) {K K' : ℕ}
    (sa : Small D h K a) (sb : Small D h K' b) :
    Computes G .nat (fun x => a x / 2 ^ b x) D h t :=
  app computes_shiftRight (pair ha hb) (fun _ _ => trivial) (K + K' + 2)
    (fun x hx => bits_le (size_le (sa x hx)) (size_le (sb x hx))) fun _ _ => Nat.zero_le _

/-- The number of binary digits. It takes `O(h)` operations. -/
theorem size (ha : Computes G .nat a D h t) {K : ℕ} (sa : Small D h K a) (K' : ℕ)
    (ht : ∀ x, D x → h x + 1 ≤ K' * (t x + 1)) : Computes G .nat (fun x => Nat.size (a x)) D h t := by
  have e : ∀ x, D x → Nat.size (a x) ≤ (K + 1) * (h x + 1) := fun x hx => by
    have := size_le (sa x hx)
    have e : (K + 1) * (h x + 1) = K * (h x + 1) + (h x + 1) := by ring
    omega
  have hle : K + 1 ≤ (K + 1) * (K' + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine app computes_size ha (fun _ _ => trivial) ((K + 1) * (K' + 1))
    (fun x hx => (e x hx).trans (Nat.mul_le_mul_right _ hle)) fun x hx => (e x hx).trans ?_
  calc (K + 1) * (h x + 1) ≤ (K + 1) * (K' * (t x + 1)) := Nat.mul_le_mul_left _ (ht x hx)
    _ ≤ (K + 1) * ((K' + 1) * (t x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

theorem ofNat (ha : Computes G .nat a D h t) {K : ℕ} (sa : Small D h K a) :
    Computes G .int (fun x => (a x : ℤ)) D h t :=
  app computes_ofNat ha (fun _ _ => trivial) (K + 0 + 2)
    (fun x hx => (Nat.le_add_right _ 0).trans (bits_le (size_le (sa x hx)) (Nat.zero_le _)))
    fun _ _ => Nat.zero_le _

theorem natAbs (hu : Computes G .int u D h t) {K : ℕ} (su : IntSmall D h K u) :
    Computes G .nat (fun x => (u x).natAbs) D h t :=
  app computes_natAbs hu (fun _ _ => trivial) (K + 0 + 2)
    (fun x hx => (Nat.le_add_right _ 0).trans (bits_le (intSize_le (su x hx)) (Nat.zero_le _)))
    fun _ _ => Nat.zero_le _

theorem isNeg (hu : Computes G .int u D h t) {K : ℕ} (su : IntSmall D h K u) :
    Computes G .bool (fun x => decide (u x < 0)) D h t :=
  app computes_isNeg hu (fun _ _ => trivial) (K + 0 + 2)
    (fun x hx => (Nat.le_add_right _ 0).trans (bits_le (intSize_le (su x hx)) (Nat.zero_le _)))
    fun _ _ => Nat.zero_le _

theorem neg (hu : Computes G .int u D h t) {K : ℕ} (su : IntSmall D h K u) :
    Computes G .int (fun x => -u x) D h t :=
  app computes_neg hu (fun _ _ => trivial) (K + 0 + 2)
    (fun x hx => (Nat.le_add_right _ 0).trans (bits_le (intSize_le (su x hx)) (Nat.zero_le _)))
    fun _ _ => Nat.zero_le _

theorem intAdd (hu : Computes G .int u D h t) (hv : Computes G .int v D h t) {K K' : ℕ}
    (su : IntSmall D h K u) (sv : IntSmall D h K' v) : Computes G .int (fun x => u x + v x) D h t :=
  app computes_int_add (pair hu hv) (fun _ _ => trivial) (K + K' + 2)
    (fun x hx => bits_le (intSize_le (su x hx)) (intSize_le (sv x hx))) fun _ _ => Nat.zero_le _

theorem intSub (hu : Computes G .int u D h t) (hv : Computes G .int v D h t) {K K' : ℕ}
    (su : IntSmall D h K u) (sv : IntSmall D h K' v) : Computes G .int (fun x => u x - v x) D h t :=
  app computes_int_sub (pair hu hv) (fun _ _ => trivial) (K + K' + 2)
    (fun x hx => bits_le (intSize_le (su x hx)) (intSize_le (sv x hx))) fun _ _ => Nat.zero_le _

theorem intShl (hu : Computes G .int u D h t) (hb : Computes G .nat b D h t) {K K' : ℕ}
    (su : IntSmall D h K u) (sb : ∀ x, D x → b x ≤ K' * (h x + 1)) :
    Computes G .int (fun x => u x * 2 ^ b x) D h t :=
  app computes_int_shiftLeft (pair hu hb) (fun _ _ => trivial) (K + K' + 2)
    (fun x hx => bits_le (intSize_le (su x hx)) ((sb x hx).trans (by omega))) fun _ _ => Nat.zero_le _

end Numbers

/-! ## Lists -/

/-- Entry `i` of a list. -/
theorem get {l : Γ → List Y} {i : Γ → ℕ} (hl : Computes G B.list l D h t)
    (hi : Computes G .nat i D h t) (y₀ : Y) (hlt : ∀ x, D x → i x < (l x).length) :
    Computes G B (fun x => (l x).getD (i x) y₀) D h t :=
  congr (app (Computes.get B y₀ fun _ => 0) (pair hl hi) hlt 0 (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _) fun _ _ => List.getD_eq_getElem?_getD ..

theorem length {l : Γ → List Y} (hl : Computes G B.list l D h t) :
    Computes G .nat (fun x => (l x).length) D h t :=
  app (Computes.length B fun _ => 0) hl (fun _ _ => trivial) 0 (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

theorem sum_const_le {l : List Y} {f : Y → ℕ} {c : ℕ} (hf : ∀ y ∈ l, f y ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  have := List.sum_le_length_nsmul (l.map f) c fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact hf y hy
  simpa using this

/-- Apply a function to every entry of a list, in time `u` for each entry. -/
theorem map {l : Γ → List Y} {f : Γ × Y → Z} {u : Γ → ℕ} (hl : Computes G B.list l D h t)
    (hf : Computes (G.prod B) C f (fun x => D x.1 ∧ x.2 ∈ l x.1) (fun x => h x.1) fun x => u x.1)
    (K : ℕ) (ht : ∀ x, D x → (l x).length * (u x + 1) ≤ K * (t x + 1)) :
    Computes G C.list (fun x => (l x).map fun y => f (x, y)) D h t :=
  app (Computes.map hf (fun x => h x.1) fun _ _ _ _ => le_rfl) (pair self hl)
    (fun _ hx _ hy => ⟨hx, hy⟩) (K + 1) (fun x _ => by dsimp only; rw [Nat.add_mul]; omega) fun x hx =>
      (sum_const_le fun _ _ => le_rfl).trans ((ht x hx).trans (Nat.mul_le_mul_right _ (by omega)))

/-- The list of the values `f (x, i)` for `i < n x`. -/
theorem mapRange {n : Γ → ℕ} {f : Γ × ℕ → Z} {u : Γ → ℕ} (hn : Computes G .nat n D h t)
    (hf : Computes (G.prod .nat) C f (fun x => D x.1 ∧ x.2 < n x.1) (fun x => h x.1) fun x => u x.1)
    (K : ℕ) (ht : ∀ x, D x → n x * (u x + 1) ≤ K * (t x + 1)) :
    Computes G C.list (fun x => (List.range (n x)).map fun i => f (x, i)) D h t := by
  refine map (u := u) (app (Computes.range fun _ => 0) hn (fun _ _ => trivial) K
    (fun _ _ => Nat.zero_le _) fun x hx => ?_) (restrict hf fun x hx => ⟨hx.1, List.mem_range.1 hx.2⟩) K
    fun x hx => by rw [List.length_range]; exact ht x hx
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (ht x hx)

/-- A list of lists, one after the other. -/
theorem flatten {l : Γ → List (List Y)} (hl : Computes G B.list.list l D h t) (K : ℕ)
    (ht : ∀ x, D x → (l x).length + (l x).flatten.length ≤ K * (t x + 1)) :
    Computes G B.list (fun x => (l x).flatten) D h t :=
  app (Computes.flatten B fun _ => 0) hl (fun _ _ => trivial) K (fun _ _ => Nat.zero_le _) ht

/-- A loop over a list. The state satisfies `I x s l` when the entries `l` are left. -/
theorem fold {S : Layout σ} {l : Γ → List Y} {s₀ : Γ → σ} {f : Γ × σ × Y → σ} {u : Γ → ℕ}
    (I : Γ → σ → List Y → Prop) (hl : Computes G B.list l D h t) (hs : Computes G S s₀ D h t)
    (hf : Computes (G.prod (S.prod B)) S f (fun x => D x.1 ∧ ∃ l', I x.1 x.2.1 (x.2.2 :: l'))
      (fun x => h x.1) fun x => u x.1)
    (h₀ : ∀ x, D x → I x (s₀ x) (l x))
    (hI : ∀ x s y l, D x → I x s (y :: l) → I x (f (x, s, y)) l)
    (K : ℕ) (ht : ∀ x, D x → (l x).length * (u x + 1) ≤ K * (t x + 1)) :
    Computes G S (fun x => (l x).foldl (fun s y => f (x, s, y)) (s₀ x)) D h t :=
  app (Computes.fold_of hf (fun x s l => D x ∧ I x s l) (fun x _ l => l.length * (u x + 1))
    (fun x s y l hx => ⟨⟨hx.1, l, hx.2⟩, hx.1, hI x s y l hx.1 hx.2⟩)
    fun x s y l _ => by rw [List.length_cons]; dsimp only; ring_nf; omega)
    (pair self (pair hs hl)) (fun x hx => ⟨hx, h₀ x hx⟩) (K + 1)
    (fun x _ => by dsimp only; rw [Nat.add_mul]; omega)
    fun x hx => (ht x hx).trans (Nat.mul_le_mul_right _ (by omega))

end MinCostFlowRandomizedNearLinear.Lemma4_13
