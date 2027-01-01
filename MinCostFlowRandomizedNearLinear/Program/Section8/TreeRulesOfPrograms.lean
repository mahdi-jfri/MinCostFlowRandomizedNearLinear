module

public import MinCostFlowRandomizedNearLinear.Program.Arithmetic
public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Fast

/-!
# Helpers for Lemma 8.29: building programs from their parts

All parts of a program are functions of the same input `x`, with the same bounds `size x` and `T x`. So each
rule of `Program/Rules.lean` gets a form in which the bounds do not change. The number `K` is the constant
factor that is lost.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

variable {X Y Z W σ : Type*} {A : Layout X} {B : Layout Y} {C : Layout Z} {D : Layout W} {S : Layout σ}
  {dom : X → Prop} {size T : X → ℕ}

theorem le_mul_succ (a : ℕ) {K : ℕ} (h : 1 ≤ K) : a ≤ K * (a + 1) :=
  (Nat.le_succ a).trans (Nat.le_mul_of_pos_left _ h)

/-- Fewer inputs, and another formula for the function. -/
theorem congr {F F' : X → Y} {dom' : X → Prop} (h : Computes A B F dom size T)
    (hdom : ∀ x, dom' x → dom x) (hF : ∀ x, dom' x → F' x = F x) : Computes A B F' dom' size T :=
  h.weaken 1 hdom hF (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl

/-- A larger time bound. -/
theorem mono {F : X → Y} {T' : X → ℕ} (K : ℕ) (h : Computes A B F dom size T)
    (hT : ∀ x, dom x → T x ≤ K * (T' x + 1)) : Computes A B F dom size T' :=
  h.weaken (K + 1) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_mul_succ _ (Nat.succ_pos _))
    fun x hx => (hT x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

theorem ofFast {F : X → Y} (h : TreeFast A B F dom size) : Computes A B F dom size T :=
  mono 0 h fun _ _ => Nat.zero_le _

/-- A program is applied to a part. -/
theorem app {F : X → Y} {G : Y → Z} {dom' : Y → Prop} {size' time' : Y → ℕ} (K : ℕ)
    (hG : Computes B C G dom' size' time') (hF : Computes A B F dom size T)
    (hdom : ∀ x, dom x → dom' (F x)) (hsize : ∀ x, dom x → size' (F x) ≤ K * (size x + 1))
    (htime : ∀ x, dom x → time' (F x) ≤ K * (T x + 1)) :
    Computes A C (fun x => G (F x)) dom size T := by
  have h1 : Computes A B F dom (fun x => (K + 1) * (size x + 1)) T :=
    hF.weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun x _ => by have := le_mul_succ (size x) (Nat.le_add_left 1 K); omega) fun _ _ => le_mul_succ _ le_rfl
  refine (Computes.comp hG h1 hdom fun x hx =>
    (hsize x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))).weaken (K + 1) (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => le_rfl) fun x hx => ?_
  have := htime x hx
  have h2 : (K + 1) * (T x + 1) = K * (T x + 1) + (T x + 1) := by ring
  omega

theorem pair {F : X → Y} {G : X → Z} (hF : Computes A B F dom size T) (hG : Computes A C G dom size T) :
    Computes A (B.prod C) (fun x => (F x, G x)) dom size T :=
  mono 2 (Computes.pair hF hG) fun _ _ => by omega

theorem ite {c : X → Bool} {F G : X → Y} (hc : Computes A .bool c dom size T)
    (hF : Computes A B F (fun x => dom x ∧ c x = true) size T)
    (hG : Computes A B G (fun x => dom x ∧ c x = false) size T) :
    Computes A B (fun x => if c x then F x else G x) dom size T :=
  mono 2 (Computes.ite hc hF hG) fun _ _ => by omega

theorem ite' {c : X → Bool} {F G : X → Y} (hc : Computes A .bool c dom size T)
    (hF : Computes A B F dom size T) (hG : Computes A B G dom size T) :
    Computes A B (fun x => if c x then F x else G x) dom size T :=
  ite hc (congr hF (fun _ h => h.1) fun _ _ => rfl) (congr hG (fun _ h => h.1) fun _ _ => rfl)

theorem self : Computes A A (fun x => x) dom size T := ofFast (TreeFast.id _ _ _)

theorem fst {F : X → Y × Z} (h : Computes A (B.prod C) F dom size T) :
    Computes A B (fun x => (F x).1) dom size T :=
  app (G := Prod.fst) (dom' := fun _ => True) 0
    (Computes.rewire (A := B.prod C) (B := B) (fun _ => 0) (fun i => Fin.castAdd C.words i)
      fun _ _ _ _ h => And.left h) h (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem snd {F : X → Y × Z} (h : Computes A (B.prod C) F dom size T) :
    Computes A C (fun x => (F x).2) dom size T :=
  app (G := Prod.snd) (dom' := fun _ => True) 0
    (Computes.rewire (A := B.prod C) (B := C) (fun _ => 0) (fun i => Fin.natAdd B.words i)
      fun _ _ _ _ h => And.right h) h (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

/-- The same words store another object. -/
theorem relabel {A' : Layout Z} {F : X → Y} (g : Y → Z) (e : A'.words = B.words)
    (h : Computes A B F dom size T)
    (hg : ∀ x, dom x → ∀ v s, B.Holds (F x) v s → A'.Holds (g (F x)) (v ∘ Fin.cast e) s) :
    Computes A A' (fun x => g (F x)) dom size T :=
  app (G := g) (dom' := fun y => ∃ x, dom x ∧ y = F x) 0
    (Computes.rewire (fun _ => 0) (Fin.cast e) fun y v s hy h => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact hg x hx v s h) h (fun x hx => ⟨x, hx, rfl⟩) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

/-- A part that does not use the second input. -/
theorem lift {F : X → Z} {dom' : X × Y → Prop} (h : Computes A C F dom size T)
    (hdom : ∀ p, dom' p → dom p.1) :
    Computes (A.prod B) C (fun p => F p.1) dom' (fun p => size p.1) (fun p => T p.1) :=
  app (G := F) (F := Prod.fst) 1 h (fst self) hdom (fun _ _ => le_mul_succ _ le_rfl) fun _ _ =>
    le_mul_succ _ le_rfl

/-- The second program uses the result of the first one. -/
theorem bind {F : X → Y} {G : X × Y → Z} (hF : Computes A B F dom size T)
    (hG : Computes (A.prod B) C G (fun p => dom p.1 ∧ p.2 = F p.1) (fun p => size p.1) fun p => T p.1) :
    Computes A C (fun x => G (x, F x)) dom size T :=
  mono 2 (Computes.bind hF hG fun _ hx => ⟨hx, rfl⟩) fun x _ => by
    change T x + T x ≤ _
    omega

/-- Apply a function to all entries of a list. The times `t` are added. -/
theorem map {l : X → List Y} {f : X × Y → Z} {t : X × Y → ℕ} (K : ℕ)
    (hl : Computes A B.list l dom size T)
    (hf : Computes (A.prod B) C f (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => size p.1) t)
    (ht : ∀ x, dom x → ((l x).map fun y => t (x, y) + 1).sum ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (l x).map fun y => f (x, y)) dom size T :=
  app (F := fun x => (x, l x)) (G := fun q => q.2.map fun y => f (q.1, y)) (K + 1)
    (Computes.map hf (fun q => size q.1) fun _ _ _ _ => le_rfl) (pair self hl) (fun _ hx _ hy => ⟨hx, hy⟩)
    (fun _ _ => le_mul_succ _ (Nat.succ_pos K))
    fun x hx => (ht x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

/-- Apply a function to all entries of a list, with the same time bound `u x` for each of them. -/
theorem map' {l : X → List Y} {f : X × Y → Z} {u : X → ℕ} (K : ℕ)
    (hl : Computes A B.list l dom size T)
    (hf : Computes (A.prod B) C f (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => size p.1) fun p => u p.1)
    (ht : ∀ x, dom x → (l x).length * (u x + 1) ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (l x).map fun y => f (x, y)) dom size T :=
  map K hl hf fun x hx => by
    simpa [List.map_const', List.sum_replicate] using ht x hx

theorem foldCost_le {f : X × σ × Y → σ} {t : X × σ × Y → ℕ} (x : X) (u : ℕ)
    (h : ∀ s y, t (x, s, y) ≤ u) (l : List Y) (s : σ) : foldCost f t x s l ≤ l.length * (u + 1) := by
  induction l generalizing s with
  | nil => simp [foldCost]
  | cons y l ih =>
    have h1 := h s y
    have h2 := ih (f (x, s, y))
    have h3 : (l.length + 1) * (u + 1) = l.length * (u + 1) + (u + 1) := by ring
    simp only [foldCost, List.length_cons]
    omega

theorem foldDom_of {f : X × σ × Y → σ} {d : X × σ × Y → Prop} (x : X) (l : List Y) (s : σ)
    (h : ∀ l₁ y l₂, l = l₁ ++ y :: l₂ → d (x, l₁.foldl (fun s y => f (x, s, y)) s, y)) :
    FoldDom f d x s l := by
  induction l generalizing s with
  | nil => trivial
  | cons y l ih =>
    refine ⟨h [] y l rfl, ih _ fun l₁ y' l₂ hl => ?_⟩
    have := h (y :: l₁) y' l₂ (by rw [hl]; rfl)
    simpa using this

/-- A loop over a list. Each pass takes time `u x`. The passes start in `d`. -/
theorem fold {l : X → List Y} {i : X → σ} {f : X × σ × Y → σ} {d : X × σ × Y → Prop} {u : X → ℕ} (K : ℕ)
    (hl : Computes A B.list l dom size T) (hi : Computes A S i dom size T)
    (hf : Computes (A.prod (S.prod B)) S f d (fun p => size p.1) fun p => u p.1)
    (hd : ∀ x, dom x → ∀ l₁ y l₂, l x = l₁ ++ y :: l₂ →
      d (x, l₁.foldl (fun s y => f (x, s, y)) (i x), y))
    (ht : ∀ x, dom x → (l x).length * (u x + 1) ≤ K * (T x + 1)) :
    Computes A S (fun x => (l x).foldl (fun s y => f (x, s, y)) (i x)) dom size T :=
  app (F := fun x => (x, i x, l x)) (G := fun q => q.2.2.foldl (fun s y => f (q.1, s, y)) q.2.1) (K + 1)
    (Computes.foldl hf) (pair self (pair hi hl)) (fun x hx => foldDom_of x _ _ (hd x hx))
    (fun _ _ => le_mul_succ _ (Nat.succ_pos K))
    fun x hx => (foldCost_le x (u x) (fun _ _ => le_rfl) _ _).trans
      ((ht x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K)))

/-! ## Optional objects -/

theorem isSome {o : X → Option Y} (h : Computes A B.option o dom size T) :
    Computes A .bool (fun x => (o x).isSome) dom size T :=
  app (B := B.option) (G := fun o : Option Y => o.isSome) (dom' := fun _ => True) 0
    (Computes.rewire (A := B.option) (B := .bool) (fun _ => 0) (fun _ => Fin.last B.words)
      fun o v s _ h => by
        change v (Fin.last B.words) = _
        rw [h.1]
        cases o <;> rfl) h (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem optionGetD {o : X → Option Y} {y : X → Y} (h : Computes A B.option o dom size T)
    (hy : Computes A B y dom size T) : Computes A B (fun x => (o x).getD (y x)) dom size T := by
  refine congr (ite (isSome h) (F := fun x => (o x).getD (y x)) ?_ (congr hy (fun _ h => h.1) fun _ _ => rfl))
    (fun _ h => h) fun x _ => ?_
  · have h1 : Computes A (B.option.prod B) (fun x => (o x, y x)) (fun x => dom x ∧ (o x).isSome = true)
        size T := congr (pair h hy) (fun _ h => h.1) fun _ _ => rfl
    exact app (F := fun x => (o x, y x)) (G := fun p : Option Y × Y => p.1.getD p.2)
      (dom' := fun p => p.1.isSome = true) 0
      (Computes.rewire (A := B.option.prod B) (B := B) (fun _ => 0)
        (fun i => Fin.castAdd B.words i.castSucc) fun p v s hp h => by
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hp
          rw [hz]
          exact h.1.2 z hz) h1 (fun _ h => h.2) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  · cases o x <;> rfl

theorem someOf {y : X → Y} (h : Computes A B y dom size T) :
    Computes A B.option (fun x => some (y x)) dom size T :=
  relabel (A' := B.option) (fun q : Y × ℕ => some q.1) rfl (pair h (ofFast (TreeFast.natConst 1)))
    fun _ _ _ _ h => ⟨h.2, fun _ hy => by cases hy; exact h.1⟩

theorem noneOf : Computes A B.option (fun _ => none) dom size T :=
  ofFast (Computes.const (B := B.option) none (fun _ => 0) (fun _ => ⟨rfl, fun _ hy => by simp at hy⟩) _ _)

/-! ## Lists -/

theorem get {l : X → List Y} {i : X → ℕ} (y₀ : Y) (hl : Computes A B.list l dom size T)
    (hi : Computes A .nat i dom size T) (h : ∀ x, dom x → i x < (l x).length) :
    Computes A B (fun x => (l x).getD (i x) y₀) dom size T :=
  congr (app (F := fun x => (l x, i x)) 0 (Computes.get B y₀ fun _ => 0) (pair hl hi) h
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _) (fun _ h => h) fun _ _ => by
      rw [List.getD_eq_getElem?_getD]

theorem length {l : X → List Y} (hl : Computes A B.list l dom size T) :
    Computes A .nat (fun x => (l x).length) dom size T :=
  app (G := List.length) 0 (Computes.length B fun _ => 0) hl (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

theorem range {n : X → ℕ} (K : ℕ) (hn : Computes A .nat n dom size T)
    (h : ∀ x, dom x → n x ≤ K * (T x + 1)) :
    Computes A Layout.nat.list (fun x => List.range (n x)) dom size T :=
  app (G := List.range) K (Computes.range fun _ => 0) hn (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) h

theorem append {l l' : X → List Y} (K : ℕ) (hl : Computes A B.list l dom size T)
    (hl' : Computes A B.list l' dom size T)
    (h : ∀ x, dom x → (l x).length + (l' x).length ≤ K * (T x + 1)) :
    Computes A B.list (fun x => l x ++ l' x) dom size T :=
  app (F := fun x => (l x, l' x)) K (Computes.append B fun _ => 0) (pair hl hl') (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) h

theorem reverse {l : X → List Y} (K : ℕ) (hl : Computes A B.list l dom size T)
    (h : ∀ x, dom x → (l x).length ≤ K * (T x + 1)) :
    Computes A B.list (fun x => (l x).reverse) dom size T :=
  app (G := List.reverse) K (Computes.reverse B fun _ => 0) hl (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) h

theorem flatten {l : X → List (List Y)} (K : ℕ) (hl : Computes A B.list.list l dom size T)
    (h : ∀ x, dom x → (l x).length + (l x).flatten.length ≤ K * (T x + 1)) :
    Computes A B.list (fun x => (l x).flatten) dom size T :=
  app (G := List.flatten) K (Computes.flatten B fun _ => 0) hl (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) h

theorem take {l : X → List Y} {i : X → ℕ} (hl : Computes A B.list l dom size T)
    (hi : Computes A .nat i dom size T) (h : ∀ x, dom x → i x ≤ (l x).length) :
    Computes A B.list (fun x => (l x).take (i x)) dom size T :=
  app (F := fun x => (l x, i x)) 0 (Computes.take B fun _ => 0) (pair hl hi) h
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem drop {l : X → List Y} {i : X → ℕ} (hl : Computes A B.list l dom size T)
    (hi : Computes A .nat i dom size T) (h : ∀ x, dom x → i x ≤ (l x).length) :
    Computes A B.list (fun x => (l x).drop (i x)) dom size T :=
  app (F := fun x => (l x, i x)) 0 (Computes.drop B fun _ => 0) (pair hl hi) h
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

/-- A list with one entry. -/
theorem single {y : X → Y} (h : Computes A B y dom size T) :
    Computes A B.list (fun x => [y x]) dom size T :=
  congr (map' (u := T) (l := fun _ => List.range 1) (f := fun p : X × ℕ => y p.1) 1
    (range 1 (ofFast (TreeFast.natConst 1)) fun _ _ => by omega) (lift h fun _ h => h.1)
    fun _ _ => by simp) (fun _ h => h) fun _ _ => rfl

/-- The entries that satisfy `c`. -/
theorem filter {l : X → List Y} {c : X × Y → Bool} {u : X → ℕ} (K : ℕ)
    (hl : Computes A B.list l dom size T)
    (hc : Computes (A.prod B) .bool c (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => size p.1) fun p => u p.1)
    (ht : ∀ x, dom x → (l x).length * (u x + 1) ≤ K * (T x + 1)) :
    Computes A B.list (fun x => (l x).filter fun y => c (x, y)) dom size T := by
  have h1 : Computes (A.prod B) B.option (fun p => if c p then some p.2 else none)
      (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => size p.1) fun p => u p.1 := by
    exact ite' hc (someOf (snd self)) noneOf
  refine congr (app (F := fun x => (x, l x)) (G := fun q => q.2.filterMap fun y =>
      if c (q.1, y) then some y else none) (K + 1)
    (Computes.filterMap h1 (fun q => size q.1) fun _ _ _ _ => le_rfl) (pair self hl)
    (fun _ hx _ hy => ⟨hx, hy⟩) (fun _ _ => le_mul_succ _ (Nat.succ_pos K)) fun x hx => ?_)
    (fun _ h => h) fun x _ => ?_
  · refine le_trans ?_ ((ht x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K)))
    simp [List.map_const', List.sum_replicate]
  · induction l x with
    | nil => rfl
    | cons y l ih =>
      simp only [List.filter_cons, List.filterMap_cons]
      cases h : c (x, y) <;> simpa using ih

/-! ## Numbers -/

/-- The number `F x` has `O(size x)` bits. -/
def Small (dom : X → Prop) (size : X → ℕ) (K : ℕ) (F : X → ℕ) : Prop :=
  ∀ x, dom x → F x < 2 ^ (K * (size x + 1))

theorem Small.bits {K : ℕ} {F : X → ℕ} (h : Small dom size K F) {x : X} (hx : dom x) :
    Nat.size (F x) ≤ K * (size x + 1) := Nat.size_le.2 (h x hx)

theorem natConst (n : ℕ) : Computes A .nat (fun _ => n) dom size T := ofFast (TreeFast.natConst n)

theorem boolConst (b : Bool) : Computes A .bool (fun _ => b) dom size T := ofFast (TreeFast.boolConst b)

section Numbers

variable {F G : X → ℕ} (K : ℕ) (hF : Computes A .nat F dom size T) (hG : Computes A .nat G dom size T)

include hF hG

theorem lt : Computes A .bool (fun x => decide (F x < G x)) dom size T :=
  app (F := fun x => (F x, G x)) 0 (treeFast_lt fun _ => 0) (pair hF hG) (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem eq : Computes A .bool (fun x => decide (F x = G x)) dom size T :=
  app (F := fun x => (F x, G x)) (G := fun p : ℕ × ℕ => decide (p.1 = p.2)) 0
    (TreeFast.eq (dom := fun _ => True) (size := fun _ => 0) (TreeFast.id _ _ _).fst (TreeFast.id _ _ _).snd)
    (pair hF hG) (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

omit hF hG in
theorem bits_le (sF : Small dom size K F) (sG : Small dom size K G) (x : X) (hx : dom x) :
    Nat.size (F x) + Nat.size (G x) ≤ (2 * K) * (size x + 1) := by
  have h1 := sF.bits hx
  have h2 := sG.bits hx
  have h3 : (2 * K) * (size x + 1) = K * (size x + 1) + K * (size x + 1) := by ring
  omega

theorem add (sF : Small dom size K F) (sG : Small dom size K G) :
    Computes A .nat (fun x => F x + G x) dom size T :=
  app (F := fun x => (F x, G x)) (2 * K) computes_add (pair hF hG) (fun _ _ => trivial)
    (bits_le K sF sG) fun _ _ => Nat.zero_le _

theorem sub (sF : Small dom size K F) (sG : Small dom size K G) :
    Computes A .nat (fun x => F x - G x) dom size T :=
  app (F := fun x => (F x, G x)) (2 * K) computes_sub (pair hF hG) (fun _ _ => trivial)
    (bits_le K sF sG) fun _ _ => Nat.zero_le _

theorem shr (sF : Small dom size K F) (sG : Small dom size K G) :
    Computes A .nat (fun x => F x / 2 ^ G x) dom size T :=
  app (F := fun x => (F x, G x)) (2 * K) computes_shiftRight (pair hF hG) (fun _ _ => trivial)
    (bits_le K sF sG) fun _ _ => Nat.zero_le _

theorem shl (sF : Small dom size K F) (sG : ∀ x, dom x → G x ≤ K * (size x + 1)) :
    Computes A .nat (fun x => F x * 2 ^ G x) dom size T :=
  app (F := fun x => (F x, G x)) (2 * K) computes_shiftLeft (pair hF hG) (fun _ _ => trivial)
    (fun x hx => by
      have h1 := sF.bits hx
      have h2 := sG x hx
      have h3 : (2 * K) * (size x + 1) = K * (size x + 1) + K * (size x + 1) := by ring
      change Nat.size (F x) + G x ≤ _
      omega) fun _ _ => Nat.zero_le _

theorem mul (sF : Small dom size K F) (sG : Small dom size K G)
    (ht : ∀ x, dom x → size x ≤ K * (T x + 1)) :
    Computes A .nat (fun x => F x * G x) dom size T :=
  app (F := fun x => (F x, G x)) (2 * K + K * (K + 1)) computes_mul (pair hF hG) (fun _ _ => trivial)
    (fun x hx => (bits_le K sF sG x hx).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    fun x hx => by
      refine (sG.bits hx).trans ?_
      have h1 := Nat.mul_le_mul_left K (Nat.succ_le_succ (ht x hx))
      have h2 : (2 * K + K * (K + 1)) * (T x + 1) = K * (K * (T x + 1) + (T x + 1)) + 2 * K * (T x + 1) := by
        ring
      have h3 := Nat.mul_le_mul_left K (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le (T x)))
        (K * (T x + 1)))
      simp only [Nat.succ_eq_add_one, Nat.zero_add] at h1 h3
      omega

end Numbers

theorem not {c : X → Bool} (h : Computes A .bool c dom size T) :
    Computes A .bool (fun x => !c x) dom size T :=
  congr (ite' h (boolConst false) (boolConst true)) (fun _ h => h) fun x _ => by cases c x <;> rfl

theorem and {c c' : X → Bool} (h : Computes A .bool c dom size T) (h' : Computes A .bool c' dom size T) :
    Computes A .bool (fun x => c x && c' x) dom size T :=
  congr (ite' h h' (boolConst false)) (fun _ h => h) fun x _ => by cases c x <;> rfl

theorem beq {c c' : X → Bool} (h : Computes A .bool c dom size T) (h' : Computes A .bool c' dom size T) :
    Computes A .bool (fun x => c x == c' x) dom size T :=
  congr (ite' h h' (not h')) (fun _ h => h) fun x _ => by cases c x <;> cases c' x <;> rfl

theorem toNat {c : X → Bool} (h : Computes A .bool c dom size T) :
    Computes A .nat (fun x => (c x).toNat) dom size T :=
  congr (ite' h (natConst 1) (natConst 0)) (fun _ h => h) fun x _ => by cases c x <;> rfl

end TreeProgram

end MinCostFlowRandomizedNearLinear
