module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree

/-!
# Lemma 5.3: tools for programs

The rules of `Program/Rules.lean`, for functions of one input `x` with one bound `T x` on the time. Constant
factors are hidden, so a program with constantly many parts has the bound of its parts.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y Z W : Type*} {A : Layout X} {B : Layout Y} {C : Layout Z} {D : Layout W}
  {dom : X → Prop} {size T : X → ℕ}

/-- Fewer inputs, and another way to write the function. -/
theorem congr {F F' : X → Y} {dom' : X → Prop} (h : Computes A B F dom size T)
    (hdom : ∀ x, dom' x → dom x) (hF : ∀ x, dom' x → F' x = F x) : Computes A B F' dom' size T :=
  h.weaken 1 hdom hF (fun _ _ => by omega) fun _ _ => by omega

theorem sub {F : X → Y} {dom' : X → Prop} (h : Computes A B F dom size T)
    (hdom : ∀ x, dom' x → dom x) : Computes A B F dom' size T :=
  congr h hdom fun _ _ => rfl

/-- A program without loops is fast enough for every bound. -/
theorem fast {F : X → Y} (h : Computes A B F dom size fun _ => 0) : Computes A B F dom size T :=
  h.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => Nat.zero_le _

theorem self : Computes A A (fun x => x) dom size T := fast (.self A dom size)

/-- Apply a program to a result. -/
theorem app {F : X → Y} {G : Y → Z} {dom' : Y → Prop} {size' time' : Y → ℕ}
    (hG : Computes B C G dom' size' time') (hF : Computes A B F dom size T) (K : ℕ)
    (h : ∀ x, dom x → dom' (F x) ∧ size' (F x) ≤ K * (size x + 1) ∧ time' (F x) ≤ K * (T x + 1)) :
    Computes A C (fun x => G (F x)) dom size T := by
  have h1 : ∀ x, size x ≤ (K + 1) * (size x + 1) := fun x =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
  refine Computes.weaken (size := fun x => (K + 1) * (size x + 1))
    (time := fun x => T x + time' (F x)) ?_ (K + 1)
    (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_rfl) fun x hx => ?_
  · refine Computes.comp hG (hF.weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun x _ => by have := h1 x; omega) fun _ _ => by omega) (fun x hx => (h x hx).1) fun x hx =>
      ((h x hx).2.1).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
  · have := (h x hx).2.2
    rw [Nat.succ_mul]
    omega

/-- Apply a program without loops that needs no bound on the word size. -/
theorem app₀ {F : X → Y} {G : Y → Z} {dom' : Y → Prop}
    (hG : Computes B C G dom' (fun _ => 0) (fun _ => 0)) (hF : Computes A B F dom size T)
    (h : ∀ x, dom x → dom' (F x)) : Computes A C (fun x => G (F x)) dom size T :=
  app hG hF 0 fun x hx => ⟨h x hx, Nat.zero_le _, Nat.zero_le _⟩

theorem pair {F : X → Y} {G : X → Z} (hF : Computes A B F dom size T) (hG : Computes A C G dom size T) :
    Computes A (B.prod C) (fun x => (F x, G x)) dom size T :=
  (hF.pair hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

theorem fst {F : X → Y × Z} (hF : Computes A (B.prod C) F dom size T) :
    Computes A B (fun x => (F x).1) dom size T :=
  app₀ (B := B.prod C) (G := Prod.fst) (dom' := fun _ => True)
    (.rewire _ (fun i => Fin.castAdd C.words i) fun _ _ _ _ h => h.1) hF fun _ _ => trivial

theorem snd {F : X → Y × Z} (hF : Computes A (B.prod C) F dom size T) :
    Computes A C (fun x => (F x).2) dom size T :=
  app₀ (B := B.prod C) (G := Prod.snd) (dom' := fun _ => True)
    (.rewire _ (fun i => Fin.natAdd B.words i) fun _ _ _ _ h => h.2) hF fun _ _ => trivial

/-- Compute `F` first and use its result in `G`. -/
theorem bind {F : X → Y} {G : X × Y → Z} (hF : Computes A B F dom size T)
    (hG : Computes (A.prod B) C G (fun y => dom y.1 ∧ y.2 = F y.1) (fun y => size y.1) fun y => T y.1) :
    Computes A C (fun x => G (x, F x)) dom size T :=
  (Computes.bind hF hG fun _ hx => ⟨hx, rfl⟩).weaken 2 (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => by omega) fun _ _ => by dsimp only; omega

/-- A function of the first part of the input only. -/
theorem lift {F : X → Z} (hF : Computes A C F dom size T) {dom' : X × Y → Prop}
    (h : ∀ y, dom' y → dom y.1) :
    Computes (A.prod B) C (fun y => F y.1) dom' (fun y => size y.1) fun y => T y.1 :=
  app hF (fst self) 1 fun y hy => ⟨h y hy, by omega, by omega⟩

theorem branch {c : X → Bool} {F G : X → Y} (hc : Computes A .bool c dom size T)
    (hF : Computes A B F (fun x => dom x ∧ c x = true) size T)
    (hG : Computes A B G (fun x => dom x ∧ c x = false) size T) :
    Computes A B (fun x => if c x then F x else G x) dom size T :=
  (Computes.ite hc hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

theorem natConst (n : ℕ) : Computes A .nat (fun _ => n) dom size T :=
  fast (.const n (fun _ => n) (fun _ => rfl) dom size)

theorem nilConst : Computes A B.list (fun _ => []) dom size T :=
  fast (.const (B := B.list) [] (fun _ => (0 : ℕ))
    (fun _ => ⟨rfl, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩) dom size)

theorem noneConst : Computes A B.option (fun _ => none) dom size T :=
  fast (.const (B := B.option) none (fun _ => (0 : ℕ)) (fun _ => ⟨rfl, fun _ h => by cases h⟩) dom size)

theorem toSome {F : X → Y} (hF : Computes A B F dom size T) :
    Computes A B.option (fun x => some (F x)) dom size T := by
  refine app₀ (B := B.prod .nat) (C := B.option) (G := fun y => Option.some y.1) (dom' := fun y => y.2 = 1)
    (.rewire _ id fun y v s hy h => ?_) (pair hF (natConst 1)) fun _ _ => rfl
  refine ⟨h.2.trans (by simpa using hy), fun z hz => ?_⟩
  obtain rfl : y.1 = z := by simpa using hz
  exact h.1

theorem isSome {F : X → Option Y} (hF : Computes A B.option F dom size T) :
    Computes A .bool (fun x => (F x).isSome) dom size T := by
  refine app₀ (B := B.option) (G := Option.isSome) (dom' := fun _ => True)
    (.rewire _ (fun _ => Fin.last B.words) fun y v s _ h => ?_) hF fun _ _ => trivial
  refine Eq.trans h.1 ?_
  cases y <;> rfl

/-- The object in an option, when there is one. -/
theorem get {F : X → Option Y} (y₀ : Y) (hF : Computes A B.option F dom size T)
    (h : ∀ x, dom x → (F x).isSome = true) : Computes A B (fun x => (F x).getD y₀) dom size T := by
  refine app₀ (B := B.option) (G := fun y => y.getD y₀) (dom' := fun y => y.isSome = true)
    (.rewire _ (fun i => i.castSucc) fun y v s hy hs => ?_) hF h
  cases y with
  | none => cases hy
  | some y => exact hs.2 y rfl

theorem getD {F : X → Option Y} {y₀ : Y} (hF : Computes A B.option F dom size T)
    (h₀ : ∀ dom, Computes A B (fun _ => y₀) dom size T) :
    Computes A B (fun x => (F x).getD y₀) dom size T :=
  congr (branch (isSome hF) (get y₀ (sub hF fun _ h => h.1) fun _ h => h.2) (h₀ _)) (fun _ h => h)
    fun x _ => by cases F x <;> rfl

theorem lt {F G : X → ℕ} (hF : Computes A .nat F dom size T) (hG : Computes A .nat G dom size T) :
    Computes A .bool (fun x => decide (F x < G x)) dom size T :=
  app₀ (treeFast_lt _) (pair hF hG) fun _ _ => trivial

theorem bnot {c : X → Bool} (hc : Computes A .bool c dom size T) :
    Computes A .bool (fun x => !c x) dom size T :=
  app₀ (B := .bool) (G := fun b => !b) (dom' := fun _ => True) (TreeFast.not (TreeFast.id _ _ _)) hc
    fun _ _ => trivial

theorem eq {F G : X → ℕ} (hF : Computes A .nat F dom size T) (hG : Computes A .nat G dom size T) :
    Computes A .bool (fun x => decide (F x = G x)) dom size T :=
  app₀ (B := .prod .nat .nat) (G := fun y : ℕ × ℕ => decide (y.1 = y.2)) (dom' := fun _ => True)
    (TreeFast.eq (TreeFast.id _ _ _).fst (TreeFast.id _ _ _).snd) (pair hF hG) fun _ _ => trivial

/-! ## Lists -/

/-- Entry `i x` of a list. -/
theorem getElem {l : X → List Y} {i : X → ℕ} (y₀ : Y) (hl : Computes A B.list l dom size T)
    (hi : Computes A .nat i dom size T) (h : ∀ x, dom x → i x < (l x).length) :
    Computes A B (fun x => (l x).getD (i x) y₀) dom size T :=
  congr (app₀ (.get B y₀ _) (pair hl hi) h) (fun _ h => h) fun x _ => by
    simp [List.getD_eq_getElem?_getD]

theorem length {l : X → List Y} (hl : Computes A B.list l dom size T) :
    Computes A .nat (fun x => (l x).length) dom size T :=
  app₀ (.length B _) hl fun _ _ => trivial

theorem finish {l : X → List Y} (hl : Computes A B.chain l dom size T) (K : ℕ)
    (h : ∀ x, dom x → (l x).length ≤ K * (T x + 1)) :
    Computes A B.list (fun x => (l x).reverse) dom size T :=
  app (.finish B fun _ => 0) hl K fun x hx => ⟨trivial, Nat.zero_le _, h x hx⟩

theorem append {l l' : X → List Y} (hl : Computes A B.list l dom size T)
    (hl' : Computes A B.list l' dom size T) (K : ℕ)
    (h : ∀ x, dom x → (l x).length + (l' x).length ≤ K * (T x + 1)) :
    Computes A B.list (fun x => l x ++ l' x) dom size T :=
  app (.append B fun _ => 0) (pair hl hl') K fun x hx => ⟨trivial, Nat.zero_le _, h x hx⟩

theorem range {n : X → ℕ} (hn : Computes A .nat n dom size T) (K : ℕ)
    (h : ∀ x, dom x → n x ≤ K * (T x + 1)) :
    Computes A Layout.nat.list (fun x => List.range (n x)) dom size T :=
  app (.range fun _ => 0) hn K fun x hx => ⟨trivial, Nat.zero_le _, h x hx⟩

section Loops

variable {l : X → List Y} {t : X × Y → ℕ}

/-- Apply a program to every entry of a list. -/
theorem map {f : X × Y → Z} (hl : Computes A B.list l dom size T)
    (hf : Computes (A.prod B) C f (fun y => dom y.1 ∧ y.2 ∈ l y.1) (fun y => size y.1) t) (K : ℕ)
    (h : ∀ x, dom x → ((l x).map fun y => t (x, y) + 1).sum ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (l x).map fun y => f (x, y)) dom size T :=
  app (G := fun z : X × List Y => z.2.map fun y => f (z.1, y))
    (Computes.map hf (fun z => size z.1) fun _ _ _ _ => le_rfl) (pair self hl) (K + 1) fun x hx =>
    ⟨fun y hy => ⟨hx, hy⟩, by dsimp only; rw [Nat.succ_mul]; omega,
      (h x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))⟩

theorem filterMap {f : X × Y → Option Z} (hl : Computes A B.list l dom size T)
    (hf : Computes (A.prod B) C.option f (fun y => dom y.1 ∧ y.2 ∈ l y.1) (fun y => size y.1) t) (K : ℕ)
    (h : ∀ x, dom x → ((l x).map fun y => t (x, y) + 1).sum ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (l x).filterMap fun y => f (x, y)) dom size T :=
  app (G := fun z : X × List Y => z.2.filterMap fun y => f (z.1, y))
    (Computes.filterMap hf (fun z => size z.1) fun _ _ _ _ => le_rfl) (pair self hl) (K + 1) fun x hx =>
    ⟨fun y hy => ⟨hx, hy⟩, by dsimp only; rw [Nat.succ_mul]; omega,
      (h x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))⟩

theorem flatten {l : X → List (List Y)} (hl : Computes A B.list.list l dom size T) (K : ℕ)
    (h : ∀ x, dom x → (l x).length + (l x).flatten.length ≤ K * (T x + 1)) :
    Computes A B.list (fun x => (l x).flatten) dom size T :=
  app (.flatten B fun _ => 0) hl K fun x hx => ⟨trivial, Nat.zero_le _, h x hx⟩

/-- Apply a program that returns a list to every entry, and put the results together. -/
theorem flatMap {f : X × Y → List Z} (hl : Computes A B.list l dom size T)
    (hf : Computes (A.prod B) C.list f (fun y => dom y.1 ∧ y.2 ∈ l y.1) (fun y => size y.1) t) (K : ℕ)
    (h : ∀ x, dom x → ((l x).map fun y => t (x, y) + 1).sum ≤ K * (T x + 1))
    (h' : ∀ x, dom x → ((l x).map fun y => (f (x, y)).length).sum ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (l x).flatMap fun y => f (x, y)) dom size T := by
  refine congr (flatten (map hl hf K h) (2 * K) fun x hx => ?_) (fun _ h => h) fun x _ =>
    List.flatMap_def
  have h1 := h x hx
  have h2 := h' x hx
  have h3 : ∀ l : List Y, l.length ≤ (l.map fun y => t (x, y) + 1).sum := fun l => by
    induction l with
    | nil => exact le_rfl
    | cons y l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have h4 := h3 (l x)
  rw [List.length_map, List.length_flatten, List.map_map]
  change _ + ((l x).map fun y => (f (x, y)).length).sum ≤ _
  rw [Nat.mul_assoc]
  omega

/-- A loop over a list. The state satisfies `D`, and the bound `P` pays for every pass. -/
theorem foldl {S : Layout W} {f : X × W × Y → W} {s₀ : X → W} {t : X × W × Y → ℕ}
    (hl : Computes A B.list l dom size T) (hs : Computes A S s₀ dom size T)
    (D : X → W → List Y → Prop) (P : X → W → List Y → ℕ)
    (hf : Computes (A.prod (S.prod B)) S f (fun y => dom y.1 ∧ ∃ l, D y.1 y.2.1 (y.2.2 :: l))
      (fun y => size y.1) t)
    (h₀ : ∀ x, dom x → D x (s₀ x) (l x))
    (hD : ∀ x s y l, dom x → D x s (y :: l) → D x (f (x, s, y)) l)
    (hP : ∀ x s y l, dom x → D x s (y :: l) → t (x, s, y) + 1 + P x (f (x, s, y)) l ≤ P x s (y :: l))
    (K : ℕ) (hT : ∀ x, dom x → P x (s₀ x) (l x) ≤ K * (T x + 1)) :
    Computes A S (fun x => (l x).foldl (fun s y => f (x, s, y)) (s₀ x)) dom size T := by
  have h1 := Computes.fold_of hf (fun x s l => dom x ∧ D x s l) P
    (fun x s y l h => ⟨⟨h.1, l, h.2⟩, h.1, hD x s y l h.1 h.2⟩) fun x s y l h => hP x s y l h.1 h.2
  exact app (F := fun x => (x, s₀ x, l x)) h1 (pair self (pair hs hl)) (K + 1) fun x hx =>
    ⟨⟨hx, h₀ x hx⟩, by dsimp only; rw [Nat.succ_mul]; omega,
      (hT x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))⟩

end Loops

/-! ## Linked lists -/

/-- The first entry of a linked list and the rest. -/
theorem computes_pop (B : Layout Y) (y₀ : Y) :
    Computes B.chain (B.prod B.chain) (fun l => (l.headD y₀, l.tail)) (fun l => l ≠ []) (fun _ => 0)
      (fun _ => 0) := by
  have h₁ := Comp.readBlock (k := 2) (size := fun _ : List Y => 0)
    (R := fun l v s => l ≠ [] ∧ B.chain.Holds l v s) (B.words + 1) (fun v => v 0) (P := fun _ => True)
    (fun _ hb => .proj _ hb) (fun _ _ _ _ => trivial) (by
      rintro l v s ⟨hl, -, h⟩
      cases l with
      | nil => exact absurd rfl hl
      | cons y l => exact h.1)
  let g : Fin (B.words + 2) → (Fin (2 + (B.words + 1)) → ℕ) → ℕ := fun i v =>
    Fin.addCases (fun j : Fin B.words => v (Fin.natAdd 2 j.castSucc))
      (fun j : Fin 2 => ![v (Fin.natAdd 2 (Fin.last B.words)),
        v (Fin.castAdd _ (1 : Fin 2)) - 1] j) i
  have h₂ : Comp (X := List Y) (fun _ v _ => 0 < v (Fin.castAdd _ (1 : Fin 2)))
      (fun _ v s v' s' => v' = (fun i => g i v) ∧ s' = s) (fun _ => 0) (fun _ => 0) := by
    refine Comp.glue _ _ g (fun i v => Fin.addCases (fun j : Fin B.words => v (Fin.natAdd 2 j.castSucc))
      (fun j : Fin 2 => ![v (Fin.natAdd 2 (Fin.last B.words)), v (Fin.castAdd _ (1 : Fin 2))] j) i)
      (P := fun v => 0 < v (Fin.castAdd _ (1 : Fin 2))) 1 (fun i => ?_) (fun _ _ _ h => h) ?_
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [g, Fin.addCases_left]
        exact .proj _ fun _ _ => le_rfl
      · simp only [g, Fin.addCases_right]
        revert j
        refine Fin.forall_fin_two.mpr ⟨.proj _ fun _ _ => le_rfl, ?_⟩
        exact glue_sub (.proj _ fun _ _ => le_rfl) (.const 1 fun _ h => h) fun _ _ => Nat.sub_le _ _
    · intro _ v s w i _ hv _ _
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.addCases_left] using hv _
      · simp only [Fin.addCases_right]
        revert j
        exact Fin.forall_fin_two.mpr ⟨hv _, hv _⟩
  refine Comp.toComputes (Comp.bind (time₂ := fun _ => 0) h₁ h₂ ?_)
  rintro l v s a s' ⟨hl, h1, h⟩ ⟨ha, rfl⟩
  change Fin 2 → ℕ at v
  cases l with
  | nil => exact absurd rfl hl
  | cons y l =>
    obtain ⟨g1, g2, g3⟩ := h
    have e1 : Fin.append v a (Fin.castAdd _ (1 : Fin 2)) = l.length + 1 :=
      (Fin.append_left v a _).trans h1
    have hlen := g3.length_le
    refine ⟨y :: l, lt_of_lt_of_eq (Nat.succ_pos _) e1.symm, le_rfl, le_rfl, ?_⟩
    rintro b s'' ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, le_rfl, fun _ _ => rfl⟩
    · refine g2.cast fun j => ?_
      refine (Fin.addCases_left (motive := fun _ => ℕ) (n := 2) j).trans ?_
      exact (Fin.append_right v a _).trans (ha _)
    · change g (Fin.natAdd B.words (1 : Fin 2)) _ = _
      simp only [g, Fin.addCases_right]
      change Fin.append v a (Fin.castAdd _ (1 : Fin 2)) - 1 = _
      rw [e1]
      rfl
    · change ChainAt B s'' l (g (Fin.natAdd B.words (0 : Fin 2)) _) _
      simp only [g, Fin.addCases_right]
      change ChainAt B s'' l (Fin.append v a (Fin.natAdd 2 (Fin.last B.words))) _
      have e2 : Fin.append v a (Fin.natAdd 2 (Fin.last B.words)) = s''.mem (v 0 + B.words) :=
        (Fin.append_right v a _).trans (ha _)
      rw [e2]
      exact g3.mono_bound (by omega)

end TestProgram

end MinCostFlowRandomizedNearLinear
