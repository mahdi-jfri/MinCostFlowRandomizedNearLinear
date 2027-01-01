module

public import MinCostFlowRandomizedNearLinear.Program.Arrays.Alloc
public import MinCostFlowRandomizedNearLinear.Program.Rules

/-!
# Programs that overwrite arrays

Some procedures of the paper need arrays that they change in place, for example the marks in a graph
search and the unused arcs of the Euler rounding. `Updates` says that one program computes a function of a
fixed input and of `q` arrays of words, and writes the new arrays over the old ones. Everything else that
is stored stays unchanged. `Updates.run` makes a program in the sense of `Computes` out of it: it
allocates the arrays, runs the program, and returns the final arrays as lists.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y Z σ : Type*} {q : ℕ}

/-- The arrays `a` are stored one after the other, or with gaps, at the addresses `b`, all at or above the
address `base`, and they do not overlap. -/
structure HoldsArrays (base : ℕ) (a : Fin q → List ℕ) (b : Fin q → ℕ) (s : Memory.State) : Prop where
  /-- The arrays lie at or above `base`. -/
  base_le : ∀ i, base ≤ b i
  /-- The arrays lie below the frontier. -/
  le_frontier : ∀ i, b i + (a i).length ≤ s.frontier
  /-- The entries. -/
  entry : ∀ i (j : ℕ) (hj : j < (a i).length), s.mem (b i + j) = (a i)[j]
  /-- Different arrays do not overlap. -/
  disjoint : ∀ i i', i ≠ i' → b i + (a i).length ≤ b i' ∨ b i' + (a i').length ≤ b i

/-- The state `s`, with everything at or above the address `base` declared free. -/
def below (base : ℕ) (s : Memory.State) : Memory.State := ⟨s.mem, base⟩

/-- One program computes `F x a`, a result and the new contents of the arrays `a`, on the inputs in `dom`.
The input `x` and the result are stored in registers and below the address `base`, which is at or below
all arrays. The new arrays have the lengths of the old ones and are stored at the same addresses. Cells
below the old frontier that belong to no array are unchanged. Time and room are as in `Computes`. -/
def Updates (A : Layout X) (B : Layout Y) (F : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ))
    (dom : X → (Fin q → List ℕ) → Prop) (size time : X → (Fin q → List ℕ) → ℕ) : Prop :=
  ∃ (p : (Fin (A.words + q) → ℕ) → Memory.Prog (Fin B.words → ℕ)) (C : ℕ)
    (work : (Fin (A.words + q) → ℕ) → Memory.State → ℕ),
    Realizes wordOps p (.refl _) (.refl _)
      (fun w u s => ∃ x a v b base, u = Fin.append v b ∧ dom x a ∧ base ≤ s.frontier ∧
        A.Holds x v (below base s) ∧ HoldsArrays base a b s ∧ Room C (size x a) (time x a) w s) work ∧
    ∀ x a v b base s w, dom x a → base ≤ s.frontier → A.Holds x v (below base s) →
      HoldsArrays base a b s → Room C (size x a) (time x a) w s →
      (∀ i, Fits w (Fin.append v b i)) → Memory.WellFormed w s →
      let s' := (Memory.spec w).clientState s (p (Fin.append v b))
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p (Fin.append v b))) ∧
      B.Holds (F x a).1 ((Memory.spec w).clientResult s (p (Fin.append v b))) (below base s') ∧
      HoldsArrays base (F x a).2 b s' ∧ (∀ i, ((F x a).2 i).length = (a i).length) ∧
      s.frontier ≤ s'.frontier ∧ s'.frontier ≤ s.frontier + C * (time x a + 1) ∧
      (∀ c < s.frontier, (∀ i, c < b i ∨ b i + (a i).length ≤ c) → s'.mem c = s.mem c) ∧
      memoryCost (p (Fin.append v b)) s + work (Fin.append v b) s ≤ C * (time x a + 1)

/-! ## Helpers: `Updates` in the form of `Runs` -/

namespace ArrayRuns

theorem holds_congr {A : Layout X} {x : X} {v v' : Fin A.words → ℕ} {s : Memory.State}
    (h : A.Holds x v s) (e : ∀ i, v' i = v i) : A.Holds x v' s := by
  rwa [funext e]

/-- The assumptions of `Updates` on one input. -/
structure Valid (A : Layout X) (dom : X → (Fin q → List ℕ) → Prop)
    (size time : X → (Fin q → List ℕ) → ℕ) (C w : ℕ) (x : X) (a : Fin q → List ℕ)
    (v : Fin A.words → ℕ) (b : Fin q → ℕ) (base : ℕ) (s : Memory.State) : Prop where
  dom : dom x a
  base_le : base ≤ s.frontier
  holds : A.Holds x v (below base s)
  arrays : HoldsArrays base a b s
  room : Room C (size x a) (time x a) w s

/-- The conclusions of `Updates` on one input. The bound `M` is for new cells and for the cost `c`. -/
structure Res (B : Layout Y) (y : Y) (a a' : Fin q → List ℕ) (b : Fin q → ℕ) (base : ℕ)
    (s : Memory.State) (r : Fin B.words → ℕ) (s' : Memory.State) (c M : ℕ) : Prop where
  out : B.Holds y r (below base s')
  arrays : HoldsArrays base a' b s'
  length : ∀ i, (a' i).length = (a i).length
  le : s.frontier ≤ s'.frontier
  le_add : s'.frontier ≤ s.frontier + M
  same : ∀ c < s.frontier, (∀ i, c < b i ∨ b i + (a i).length ≤ c) → s'.mem c = s.mem c
  cost : c ≤ M

theorem updates_iff {A : Layout X} {B : Layout Y}
    {F : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)}
    {dom : X → (Fin q → List ℕ) → Prop} {size time : X → (Fin q → List ℕ) → ℕ} :
    Updates A B F dom size time ↔ ∃ C, Runs
      (fun w u s => ∃ x a v b base, u = Fin.append v b ∧ Valid A dom size time C w x a v b base s)
      (fun w u s r s' c => ∀ x a v b base, u = Fin.append v b →
        Valid A dom size time C w x a v b base s →
        Res B (F x a).1 a (F x a).2 b base s r s' c (C * (time x a + 1))) := by
  constructor
  · rintro ⟨p, C, work, hp, hrun⟩
    refine ⟨C, p, work, hp.consequence ?_ fun _ _ => le_rfl, ?_⟩
    · rintro w u s - - ⟨x, a, v, b, base, hu, h1, h2, h3, h4, h5⟩
      exact ⟨x, a, v, b, base, hu, h1, h2, h3, h4, h5⟩
    · rintro w u s ⟨x, a, v, b, base, rfl, h1, h2, h3, h4, h5⟩ hu hs
      refine ⟨(hrun x a v b base s w h1 h2 h3 h4 h5 hu hs).1, ?_⟩
      rintro x a v' b' base huu ⟨h1, h2, h3, h4, h5⟩
      rw [huu] at hu ⊢
      obtain ⟨-, g2, g3, g4, g5, g6, g7, g8⟩ := hrun x a v' b' base s w h1 h2 h3 h4 h5 hu hs
      rw [clientState_width] at g2 g3 g5 g6 g7
      rw [clientResult_width] at g2
      exact ⟨g2, g3, g4, g5, g6, g7, g8⟩
  · rintro ⟨C, p, work, hp, hrun⟩
    refine ⟨p, C, work, hp.consequence ?_ fun _ _ => le_rfl, ?_⟩
    · rintro w u s - - ⟨x, a, v, b, base, hu, h1, h2, h3, h4, h5⟩
      exact ⟨x, a, v, b, base, hu, h1, h2, h3, h4, h5⟩
    · intro x a v b base s w h1 h2 h3 h4 h5 hu hs
      obtain ⟨g, h⟩ := hrun w _ s ⟨x, a, v, b, base, rfl, h1, h2, h3, h4, h5⟩ hu hs
      obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ := h x a v b base rfl ⟨h1, h2, h3, h4, h5⟩
      rw [clientState_width, clientResult_width]
      exact ⟨g, g2, g3, g4, g5, g6, g7, g8⟩

theorem below_extends {base : ℕ} {a : Fin q → List ℕ} {b : Fin q → ℕ} {s s' : Memory.State}
    (hb : base ≤ s.frontier) (ha : HoldsArrays base a b s)
    (h : ∀ c < s.frontier, (∀ i, c < b i ∨ b i + (a i).length ≤ c) → s'.mem c = s.mem c) :
    Extends (below base s) (below base s') :=
  ⟨le_rfl, fun c hc => h c (lt_of_lt_of_le hc hb) fun i => .inl (lt_of_lt_of_le hc (ha.base_le i))⟩

/-- The arrays stay where they are when the cells below the frontier do not change. -/
theorem holdsArrays_mono {base : ℕ} {a : Fin q → List ℕ} {b : Fin q → ℕ} {s s' : Memory.State}
    (ha : HoldsArrays base a b s) (h : Extends s s') : HoldsArrays base a b s' :=
  ⟨ha.base_le, fun i => (ha.le_frontier i).trans h.frontier_le, fun i j hj => by
    rw [h.mem_eq _ (by have := ha.le_frontier i; omega)]
    exact ha.entry i j hj, ha.disjoint⟩

theorem Res.mono {B : Layout Y} {y : Y} {a a' : Fin q → List ℕ} {b : Fin q → ℕ} {base : ℕ}
    {s s' : Memory.State} {r : Fin B.words → ℕ} {c c' M M' : ℕ} (h : Res B y a a' b base s r s' c M)
    (hM : M ≤ M') (hc : c' ≤ M') : Res B y a a' b base s r s' c' M' :=
  ⟨h.out, h.arrays, h.length, h.le, by have := h.le_add; omega, h.same, hc⟩

/-- Two steps, one after the other. -/
theorem Res.trans {B : Layout Y} {C : Layout Z} {y : Y} {z : Z} {a a₁ a₂ : Fin q → List ℕ}
    {b : Fin q → ℕ} {base : ℕ} {s s₁ s₂ : Memory.State} {r : Fin B.words → ℕ}
    {r' : Fin C.words → ℕ} {c₁ c₂ M₁ M₂ : ℕ} (h₁ : Res B y a a₁ b base s r s₁ c₁ M₁)
    (h₂ : Res C z a₁ a₂ b base s₁ r' s₂ c₂ M₂) :
    Res C z a a₂ b base s r' s₂ (c₁ + c₂) (M₁ + M₂) :=
  ⟨h₂.out, h₂.arrays, fun i => (h₂.length i).trans (h₁.length i), h₁.le.trans h₂.le,
    by have := h₁.le_add; have := h₂.le_add; omega,
    fun c hc hi => (h₂.same c (lt_of_lt_of_le hc h₁.le) fun i => by
      rw [h₁.length i]; exact hi i).trans (h₁.same c hc hi),
    by have := h₁.cost; have := h₂.cost; omega⟩

/-- Nothing changes. -/
theorem Res.refl {B : Layout Y} {y : Y} {a : Fin q → List ℕ} {b : Fin q → ℕ} {base : ℕ}
    {s : Memory.State} {r : Fin B.words → ℕ} {c M : ℕ} (ho : B.Holds y r (below base s))
    (ha : HoldsArrays base a b s) (hc : c ≤ M) : Res B y a a b base s r s c M :=
  ⟨ho, ha, fun _ => rfl, le_rfl, Nat.le_add_right _ _, fun _ _ _ => rfl, hc⟩

theorem room_mono {C C₁ h h₁ T T₁ w : ℕ} {s s₁ : Memory.State} (hr : Room C h T w s)
    (hh : C₁ * (h₁ + 1) ≤ C * (h + 1))
    (hT : s₁.frontier + C₁ * (T₁ + 1) ≤ s.frontier + C * (T + 1)) : Room C₁ h₁ T₁ w s₁ :=
  ⟨hh.trans hr.1, lt_of_le_of_lt hT hr.2⟩

/-- Fewer inputs, larger bounds, another order of the input registers. -/
theorem updates_precomp {X' : Type*} {A : Layout X} {A' : Layout X'} {B : Layout Y}
    {F : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)}
    {F' : X' → (Fin q → List ℕ) → Y × (Fin q → List ℕ)}
    {dom : X → (Fin q → List ℕ) → Prop} {dom' : X' → (Fin q → List ℕ) → Prop}
    {size time : X → (Fin q → List ℕ) → ℕ} {size' time' : X' → (Fin q → List ℕ) → ℕ}
    (h : Updates A B F dom size time) (g : X' → X) (ix : Fin A.words → Fin A'.words) (K : ℕ)
    (hg : ∀ x v s, A'.Holds x v s → A.Holds (g x) (v ∘ ix) s)
    (hdom : ∀ x a, dom' x a → dom (g x) a) (hF : ∀ x a, dom' x a → F' x a = F (g x) a)
    (hsize : ∀ x a, dom' x a → size (g x) a ≤ K * (size' x a + 1))
    (htime : ∀ x a, dom' x a → time (g x) a ≤ K * (time' x a + 1)) :
    Updates A' B F' dom' size' time' := by
  rw [updates_iff] at h ⊢
  obtain ⟨C, h⟩ := h
  have hle : ∀ a b : ℕ, a ≤ K * (b + 1) → C * (a + 1) ≤ C * (K + 1) * (b + 1) := fun a b hab => by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left C ?_
    have : (K + 1) * (b + 1) = K * (b + 1) + (b + 1) := by ring
    omega
  let iy : Fin (A.words + q) → Fin (A'.words + q) :=
    Fin.append (fun i => Fin.castAdd q (ix i)) (Fin.natAdd A'.words)
  have hiy : ∀ (v : Fin A'.words → ℕ) (b : Fin q → ℕ),
      Fin.append v b ∘ iy = Fin.append (v ∘ ix) b := fun v b => by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [iy]
  have hval : ∀ w x a v b base s, Valid A' dom' size' time' (C * (K + 1)) w x a v b base s →
      Valid A dom size time C w (g x) a (v ∘ ix) b base s := fun w x a v b base s hv =>
    ⟨hdom x a hv.dom, hv.base_le, hg _ _ _ hv.holds, hv.arrays,
      room_mono hv.room (hle _ _ (hsize x a hv.dom))
        (Nat.add_le_add_left (hle _ _ (htime x a hv.dom)) _)⟩
  refine ⟨C * (K + 1), (h.reindex iy).conseq ?_ ?_⟩
  · rintro w u s ⟨x, a, v, b, base, rfl, hv⟩ - -
    exact ⟨g x, a, v ∘ ix, b, base, hiy v b, hval _ _ _ _ _ _ _ hv⟩
  · rintro w u s - - - r s' c hQ - - x a v b base rfl hv
    have := hQ (g x) a (v ∘ ix) b base (hiy v b) (hval _ _ _ _ _ _ _ hv)
    rw [hF x a hv.dom]
    exact this.mono (hle _ _ (htime x a hv.dom)) (this.cost.trans (hle _ _ (htime x a hv.dom)))

/-- The result is in the input registers or is zero. `none` stands for zero. -/
theorem updates_wires {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → (Fin q → List ℕ) → Prop}
    (size : X → (Fin q → List ℕ) → ℕ) (ix : Fin B.words → Option (Fin A.words))
    (h : ∀ x v s a, dom x a → A.Holds x v s → B.Holds (F x) (fun i => (ix i).elim 0 v) s) :
    Updates A B (fun x a => (F x, a)) dom size (fun _ _ => 0) := by
  rw [updates_iff]
  refine ⟨2 * B.words, (Runs.words fun i => (ix i).elim (.inr 0) fun j =>
    .inl (Fin.castAdd q j)).conseq ?_ ?_⟩
  · intro w u s _ _ _ i z hz
    cases hi : ix i with
    | none =>
      simp only [hi, Option.elim_none, Sum.inr.injEq] at hz
      exact hz ▸ fits_zero w
    | some j => simp [hi] at hz
  · rintro w u s - - - r s' c ⟨rfl, rfl, hc⟩ - - x a v b base rfl hv
    refine Res.refl ?_ hv.arrays (by omega)
    have := h x v _ a hv.dom hv.holds
    convert this using 2 with i
    cases ix i <;> simp

/-- A branch on two registers `z` and `t`: the first program runs if `z` is smaller than `t`. -/
theorem updates_branch {A : Layout X} {B : Layout Y} {c : X → (Fin q → List ℕ) → Bool}
    {F G : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)} {dom : X → (Fin q → List ℕ) → Prop}
    {size time : X → (Fin q → List ℕ) → ℕ} (z t : Fin A.words)
    (hc : ∀ x a v s, dom x a → A.Holds x v s → (v z < v t ↔ c x a = true))
    (hF : Updates A B F (fun x a => dom x a ∧ c x a = true) size time)
    (hG : Updates A B G (fun x a => dom x a ∧ c x a = false) size time) :
    Updates A B (fun x a => if c x a then F x a else G x a) dom size time := by
  rw [updates_iff] at hF hG ⊢
  obtain ⟨C₁, hF⟩ := hF
  obtain ⟨C₂, hG⟩ := hG
  have htest : ∀ {w x a v b base s}, Valid A dom size time (C₁ + C₂ + 2) w x a v b base s →
      (test (.lt (Fin.castAdd q z) (Fin.castAdd q t)) (Fin.append v b) ↔ c x a = true) := by
    intro w x a v b base s hv
    rw [← hc x a v _ hv.dom hv.holds]
    change Fin.append v b (Fin.castAdd q z) < Fin.append v b (Fin.castAdd q t) ↔ _
    rw [Fin.append_left, Fin.append_left]
  have hroom : ∀ {C : ℕ} {T : ℕ}, C ≤ C₁ + C₂ → C * (T + 1) + 2 ≤ (C₁ + C₂ + 2) * (T + 1) := by
    intro C T hC
    have := Nat.mul_le_mul_right (T + 1) hC
    have e : (C₁ + C₂ + 2) * (T + 1) = (C₁ + C₂) * (T + 1) + 2 * T + 2 := by ring
    omega
  have hval : ∀ {C w x a v b base s} {P : X → (Fin q → List ℕ) → Prop}, C ≤ C₁ + C₂ → P x a →
      Valid A dom size time (C₁ + C₂ + 2) w x a v b base s →
      Valid A (fun x a => dom x a ∧ P x a) size time C w x a v b base s := by
    intro C w x a v b base s P hC hP hv
    exact ⟨⟨hv.dom, hP⟩, hv.base_le, hv.holds, hv.arrays, room_mono hv.room
      (by have := hroom (T := size x a) hC; omega) (by have := hroom (T := time x a) hC; omega)⟩
  refine ⟨C₁ + C₂ + 2, Runs.ite (.lt (Fin.castAdd q z) (Fin.castAdd q t)) hF hG ?_ ?_⟩
  · rintro w u s ⟨x, a, v, b, base, rfl, hv⟩ ht - -
    refine ⟨⟨x, a, v, b, base, rfl, hval (P := fun x a => c x a = true) (by omega)
      ((htest hv).mp ht) hv⟩, ?_⟩
    rintro r s' c' hQ x a v' b' base he hv
    have hct : c x a = true := (htest hv).mp (he ▸ ht)
    have hR := hQ x a v' b' base he (hval (P := fun x a => c x a = true) (by omega) hct hv)
    have h1 := hroom (T := time x a) (C := C₁) (by omega)
    have h2 := hR.cost
    simp only [hct, ite_true]
    exact hR.mono (by omega) (by omega)
  · rintro w u s ⟨x, a, v, b, base, rfl, hv⟩ ht - -
    have hf : ∀ {x a v b base}, ¬test (.lt (Fin.castAdd q z) (Fin.castAdd q t)) (Fin.append v b) →
        Valid A dom size time (C₁ + C₂ + 2) w x a v b base s → c x a = false := fun ht hv => by
      rw [htest hv] at ht
      simpa using ht
    refine ⟨⟨x, a, v, b, base, rfl, hval (P := fun x a => c x a = false) (by omega)
      (hf ht hv) hv⟩, ?_⟩
    rintro r s' c' hQ x a v' b' base he hv
    have hct : c x a = false := hf (he ▸ ht) hv
    have hR := hQ x a v' b' base he (hval (P := fun x a => c x a = false) (by omega) hct hv)
    have h1 := hroom (T := time x a) (C := C₂) (by omega)
    have h2 := hR.cost
    simp only [hct]
    exact hR.mono (by omega) (by omega)

/-- A loop that goes on while register `z` of the state is smaller than register `t` of the state. -/
theorem updates_while {A : Layout X} {S : Layout σ} (z t : Fin S.words)
    {go : X × σ → (Fin q → List ℕ) → Bool} {f L : X × σ → (Fin q → List ℕ) → σ × (Fin q → List ℕ)}
    {dom : X × σ → (Fin q → List ℕ) → Prop} {size tm T : X × σ → (Fin q → List ℕ) → ℕ}
    (hgo : ∀ x a v s, dom x a → S.Holds x.2 v s → (v z < v t ↔ go x a = true))
    (hf : Updates (A.prod S) S f (fun x a => dom x a ∧ go x a = true) size tm)
    (hdom : ∀ x a, dom x a → go x a = true →
      dom (x.1, (f x a).1) (f x a).2 ∧ size (x.1, (f x a).1) (f x a).2 ≤ size x a)
    (hstop : ∀ x a, dom x a → go x a = false → L x a = (x.2, a))
    (hstep : ∀ x a, dom x a → go x a = true → L x a = L (x.1, (f x a).1) (f x a).2 ∧
      tm x a + 1 + T (x.1, (f x a).1) (f x a).2 ≤ T x a) :
    Updates (A.prod S) S L dom size T := by
  rw [updates_iff] at hf ⊢
  obtain ⟨C, hf⟩ := hf
  let cond : Cond (A.words + S.words + q) := .lt (stIx _ _ _ z) (stIx _ _ _ t)
  let pot : (X × σ) → (Fin q → List ℕ) → ℕ := fun x a => (C + 1) * (T x a + 1)
  -- the assumptions before every test
  let Inv : ℕ → (X × σ) → (Fin q → List ℕ) → (Fin A.words → ℕ) → (Fin S.words → ℕ) →
      (Fin q → ℕ) → ℕ → Memory.State → Prop := fun w x a va vs b base s =>
    dom x a ∧ base ≤ s.frontier ∧ A.Holds x.1 va (below base s) ∧ S.Holds x.2 vs (below base s) ∧
      HoldsArrays base a b s ∧ C * (size x a + 1) ≤ w ∧ s.frontier + pot x a < 2 ^ w
  have htest : ∀ {w x a va vs b base s}, Inv w x a va vs b base s →
      (test cond (Fin.append (Fin.append va vs) b) ↔ go x a = true) := by
    rintro w x a va vs b base s ⟨h1, -, -, h4, -⟩
    rw [← hgo x a vs _ h1 h4]
    change (Fin.append (Fin.append va vs) b ∘ stIx _ _ _) z <
      (Fin.append (Fin.append va vs) b ∘ stIx _ _ _) t ↔ _
    rw [append_stIx]
  have hpot : ∀ {x a}, dom x a → go x a = true →
      C * (tm x a + 1) + 1 + pot (x.1, (f x a).1) (f x a).2 ≤ pot x a := by
    intro x a h1 h2
    have h3 := (hstep x a h1 h2).2
    have h4 := Nat.mul_le_mul_left (C + 1) h3
    have e : (C + 1) * (tm x a + 1 + T (x.1, (f x a).1) (f x a).2) =
      C * (tm x a + 1) + tm x a + 1 + (C + 1) * T (x.1, (f x a).1) (f x a).2 := by ring
    have e1 : pot (x.1, (f x a).1) (f x a).2 = (C + 1) * T (x.1, (f x a).1) (f x a).2 + (C + 1) := by
      ring
    have e2 : pot x a = (C + 1) * T x a + (C + 1) := by ring
    omega
  have hval : ∀ {w x a va vs b base s}, Inv w x a va vs b base s → go x a = true →
      Valid (A.prod S) (fun x a => dom x a ∧ go x a = true) size tm C w x a (Fin.append va vs) b
        base s := by
    rintro w x a va vs b base s ⟨h1, h2, h3, h4, h5, h6, h7⟩ hc
    refine ⟨⟨h1, hc⟩, h2, ⟨by simpa using h3, by simpa using h4⟩, h5, h6, ?_⟩
    have := hpot h1 hc
    omega
  have hnext : ∀ {w x a va vs b base s r s' c}, Inv w x a va vs b base s → go x a = true →
      Res S (f x a).1 a (f x a).2 b base s r s' c (C * (tm x a + 1)) →
      Inv w (x.1, (f x a).1) (f x a).2 va r b base s' ∧
        c + 1 + pot (x.1, (f x a).1) (f x a).2 ≤ pot x a ∧
        s'.frontier + pot (x.1, (f x a).1) (f x a).2 ≤ s.frontier + pot x a := by
    rintro w x a va vs b base s r s' c ⟨h1, h2, h3, h4, h5, h6, h7⟩ hc hR
    have hp := hpot h1 hc
    have hl := hR.le_add
    have hk := hR.cost
    obtain ⟨d1, d2⟩ := hdom x a h1 hc
    exact ⟨⟨d1, h2.trans hR.le, A.mono h3 (below_extends h2 h5 hR.same), hR.out, hR.arrays,
      (Nat.mul_le_mul_left C (by omega)).trans h6, by omega⟩, by omega, by omega⟩
  have key := Runs.loop (G := (X × σ) × (Fin q → List ℕ) × ℕ) cond
    (sel := selIx A.words S.words q) (st := stIx A.words S.words q) stIx_of_selIx selIx_stIx hf
    (fun g w u s => ∃ va vs b, u = Fin.append (Fin.append va vs) b ∧
      Inv w g.1 g.2.1 va vs b g.2.2 s)
    (fun g => pot g.1 g.2.1)
    (fun w u s r s' => ∀ x a base va vs b, u = Fin.append (Fin.append va vs) b →
      Inv w x a va vs b base s →
      Res S (L x a).1 a (L x a).2 b base s r s' 0 (pot x a)) ?_ ?_ ?_ ?_
  · have hle : ∀ x a, 5 * pot x a + 2 ≤ (5 * C + 7) * (T x a + 1) := fun x a => by
      have e : (5 * C + 7) * (T x a + 1) = 5 * pot x a + 2 * T x a + 2 := by ring
      omega
    have hinv : ∀ {w x a v b base s}, Valid (A.prod S) dom size T (5 * C + 7) w x a v b base s →
        ∃ va vs, v = Fin.append va vs ∧ Inv w x a va vs b base s := by
      intro w x a v b base s hv
      refine ⟨fun i => v (Fin.castAdd _ i), fun i => v (Fin.natAdd _ i),
        (Fin.append_castAdd_natAdd (f := v)).symm, hv.dom, hv.base_le, hv.holds.1, hv.holds.2,
        hv.arrays, ?_, ?_⟩
      · exact (Nat.mul_le_mul_right _ (by omega)).trans hv.room.1
      · have := hv.room.2
        have := hle x a
        omega
    refine ⟨5 * C + 7, key.conseq ?_ ?_⟩
    · rintro w u s ⟨x, a, v, b, base, rfl, hv⟩ - -
      obtain ⟨va, vs, rfl, hI⟩ := hinv hv
      exact ⟨(x, a, base), va, vs, b, rfl, hI⟩
    · rintro w u s - - - r s' c ⟨h1, h2⟩ - - x a v b base rfl hv
      obtain ⟨va, vs, rfl, hI⟩ := hinv hv
      have hc := h2 (x, a, base) ⟨va, vs, b, rfl, hI⟩
      have := hle x a
      exact (h1 x a base va vs b rfl hI).mono (by omega) (by simp only at hc; omega)
  · rintro ⟨x, a, base⟩ w u s ⟨va, vs, b, rfl, hI⟩ - - hc
    have hc := (htest hI).mp hc
    refine ⟨⟨x, a, _, b, base, rfl, hval hI hc⟩, ?_⟩
    rintro r s' c hQ - -
    have hR := hQ x a _ b base rfl (hval hI hc)
    obtain ⟨n1, n2, n3⟩ := hnext hI hc hR
    exact ⟨((x.1, (f x a).1), (f x a).2, base), ⟨va, r, b, upd_selIx _ _ _ _, n1⟩, n2, n3⟩
  · rintro ⟨x, a, base⟩ w w' u s s' ⟨va, vs, b, rfl, h1, h2, h3, h4, h5, h6, h7⟩ hw hfr hmem
    have hE : Extends (below base s) (below base s') :=
      ⟨le_rfl, fun c hc => hmem c (lt_of_lt_of_le hc h2)⟩
    exact ⟨va, vs, b, rfl, h1, by omega, A.mono h3 hE, S.mono h4 hE,
      holdsArrays_mono h5 ⟨hfr.ge, hmem⟩, h6.trans hw,
      by rw [hfr]; exact lt_of_lt_of_le h7 (Nat.pow_le_pow_right (by norm_num) hw)⟩
  · rintro - w u s - hc x a base va vs b rfl hI
    have hc : go x a = false := by
      rw [htest hI] at hc
      simpa using hc
    rw [append_stIx, hstop x a hI.1 hc]
    exact Res.refl hI.2.2.2.1 hI.2.2.2.2.1 (Nat.zero_le _)
  · rintro - w u s - hc r s' c hQ r₂ s₂ hrest x a base va vs b rfl hI
    have hc := (htest hI).mp hc
    have hR := hQ x a _ b base rfl (hval hI hc)
    obtain ⟨n1, n2, n3⟩ := hnext hI hc hR
    rw [upd_selIx] at hrest
    have hR' := hR.trans (hrest _ _ base va r b rfl n1)
    rw [(hstep x a hI.1 hc).1]
    exact hR'.mono (by have := hpot hI.1 hc; omega) (Nat.zero_le _)

/-- Compute the lengths `n x i` and allocate arrays of zeros with these lengths. The result is the
addresses and the lengths. -/
theorem allocArrays {A : Layout X} {dom : X → Prop} {size time : X → ℕ} :
    ∀ {q : ℕ} {n : X → Fin q → ℕ} (_ : ∀ i, Computes A .nat (fun x => n x i) dom size time),
    ∃ K, Runs (k := A.words) (l := q + q)
      (fun w v s => ∃ x, dom x ∧ A.Holds x v s ∧ Room K (size x) (time x + ∑ i, n x i) w s)
      (fun w v s r s' c => ∀ x, dom x → A.Holds x v s →
        Room K (size x) (time x + ∑ i, n x i) w s →
        ∃ b, r = Fin.append b (n x) ∧
          HoldsArrays s.frontier (fun i => List.replicate (n x i) 0) b s' ∧ Extends s s' ∧
          s'.frontier ≤ s.frontier + K * (time x + ∑ i, n x i + 1) ∧
          c ≤ K * (time x + ∑ i, n x i + 1)) := by
  intro q
  induction q with
  | zero =>
    intro n _
    refine ⟨1, (Runs.words (l := 0 + 0) fun i => i.elim0).conseq (fun _ _ _ _ _ _ i => i.elim0) ?_⟩
    rintro w v s - - - r s' c ⟨-, rfl, hc⟩ - - x - - -
    exact ⟨Fin.elim0, funext fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, ⟨le_rfl, fun _ _ => rfl⟩, Nat.le_add_right _ _, by omega⟩
  | succ q ih =>
    intro n hn
    obtain ⟨K₁, h₁⟩ := ih (n := fun x i => n x i.castSucc) fun i => hn i.castSucc
    obtain ⟨K₂, h₂⟩ := allocOne (hn (Fin.last q))
    have hK : ∀ t m a : ℕ, K₁ * (t + m + 1) + K₂ * (t + a + 1) + (8 * q + 11) ≤
        (K₁ + K₂ + 8 * q + 11) * (t + (m + a) + 1) := fun t m a => by
      have e : (K₁ + K₂ + 8 * q + 11) * (t + (m + a) + 1) =
        K₁ * (t + m + 1) + K₂ * (t + a + 1) + (8 * q + 11) + K₁ * a + K₂ * m +
          (8 * q + 11) * (t + (m + a)) := by ring
      omega
    refine ⟨K₁ + K₂ + 8 * q + 11, Runs.out (l := q + q + (1 + 1)) (Runs.keep h₁
      (h₂.reindex (Fin.castAdd (q + q))) (Q' := fun w v s r s' c =>
        ∀ x, dom x → A.Holds x v s →
          Room (K₁ + K₂ + 8 * q + 11) (size x) (time x + ∑ i, n x i) w s →
          ∃ b a, r = Fin.append (Fin.append b fun i => n x i.castSucc)
              (Fin.append (fun _ : Fin 1 => n x (Fin.last q)) fun _ : Fin 1 => a) ∧
            HoldsArrays s.frontier (fun i => List.replicate (n x i) 0) (Fin.snoc b a) s' ∧
            Extends s s' ∧
            s'.frontier ≤ s.frontier + (K₁ + K₂ + 8 * q + 11) * (time x + ∑ i, n x i + 1) ∧
            c + 4 * q + 5 ≤ (K₁ + K₂ + 8 * q + 11) * (time x + ∑ i, n x i + 1)) ?_)
      (fun i => .inl (Fin.append
        (Fin.snoc (α := fun _ => Fin (q + q + (1 + 1))) (fun i => Fin.castAdd (1 + 1) (Fin.castAdd q i))
          (Fin.natAdd (q + q) (Fin.natAdd 1 0)))
        (Fin.snoc (α := fun _ => Fin (q + q + (1 + 1))) (fun i => Fin.castAdd (1 + 1) (Fin.natAdd q i))
          (Fin.natAdd (q + q) (Fin.castAdd 1 0))) i)) ?_⟩
    · have hr₁ : ∀ {w x s}, Room (K₁ + K₂ + 8 * q + 11) (size x) (time x + ∑ i, n x i) w s →
          Room K₁ (size x) (time x + ∑ i : Fin q, n x i.castSucc) w s := fun {w x s} hr => by
        rw [Fin.sum_univ_castSucc] at hr
        refine room_mono hr (Nat.mul_le_mul_right _ (by omega)) ?_
        have := hK (time x) (∑ i : Fin q, n x i.castSucc) (n x (Fin.last q))
        omega
      have hcomp : ∀ (v : Fin A.words → ℕ) (r : Fin (q + q) → ℕ),
          Fin.append v r ∘ Fin.castAdd (q + q) = v := fun v r => funext fun i => Fin.append_left _ _ _
      have hr₂ : ∀ {w x s s₁}, Room (K₁ + K₂ + 8 * q + 11) (size x) (time x + ∑ i, n x i) w s →
          s₁.frontier ≤ s.frontier + K₁ * (time x + ∑ i : Fin q, n x i.castSucc + 1) →
          Room K₂ (size x) (time x + n x (Fin.last q)) w s₁ := fun {w x s s₁} hr hf => by
        rw [Fin.sum_univ_castSucc] at hr
        refine room_mono hr (Nat.mul_le_mul_right _ (by omega)) ?_
        have := hK (time x) (∑ i : Fin q, n x i.castSucc) (n x (Fin.last q))
        omega
      rintro w v s ⟨x, hx, hA, hr⟩ hv hs
      refine ⟨⟨x, hx, hA, hr₁ hr⟩, ?_⟩
      rintro r s₁ c hQ - -
      rw [hcomp]
      obtain ⟨-, -, -, h3, h4, -⟩ := hQ x hx hA (hr₁ hr)
      refine ⟨⟨x, hx, A.mono hA h3, hr₂ hr h4⟩, ?_⟩
      rintro r' s₂ c' hQ' c'' hc x hx hA hr
      obtain ⟨b, rfl, h2, h3, h4, h5⟩ := hQ x hx hA (hr₁ hr)
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hQ' x hx (A.mono hA h3) (hr₂ hr h4)
      have hle := hK (time x) (∑ i : Fin q, n x i.castSucc) (n x (Fin.last q))
      rw [Fin.sum_univ_castSucc]
      refine ⟨b, r' (Fin.natAdd 1 0), ?_, ?_, h3.trans g5, by omega, by omega⟩
      · congr 1
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left, Fin.eq_zero i, g1]
        · rw [Fin.append_right, Fin.eq_zero i]
      · have hm := holdsArrays_mono h2 g5
        have hold : ∀ i, b i + n x i.castSucc ≤ s₁.frontier := fun i => by
          simpa using h2.le_frontier i
        refine ⟨fun i => ?_, fun i => ?_, fun i j hj => ?_, fun i i' hne => ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using h3.frontier_le.trans g2
          · simpa using h2.base_le i
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using g3.ge
          · simpa using hm.le_frontier i
        · rw [List.getElem_replicate]
          rw [List.length_replicate] at hj
          revert hj
          refine Fin.lastCases (fun hj => ?_) (fun i hj => ?_) i
          · rw [Fin.snoc_last]
            exact g4 _ (by omega) (by omega)
          · rw [Fin.snoc_castSucc]
            exact (hm.entry i j (by simpa using hj)).trans (List.getElem_replicate _)
        · simp only [List.length_replicate]
          revert hne
          refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun i' => ?_) i'
          · intro h
            exact absurd rfl h
          · intro _
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact .inr ((hold i').trans g2)
          · intro _
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact .inl ((hold i).trans g2)
          · intro h
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            simpa using h2.disjoint i i' fun e => h (e ▸ rfl)
    · rintro w v s - - - r s' c hQ - -
      refine ⟨fun i z hz => by simp at hz, ?_⟩
      intro c' hc' x hx hA hr
      obtain ⟨b, a, rfl, h2, h3, h4, h5⟩ := hQ x hx hA hr
      refine ⟨Fin.snoc b a, ?_, h2, h3, h4, by omega⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.lastCases ?_ (fun i => ?_) i <;>
        simp only [Sum.elim_inl, Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc]

/-- The registers of a table with the addresses `b` and the lengths `n`: entry `i` has the cells `2 i`
and `2 i + 1`. The number `d` stands for a register that is not used. -/
def tableSrc {k : ℕ} (q : ℕ) (d : Fin k) (b n : Fin q → Fin k) (j : ℕ) : Fin k :=
  if h : j / 2 < q then if j % 2 = 0 then b ⟨j / 2, h⟩ else n ⟨j / 2, h⟩ else d

/-- A table of addresses and lengths stores a vector of lists. -/
theorem vec_holds {a : Fin q → List ℕ} {b : Fin q → ℕ} {base p : ℕ} {s : Memory.State}
    {v : Fin 2 → ℕ} (h0 : v 0 = p) (h1 : v 1 = q) (ha : HoldsArrays base a b s)
    (hp : p + q * 2 ≤ s.frontier)
    (ht : ∀ i : Fin q, s.mem (p + i * 2) = b i ∧ s.mem (p + i * 2 + 1) = (a i).length) :
    (Layout.vec q Layout.nat.list).Holds a v s := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · change v 1 = (List.ofFn a).length
    rw [h1, List.length_ofFn]
  · change v 0 + (List.ofFn a).length * 2 ≤ s.frontier
    rw [h0, List.length_ofFn]
    exact hp
  · have hi' : i < q := by
      have : i < (List.ofFn a).length := hi
      rwa [List.length_ofFn] at this
    obtain ⟨t0, t1⟩ := ht ⟨i, hi'⟩
    have e : (List.ofFn a)[i]'(by rwa [List.length_ofFn]) = a ⟨i, hi'⟩ := List.getElem_ofFn _
    change Layout.nat.list.Holds ((List.ofFn a)[i]'(by rwa [List.length_ofFn]))
      (fun j : Fin 2 => s.mem (v 0 + i * 2 + j)) s
    rw [e, h0]
    refine ⟨t1, ?_, fun j hj => ?_⟩
    · change s.mem (p + i * 2 + 0) + (a ⟨i, hi'⟩).length * 1 ≤ s.frontier
      rw [Nat.add_zero, t0, Nat.mul_one]
      exact ha.le_frontier _
    · change s.mem (s.mem (p + i * 2 + 0) + j * 1 + 0) = _
      rw [Nat.add_zero, Nat.add_zero, t0, Nat.mul_one]
      exact ha.entry ⟨i, hi'⟩ j hj

end ArrayRuns

open ArrayRuns

/-! ## The rules -/

/-- Read entry `j` of array `i`. -/
theorem Updates.read (i : Fin q) (size : ℕ → (Fin q → List ℕ) → ℕ) :
    Updates .nat .nat (fun j a => ((a i)[j]?.getD 0, a)) (fun j a => j < (a i).length) size
      (fun _ _ => 0) := by
  rw [updates_iff]
  have hlt : ∀ {w x a v b base s},
      Valid (q := q) .nat (fun j a => j < (a i).length) size (fun _ _ => 0) 7 w x a v b base s →
      Fin.append v b (Fin.natAdd _ i) + Fin.append v b (Fin.castAdd q (0 : Fin 1)) = b i + x ∧
        x < (a i).length ∧ b i + x < s.frontier := by
    intro w x a v b base s hv
    have h0 : v (0 : Fin 1) = x := hv.holds
    have h1 : x < (a i).length := hv.dom
    have h2 := hv.arrays.le_frontier i
    have e1 : Fin.append v b (Fin.castAdd q (0 : Fin 1)) = v (0 : Fin 1) := Fin.append_left _ _ _
    have e2 : Fin.append v b (Fin.natAdd _ i) = b i := Fin.append_right _ _ _
    rw [e1, e2, h0]
    omega
  refine ⟨7, (readSum (Fin.natAdd _ i) (Fin.castAdd q (0 : Fin 1))).conseq ?_ ?_⟩
  · rintro w u s ⟨x, a, v, b, base, rfl, hv⟩ - -
    exact lt_of_eq_of_lt (hlt hv).1 (hlt hv).2.2
  · rintro w u s - - - r s' c ⟨r0, rfl, hc⟩ - - x a v b base rfl hv
    obtain ⟨e, h1, -⟩ := hlt hv
    refine Res.refl ?_ hv.arrays (by omega)
    change r 0 = (a i)[x]?.getD 0
    refine r0.trans ((congrArg s'.mem e).trans ?_)
    rw [hv.arrays.entry i x h1, List.getElem?_eq_getElem h1]
    rfl

/-- Write the word `x.2` to entry `x.1` of array `i`. -/
theorem Updates.write (i : Fin q) (size : ℕ × ℕ → (Fin q → List ℕ) → ℕ) :
    Updates (.prod .nat .nat) .unit
      (fun x a => ((), Function.update a i ((a i).set x.1 x.2))) (fun x a => x.1 < (a i).length) size
      (fun _ _ => 0) := by
  rw [updates_iff]
  have hlt : ∀ {w x a v b base s},
      Valid (q := q) (.prod .nat .nat) (fun x a => x.1 < (a i).length) size (fun _ _ => 0) 7
        w x a v b base s →
      Fin.append v b (Fin.natAdd _ i) + Fin.append v b (Fin.castAdd q (0 : Fin (1 + 1))) =
        b i + x.1 ∧ Fin.append v b (Fin.castAdd q (1 : Fin (1 + 1))) = x.2 ∧
        x.1 < (a i).length ∧ b i + x.1 < s.frontier := by
    intro w x a v b base s hv
    have h0 : v (0 : Fin (1 + 1)) = x.1 := hv.holds.1
    have h0' : v (1 : Fin (1 + 1)) = x.2 := hv.holds.2
    have h1 : x.1 < (a i).length := hv.dom
    have h2 := hv.arrays.le_frontier i
    have e1 : ∀ j : Fin (1 + 1), Fin.append v b (Fin.castAdd q j) = v j :=
      fun j => Fin.append_left _ _ _
    have e2 : Fin.append v b (Fin.natAdd _ i) = b i := Fin.append_right _ _ _
    rw [e1, e1, e2, h0, h0']
    omega
  refine ⟨7, (writeSum (Fin.natAdd _ i) (Fin.castAdd q (0 : Fin (1 + 1)))
    (Fin.castAdd q (1 : Fin (1 + 1)))).conseq ?_ ?_⟩
  · rintro w u s ⟨x, a, v, b, base, rfl, hv⟩ - -
    exact lt_of_eq_of_lt (hlt hv).1 (hlt hv).2.2.2
  rintro w u s - - - r s' c ⟨hs', hc⟩ - - x a v b base rfl hv
  obtain ⟨e, e', h1, h⟩ := hlt hv
  obtain rfl : s' = ⟨Function.update s.mem (b i + x.1) x.2, s.frontier⟩ :=
    hs'.trans (congrArg₂ (fun A V => (⟨Function.update s.mem A V, s.frontier⟩ : Memory.State)) e e')
  have hlen : ∀ i', (Function.update a i ((a i).set x.1 x.2) i').length = (a i').length := by
    intro i'
    by_cases hi : i' = i
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  refine ⟨trivial, ⟨hv.arrays.base_le, fun i' => ?_, fun i' j hj => ?_, fun i' i'' hne => ?_⟩, hlen,
    le_rfl, Nat.le_add_right _ _, fun c hc hi => ?_, by omega⟩
  · rw [hlen]
    exact hv.arrays.le_frontier i'
  · change Function.update s.mem (b i + x.1) x.2 (b i' + j) = _
    have hj' : j < (a i').length := by rwa [hlen] at hj
    by_cases hi : i' = i
    · subst hi
      simp only [Function.update_self, List.getElem_set]
      by_cases hjx : x.1 = j
      · subst hjx
        simp
      · rw [Function.update_of_ne (by omega), ite_eq_right hjx]
        exact hv.arrays.entry i' j hj'
    · have hd := hv.arrays.disjoint i' i hi
      rw [Function.update_of_ne (by omega)]
      simp only [Function.update_of_ne hi]
      exact hv.arrays.entry i' j hj'
  · rw [hlen, hlen]
    exact hv.arrays.disjoint i' i'' hne
  · have := hi i
    exact Function.update_of_ne (by omega) _ _

/-- A program that does not use the arrays, and whose result is stored in registers. -/
theorem Updates.of_computes {A : Layout X} {B : Layout Y} (hB : B.IsWords) {F : X → Y} {dom : X → Prop}
    {size time : X → ℕ} (h : Computes A B F dom size time) :
    Updates (q := q) A B (fun x a => (F x, a)) (fun x _ => dom x) (fun x _ => size x)
      (fun x _ => time x) := by
  rw [updates_iff]
  obtain ⟨C, h⟩ := computes_iff.mp h
  have hval : ∀ {w x a v b base s}, Valid (q := q) A (fun x _ => dom x) (fun x _ => size x)
      (fun x _ => time x) C w x a v b base s → A.Holds x v s := fun hv =>
    A.mono hv.holds ⟨hv.base_le, fun _ _ => rfl⟩
  have hcomp : ∀ (v : Fin A.words → ℕ) (b : Fin q → ℕ), Fin.append v b ∘ Fin.castAdd q = v :=
    fun v b => funext fun i => Fin.append_left _ _ _
  refine ⟨C, (h.reindex (Fin.castAdd q)).conseq ?_ ?_⟩
  · rintro w u s ⟨x, a, v, b, base, rfl, hv⟩ - -
    exact ⟨x, hv.dom, by rw [hcomp]; exact hval hv, hv.room⟩
  · rintro w u s - - - r s' c hQ - - x a v b base rfl hv
    obtain ⟨h1, h2, h3, h4⟩ := hQ x hv.dom (by rw [hcomp]; exact hval hv) hv.room
    exact ⟨hB _ _ _ _ h1, holdsArrays_mono hv.arrays h2, fun _ => rfl, h2.frontier_le, h3,
      fun c hc _ => h2.mem_eq c hc, h4⟩

/-- The result is already in the input registers or below the base, in another order. -/
theorem Updates.rewire {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → (Fin q → List ℕ) → Prop}
    (size : X → (Fin q → List ℕ) → ℕ) (ix : Fin B.words → Fin A.words)
    (h : ∀ x v s a, dom x a → A.Holds x v s → B.Holds (F x) (v ∘ ix) s) :
    Updates A B (fun x a => (F x, a)) dom size (fun _ _ => 0) := by
  exact updates_wires size (fun i => some (ix i)) fun x v s a hx hA => h x v s a hx hA

/-- One program after another. The second one gets the input and the result of the first one, and the
arrays as the first one leaves them. -/
theorem Updates.bind {A : Layout X} {B : Layout Y} {C : Layout Z}
    {F : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)}
    {G : X × Y → (Fin q → List ℕ) → Z × (Fin q → List ℕ)}
    {dom : X → (Fin q → List ℕ) → Prop} {dom' : X × Y → (Fin q → List ℕ) → Prop}
    {size time : X → (Fin q → List ℕ) → ℕ} {size' time' : X × Y → (Fin q → List ℕ) → ℕ}
    (hF : Updates A B F dom size time) (hG : Updates (A.prod B) C G dom' size' time')
    (hdom : ∀ x a, dom x a → dom' (x, (F x a).1) (F x a).2 ∧
      size' (x, (F x a).1) (F x a).2 ≤ size x a) :
    Updates A C (fun x a => G (x, (F x a).1) (F x a).2) dom size
      (fun x a => time x a + time' (x, (F x a).1) (F x a).2) := by
  rw [updates_iff] at hF hG ⊢
  obtain ⟨C₁, hF⟩ := hF
  obtain ⟨C₂, hG⟩ := hG
  -- the second program gets its registers in another order
  have hiy : ∀ (v : Fin A.words → ℕ) (b : Fin q → ℕ) (r : Fin B.words → ℕ),
      Fin.append (Fin.append v b) r ∘ swapIx A.words B.words q =
        Fin.append (Fin.append v r : Fin (A.prod B).words → ℕ) b := fun v b r => append_swapIx v b r
  have hmid : ∀ w x a v b base s r s₁ c, Valid A dom size
      (fun x a => time x a + time' (x, (F x a).1) (F x a).2) (C₁ + C₂ + 1) w x a v b base s →
      Res B (F x a).1 a (F x a).2 b base s r s₁ c (C₁ * (time x a + 1)) →
      Valid (A.prod B) dom' size' time' C₂ w (x, (F x a).1) (F x a).2 (Fin.append v r) b base s₁ := by
    intro w x a v b base s r s₁ c hv hR
    obtain ⟨d1, d2⟩ := hdom x a hv.dom
    refine ⟨d1, hv.base_le.trans hR.le, ⟨?_, ?_⟩, hR.arrays, room_mono hv.room ?_ ?_⟩
    · have := A.mono hv.holds (below_extends hv.base_le hv.arrays hR.same)
      simpa using this
    · simpa using hR.out
    · exact Nat.mul_le_mul (by omega) (by omega)
    · have := hR.le_add
      have e : (C₁ + C₂ + 1) * (time x a + time' (x, (F x a).1) (F x a).2 + 1) =
        C₁ * (time x a + 1) + C₂ * (time' (x, (F x a).1) (F x a).2 + 1) +
          C₁ * time' (x, (F x a).1) (F x a).2 + C₂ * time x a +
          (time x a + time' (x, (F x a).1) (F x a).2 + 1) := by ring
      omega
  have hval : ∀ w x a v b base s, Valid A dom size
      (fun x a => time x a + time' (x, (F x a).1) (F x a).2) (C₁ + C₂ + 1) w x a v b base s →
      Valid A dom size time C₁ w x a v b base s := fun w x a v b base s hv =>
    ⟨hv.dom, hv.base_le, hv.holds, hv.arrays, room_mono hv.room
      (Nat.mul_le_mul (by omega) le_rfl)
      (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _)⟩
  refine ⟨C₁ + C₂ + 1, Runs.bind hF (hG.reindex (swapIx A.words B.words q)) ?_⟩
  rintro w u s ⟨x, a, v, b, base, rfl, hv⟩ hu hs
  refine ⟨⟨x, a, v, b, base, rfl, hval _ _ _ _ _ _ _ hv⟩, ?_⟩
  rintro r s₁ c hQ - -
  have hR := hQ x a v b base rfl (hval _ _ _ _ _ _ _ hv)
  refine ⟨⟨_, _, _, _, base, hiy v b r, hmid _ _ _ _ _ _ _ _ _ _ hv hR⟩, ?_⟩
  rintro r' s₂ c' hQ' x a v' b' base he hv
  have hR := hQ x a v' b' base he (hval _ _ _ _ _ _ _ hv)
  have hR' := hQ' _ _ _ _ base (by rw [he]; exact hiy v' b' r) (hmid _ _ _ _ _ _ _ _ _ _ hv hR)
  have := hR.trans hR'
  have e : (C₁ + C₂ + 1) * (time x a + time' (x, (F x a).1) (F x a).2 + 1) =
    C₁ * (time x a + 1) + C₂ * (time' (x, (F x a).1) (F x a).2 + 1) +
      C₁ * time' (x, (F x a).1) (F x a).2 + C₂ * time x a +
      (time x a + time' (x, (F x a).1) (F x a).2 + 1) := by ring
  have hc := this.cost
  exact this.mono (by omega) (by omega)

/-- A branch. The condition does not change the arrays. -/
theorem Updates.ite {A : Layout X} {B : Layout Y} {c : X → (Fin q → List ℕ) → Bool}
    {F G : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)} {dom : X → (Fin q → List ℕ) → Prop}
    {size time time' : X → (Fin q → List ℕ) → ℕ}
    (hc : Updates A .bool (fun x a => (c x a, a)) dom size time)
    (hF : Updates A B F (fun x a => dom x a ∧ c x a = true) size time')
    (hG : Updates A B G (fun x a => dom x a ∧ c x a = false) size time') :
    Updates A B (fun x a => if c x a then F x a else G x a) dom size
      (fun x a => time x a + time' x a) := by
  -- compute the condition, then a zero, and compare the two registers
  have h0 : Updates (q := q) (A.prod .bool) .bool (fun _ a => (false, a))
      (fun x a => dom x.1 a ∧ x.2 = c x.1 a) (fun x a => size x.1 a) (fun _ _ => 0) :=
    updates_wires _ (fun _ => none) fun _ _ _ _ _ _ => rfl
  have hF' : Updates ((A.prod .bool).prod .bool) B (fun x a => F x.1.1 a)
      (fun x a => (dom x.1.1 a ∧ x.1.2 = c x.1.1 a ∧ x.2 = false) ∧ x.1.2 = true)
      (fun x a => size x.1.1 a) (fun x a => time' x.1.1 a) :=
    updates_precomp hF (fun x => x.1.1) (fun i => Fin.castAdd 1 (Fin.castAdd 1 i)) 1
      (fun _ _ _ h => h.1.1) (fun x a h => ⟨h.1.1, h.1.2.1 ▸ h.2⟩) (fun _ _ _ => rfl)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  have hG' : Updates ((A.prod .bool).prod .bool) B (fun x a => G x.1.1 a)
      (fun x a => (dom x.1.1 a ∧ x.1.2 = c x.1.1 a ∧ x.2 = false) ∧ x.1.2 = false)
      (fun x a => size x.1.1 a) (fun x a => time' x.1.1 a) :=
    updates_precomp hG (fun x => x.1.1) (fun i => Fin.castAdd 1 (Fin.castAdd 1 i)) 1
      (fun _ _ _ h => h.1.1) (fun x a h => ⟨h.1.1, h.1.2.1 ▸ h.2⟩) (fun _ _ _ => rfl)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega)
  have hb := updates_branch (c := fun x _ => x.1.2)
    (show Fin ((A.prod .bool).prod .bool).words from Fin.natAdd (A.words + 1) (0 : Fin 1))
    (show Fin ((A.prod .bool).prod .bool).words from
      Fin.castAdd 1 (Fin.natAdd A.words (0 : Fin 1))) (fun x a v s hx hv => by
        have h1 : v (Fin.castAdd 1 (Fin.natAdd A.words (0 : Fin 1))) = x.1.2.toNat := hv.1.2
        have h2 : v (Fin.natAdd (A.words + 1) (0 : Fin 1)) = x.2.toNat := hv.2
        change v (Fin.natAdd (A.words + 1) (0 : Fin 1)) <
          v (Fin.castAdd 1 (Fin.natAdd A.words (0 : Fin 1))) ↔ _
        rw [h1, h2, hx.2.2]
        cases x.1.2 <;> simp) hF' hG'
  have h := hc.bind (h0.bind hb fun x a h => ⟨⟨h.1, h.2, rfl⟩, le_rfl⟩)
    fun x a h => ⟨⟨h, rfl⟩, le_rfl⟩
  exact updates_precomp h id id 1 (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- A loop: while `go` holds, replace the state `s`, which is stored in registers, and the arrays by `f`.
The function `L` is the result, given by its two equations. The bound `T` pays for every pass. -/
theorem Updates.loop {A : Layout X} {S : Layout σ} (hS : S.IsWords)
    {go : X × σ → (Fin q → List ℕ) → Bool} {f L : X × σ → (Fin q → List ℕ) → σ × (Fin q → List ℕ)}
    {dom : X × σ → (Fin q → List ℕ) → Prop} {size t T : X × σ → (Fin q → List ℕ) → ℕ}
    (hgo : Updates (A.prod S) .bool (fun x a => (go x a, a)) dom size t)
    (hf : Updates (A.prod S) S f (fun x a => dom x a ∧ go x a = true) size t)
    (hdom : ∀ x a, dom x a → go x a = true →
      dom (x.1, (f x a).1) (f x a).2 ∧ size (x.1, (f x a).1) (f x a).2 ≤ size x a)
    (hstop : ∀ x a, dom x a → go x a = false → L x a = (x.2, a) ∧ t x a + 1 ≤ T x a)
    (hstep : ∀ x a, dom x a → go x a = true → L x a = L (x.1, (f x a).1) (f x a).2 ∧
      t x a + 1 + T (x.1, (f x a).1) (f x a).2 ≤ T x a) :
    Updates (A.prod S) S L dom size T := by
  have _ := hS
  -- the state of the machine's loop also has the value of the test and a zero
  let S' : Layout (σ × (Bool × Bool)) := S.prod (Layout.bool.prod .bool)
  let zr : Fin S'.words := Fin.natAdd S.words (Fin.natAdd 1 (0 : Fin 1))
  let fl : Fin S'.words := Fin.natAdd S.words (Fin.castAdd 1 (0 : Fin 1))
  let old : X × (σ × (Bool × Bool)) → X × σ := fun x => (x.1, x.2.1)
  let dom' : X × (σ × (Bool × Bool)) → (Fin q → List ℕ) → Prop := fun x a =>
    dom (old x) a ∧ x.2.2 = (go (old x) a, false)
  let ixOld : Fin (A.prod S).words → Fin (A.prod S').words :=
    Fin.append (Fin.castAdd S'.words) fun i => Fin.natAdd A.words (Fin.castAdd _ i)
  have hold : ∀ x v s, (A.prod S').Holds x v s → (A.prod S).Holds (old x) (v ∘ ixOld) s := by
    intro x v s h
    refine ⟨?_, ?_⟩
    · exact holds_congr h.1 fun i => congrArg v (Fin.append_left _ _ i)
    · exact holds_congr h.2.1 fun i => congrArg v (Fin.append_right _ _ i)
  -- put a new state, its test, and a zero together
  have hpack : ∀ {U : Type _} {D : Layout U} (g : U → σ) (ix : Fin S.words → Fin D.words)
      (_ : ∀ x v s, D.Holds x v s → S.Holds (g x) (v ∘ ix) s)
      (dm : U × Bool → (Fin q → List ℕ) → Prop) (sz : U × Bool → (Fin q → List ℕ) → ℕ),
      Updates (q := q) (D.prod .bool) S' (fun x a => ((g x.1, (x.2, false)), a)) dm sz
        (fun _ _ => 0) := by
    intro U D g ix hg dm sz
    refine updates_wires sz (Fin.append (fun i => some (Fin.castAdd 1 (ix i)))
      (Fin.append (fun _ : Fin 1 => some (Fin.natAdd D.words (0 : Fin 1))) fun _ : Fin 1 => none))
      fun x v s a _ h => ⟨?_, ?_, ?_⟩
    · exact holds_congr (hg _ _ _ h.1) fun i =>
        congrArg (fun o => Option.elim o 0 v) (Fin.append_left _ _ i)
    · have h2 : v (Fin.natAdd D.words (0 : Fin 1)) = x.2.toNat := h.2
      change (Fin.append (fun i => some (Fin.castAdd 1 (ix i)))
        (Fin.append (fun _ : Fin 1 => some (Fin.natAdd D.words (0 : Fin 1))) fun _ : Fin 1 => none)
        (Fin.natAdd S.words (Fin.castAdd 1 (0 : Fin 1)))).elim 0 v = _
      rw [Fin.append_right, Fin.append_left]
      exact h2
    · change (Fin.append (fun i => some (Fin.castAdd 1 (ix i)))
        (Fin.append (fun _ : Fin 1 => some (Fin.natAdd D.words (0 : Fin 1))) fun _ : Fin 1 => none)
        (Fin.natAdd S.words (Fin.natAdd 1 (0 : Fin 1)))).elim 0 v = _
      rw [Fin.append_right, Fin.append_right]
      rfl
  have htT : ∀ x a, dom x a → t x a + 1 ≤ T x a := fun x a hx => by
    cases hg : go x a with
    | false => exact (hstop x a hx hg).2
    | true => have := (hstep x a hx hg).2; omega
  -- one pass: the body, then the next test
  let f' : X × (σ × (Bool × Bool)) → (Fin q → List ℕ) → (σ × (Bool × Bool)) × (Fin q → List ℕ) :=
    fun x a => (((f (old x) a).1, (go (x.1, (f (old x) a).1) (f (old x) a).2, false)),
      (f (old x) a).2)
  have hbody : Updates (A.prod S') S' f' (fun x a => dom' x a ∧ x.2.2.1 = true)
      (fun x a => size (old x) a)
      (fun x a => t (old x) a + t (x.1, (f (old x) a).1) (f (old x) a).2) := by
    have h1 : Updates (A.prod S') S (fun x a => f (old x) a) (fun x a => dom' x a ∧ x.2.2.1 = true)
        (fun x a => size (old x) a) (fun x a => t (old x) a) :=
      updates_precomp hf old ixOld 1 hold
        (fun x a h => ⟨h.1.1, by have := h.2; rw [h.1.2] at this; exact this⟩)
        (fun _ _ _ => rfl) (fun _ _ _ => by omega) (fun _ _ _ => by omega)
    have h2 : Updates ((A.prod S').prod S) .bool (fun x a => (go (x.1.1, x.2) a, a))
        (fun x a => dom (x.1.1, x.2) a) (fun x a => size (x.1.1, x.2) a)
        (fun x a => t (x.1.1, x.2) a) :=
      updates_precomp hgo (fun x => (x.1.1, x.2))
        (Fin.append (fun i => Fin.castAdd S.words (Fin.castAdd S'.words i))
          (Fin.natAdd (A.words + S'.words))) 1
        (fun x v s h => ⟨holds_congr h.1.1 fun i => congrArg v (Fin.append_left _ _ i),
          holds_congr h.2 fun i => congrArg v (Fin.append_right _ _ i)⟩)
        (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => by omega) (fun _ _ _ => by omega)
    have h3 := hpack (D := (A.prod S').prod S) (fun x => x.2) (Fin.natAdd (A.words + S'.words))
      (fun _ _ _ h => h.2) (fun _ _ => True) (fun x a => size (x.1.1.1, x.1.2) a)
    have h := h1.bind (h2.bind h3 fun x a _ => ⟨trivial, le_rfl⟩) fun x a h =>
      hdom _ _ h.1.1 (by have := h.2; rw [h.1.2] at this; exact this)
    exact updates_precomp h id id 1 (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  -- the loop
  have hloop : Updates (A.prod S') S'
      (fun x a => (((L (old x) a).1, (false, false)), (L (old x) a).2)) dom'
      (fun x a => size (old x) a) (fun x a => 2 * T (old x) a - t (old x) a) := by
    refine updates_while zr fl (go := fun x _ => x.2.2.1) ?_ hbody ?_ ?_ ?_
    · intro x a v s hx hv
      have h1 : v fl = x.2.2.1.toNat := hv.2.1
      have h2 : v zr = x.2.2.2.toNat := hv.2.2
      rw [h1, h2, hx.2]
      cases go (old x) a <;> simp
    · intro x a hx hg
      have hg : go (old x) a = true := by rw [hx.2] at hg; exact hg
      obtain ⟨d1, d2⟩ := hdom _ _ hx.1 hg
      exact ⟨⟨d1, rfl⟩, d2⟩
    · intro x a hx hg
      have hg : go (old x) a = false := by rw [hx.2] at hg; exact hg
      have h2 := hx.2
      rw [hg] at h2
      rw [(hstop _ _ hx.1 hg).1, ← h2]
    · intro x a hx hg
      have hg : go (old x) a = true := by rw [hx.2] at hg; exact hg
      obtain ⟨e1, e2⟩ := hstep _ _ hx.1 hg
      have hd := (hdom _ _ hx.1 hg).1
      have h1 := htT _ _ hd
      refine ⟨by rw [e1], ?_⟩
      change t (old x) a + t ((old x).1, (f (old x) a).1) (f (old x) a).2 + 1 +
        (2 * T ((old x).1, (f (old x) a).1) (f (old x) a).2 -
          t ((old x).1, (f (old x) a).1) (f (old x) a).2) ≤ _
      omega
  -- the first test, the loop, and the state without the test
  have h1 := hpack (D := A.prod S) (fun x => x.2) (Fin.natAdd A.words) (fun _ _ _ h => h.2)
    (fun x a => dom x.1 a ∧ x.2 = go x.1 a) (fun x a => size x.1 a)
  have h2 : Updates (((A.prod S).prod .bool).prod S') S'
      (fun x a => (((L (x.1.1.1, x.2.1) a).1, (false, false)), (L (x.1.1.1, x.2.1) a).2))
      (fun x a => dom' (x.1.1.1, x.2) a) (fun x a => size (x.1.1.1, x.2.1) a)
      (fun x a => 2 * T (x.1.1.1, x.2.1) a) :=
    updates_precomp hloop (fun x => (x.1.1.1, x.2))
      (Fin.append (fun i => Fin.castAdd S'.words (Fin.castAdd 1 (Fin.castAdd S.words i)))
        (Fin.natAdd (A.words + S.words + 1))) 1
      (fun x v s h => ⟨holds_congr h.1.1.1 fun i => congrArg v (Fin.append_left _ _ i),
        holds_congr h.2 fun i => congrArg v (Fin.append_right _ _ i)⟩)
      (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => by simp only [old]; omega)
      (fun _ _ _ => by simp only [old]; omega)
  have h3 : Updates (q := q) ((((A.prod S).prod .bool).prod S').prod S') S (fun x a => (x.2.1, a))
      (fun _ _ => True) (fun _ _ => 0) (fun _ _ => 0) :=
    updates_wires _ (fun i => some (Fin.natAdd (A.words + S.words + 1 + S'.words) (Fin.castAdd _ i)))
      fun x v s a _ h => h.2.1
  have h := hgo.bind (h1.bind (h2.bind h3 fun x a _ => ⟨trivial, Nat.zero_le _⟩)
    fun x a h => ⟨⟨h.1, by rw [h.2]⟩, le_rfl⟩) fun x a h => ⟨⟨h, rfl⟩, le_rfl⟩
  exact updates_precomp h id id 3 (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ => rfl)
    (fun _ _ _ => by simp only [id]; omega)
    (fun x a hx => by
      have := htT x a hx
      change t x a + (0 + (2 * T x a + 0)) ≤ 3 * (T x a + 1)
      omega)

/-- Allocate `q` arrays with `n x i` zeros each, run a program that overwrites them, and return its result
and the final arrays. The result is stored in registers. -/
theorem Updates.run {A : Layout X} {B : Layout Y} (hB : B.IsWords)
    {F : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)} {dom : X → (Fin q → List ℕ) → Prop}
    {size time : X → (Fin q → List ℕ) → ℕ} (hF : Updates A B F dom size time)
    {n : X → Fin q → ℕ} {dom₀ : X → Prop} {size₀ time₀ : X → ℕ}
    (hn : ∀ i, Computes A .nat (fun x => n x i) dom₀ size₀ time₀)
    (hdom : ∀ x, dom₀ x → dom x (fun i => List.replicate (n x i) 0) ∧
      size x (fun i => List.replicate (n x i) 0) ≤ size₀ x) :
    Computes A (B.prod (.vec q Layout.nat.list))
      (fun x => F x fun i => List.replicate (n x i) 0) dom₀ size₀
      (fun x => time₀ x + ∑ i, n x i + time x fun i => List.replicate (n x i) 0) := by
  obtain ⟨K, h₁⟩ := allocArrays hn
  obtain ⟨C, h₂⟩ := updates_iff.mp hF
  rw [computes_iff]
  let a₀ : X → Fin q → List ℕ := fun x i => List.replicate (n x i) 0
  -- the constant and the bound for all steps together
  let D : ℕ := K + C + 60 * q + 8 * B.words + 60
  let T : X → ℕ := fun x => time₀ x + ∑ i, n x i + time x (a₀ x)
  have hT : ∀ x, K * (time₀ x + ∑ i, n x i + 1) + C * (time x (a₀ x) + 1) +
      (60 * q + 8 * B.words + 60) ≤ D * (T x + 1) := fun x => by
    have e : D * (T x + 1) = K * (time₀ x + ∑ i, n x i + 1) + C * (time x (a₀ x) + 1) +
      (60 * q + 8 * B.words + 60) + K * time x (a₀ x) + C * (time₀ x + ∑ i, n x i) +
      (60 * q + 8 * B.words + 60) * T x := by
      simp only [D, T]
      ring
    omega
  have hr₁ : ∀ {w x s}, Room D (size₀ x) (T x) w s →
      Room K (size₀ x) (time₀ x + ∑ i, n x i) w s := fun {w x s} hr =>
    room_mono hr (Nat.mul_le_mul_right _ (by omega)) (by have := hT x; omega)
  -- the arrays, and the program that overwrites them
  let ix : Fin (A.words + q) → Fin (A.words + (q + q)) :=
    Fin.append (Fin.castAdd (q + q)) fun i => Fin.natAdd A.words (Fin.castAdd q i)
  have hix : ∀ (v : Fin A.words → ℕ) (b m : Fin q → ℕ),
      Fin.append v (Fin.append b m) ∘ ix = Fin.append v b := fun v b m => by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [ix]
  have hval : ∀ {w x v s s₁ b}, dom₀ x → A.Holds x v s → Room D (size₀ x) (T x) w s →
      HoldsArrays s.frontier (a₀ x) b s₁ → Extends s s₁ →
      s₁.frontier ≤ s.frontier + K * (time₀ x + ∑ i, n x i + 1) →
      Valid A dom size time C w x (a₀ x) v b s.frontier s₁ := by
    intro w x v s s₁ b hx hA hr ha hE hf
    refine ⟨(hdom x hx).1, hE.frontier_le, A.mono hA ⟨le_rfl, hE.mem_eq⟩, ha, room_mono hr
      (Nat.mul_le_mul (by omega) (Nat.succ_le_succ (hdom x hx).2)) ?_⟩
    have := hT x
    omega
  have hAF : Runs (k := A.words) (l := q + q + B.words)
      (fun w v s => ∃ x, dom₀ x ∧ A.Holds x v s ∧ Room D (size₀ x) (T x) w s)
      (fun w v s r s' c => ∀ x, dom₀ x → A.Holds x v s → Room D (size₀ x) (T x) w s →
        ∃ b rb, r = Fin.append (Fin.append b (n x)) rb ∧
          B.Holds (F x (a₀ x)).1 rb s' ∧ HoldsArrays s.frontier (F x (a₀ x)).2 b s' ∧
          (∀ i, ((F x (a₀ x)).2 i).length = n x i) ∧ Extends s s' ∧
          s'.frontier ≤ s.frontier + K * (time₀ x + ∑ i, n x i + 1) + C * (time x (a₀ x) + 1) ∧
          c ≤ K * (time₀ x + ∑ i, n x i + 1) + C * (time x (a₀ x) + 1) +
            (4 * q + 2 * B.words + 2)) := by
    refine Runs.keep h₁ (h₂.reindex ix) ?_
    rintro w v s ⟨x, hx, hA, hr⟩ hv hs
    refine ⟨⟨x, hx, hA, hr₁ hr⟩, ?_⟩
    rintro r s₁ c hQ - -
    obtain ⟨b, hrb, g1, g2, g3, g4⟩ := hQ x hx hA (hr₁ hr)
    refine ⟨⟨x, a₀ x, v, b, s.frontier, by rw [hrb, hix], hval hx hA hr g1 g2 g3⟩, ?_⟩
    rintro r' s₂ c' hQ' c'' hc x hx hA hr
    obtain ⟨b, hrb, g1, g2, g3, g4⟩ := hQ x hx hA (hr₁ hr)
    have hR := hQ' x (a₀ x) v b s.frontier (by rw [hrb, hix]) (hval hx hA hr g1 g2 g3)
    have hl := hR.le_add
    have hk := hR.cost
    have hle := hR.le
    have hb := g1.base_le
    have hf := g2.frontier_le
    refine ⟨b, r', by rw [hrb], hB _ _ _ _ hR.out, hR.arrays, fun i => ?_, ⟨by omega, fun e he => ?_⟩,
      by omega, by omega⟩
    · rw [hR.length i, List.length_replicate]
    · exact (hR.same e (by omega) fun i => .inl (by have := hb i; omega)).trans (g2.mem_eq e he)
  -- the table of addresses and lengths, and the result
  let bIx : Fin q → Fin (A.words + (q + q + B.words)) := fun i =>
    Fin.natAdd A.words (Fin.castAdd B.words (Fin.castAdd q i))
  let nIx : Fin q → Fin (A.words + (q + q + B.words)) := fun i =>
    Fin.natAdd A.words (Fin.castAdd B.words (Fin.natAdd q i))
  have hFit : ∀ {w x} {s s₁ : Memory.State}, Room D (size₀ x) (T x) w s → s₁.frontier ≤ s.frontier +
      K * (time₀ x + ∑ i, n x i + 1) + C * (time x (a₀ x) + 1) → Fits w (s₁.frontier + q * 2) := by
    intro w x s s₁ hr hf
    have := hr.2
    have := hT x
    change _ < _
    omega
  -- a program without arrays has no register for the table to read
  have hTab : ∃ src : ℕ → Fin (A.words + (q + q + B.words) + 1), ∀ i : Fin q,
      src (i * 2) = Fin.castAdd 1 (bIx i) ∧ src (i * 2 + 1) = Fin.castAdd 1 (nIx i) := by
    refine ⟨tableSrc q (Fin.last _) (fun i => Fin.castAdd 1 (bIx i)) fun i => Fin.castAdd 1 (nIx i),
      fun i => ⟨?_, ?_⟩⟩
    · have h1 : (i : ℕ) * 2 / 2 = i := by omega
      have h2 : (i : ℕ) * 2 % 2 = 0 := by omega
      simp [tableSrc, h1]
    · have h1 : ((i : ℕ) * 2 + 1) / 2 = i := by omega
      have h2 : ((i : ℕ) * 2 + 1) % 2 = 1 := by omega
      simp [tableSrc, h1, h2]
  obtain ⟨src, hsrc⟩ := hTab
  have hTable : Runs (k := A.words + (q + q + B.words)) (l := 1)
      (fun w _ s => Fits w (s.frontier + q * 2))
      (fun _ u s r s' c => r 0 = s.frontier ∧ s'.frontier = s.frontier + q * 2 ∧
        (∀ i : Fin q, s'.mem (s.frontier + i * 2) = u (bIx i) ∧
          s'.mem (s.frontier + i * 2 + 1) = u (nIx i)) ∧
        (∀ a < s.frontier, s'.mem a = s.mem a) ∧ c ≤ 40 * q + 15) := by
    refine Runs.bind (l := 1) (Runs.words fun _ => .inr 0) (makeTable (q * 2) src) ?_
    intro w u s h hu hs
    refine ⟨fun _ z hz => ?_, ?_⟩
    · obtain rfl : 0 = z := by simpa using hz
      exact fits_zero w
    · rintro r s₁ c ⟨-, rfl, hc⟩ - -
      refine ⟨h, ?_⟩
      rintro r' s₂ c' ⟨a1, a2, a3, a4, a5⟩
      refine ⟨a1, a2, fun i => ⟨?_, ?_⟩, a4, by omega⟩
      · rw [a3 _ (by omega), (hsrc i).1, Fin.append_left]
      · rw [Nat.add_assoc, a3 _ (by omega), (hsrc i).2, Fin.append_left]
  have hAll := Runs.keep (P' := fun w v s => ∃ x, dom₀ x ∧ A.Holds x v s ∧
      Room D (size₀ x) (T x) w s) (Q' := fun w v s r s' c => Fits w q ∧ ∀ x, dom₀ x →
        A.Holds x v s → Room D (size₀ x) (T x) w s →
        B.Holds (F x (a₀ x)).1 (fun i => r (Fin.castAdd 1 (Fin.natAdd (q + q) i))) s' ∧
        (∀ v' : Fin 2 → ℕ, v' 0 = r (Fin.natAdd (q + q + B.words) 0) → v' 1 = q →
          (Layout.vec q Layout.nat.list).Holds (F x (a₀ x)).2 v' s') ∧
        Extends s s' ∧ s'.frontier ≤ s.frontier + D * (T x + 1) ∧
        c + 2 * (B.words + 2) + 1 ≤ D * (T x + 1)) hAF hTable ?_
  · let g : Fin (B.words + 2) → Fin (q + q + B.words + 1) ⊕ ℕ :=
      Fin.append (fun i => .inl (Fin.castAdd 1 (Fin.natAdd (q + q) i)))
        ![.inl (Fin.natAdd (q + q + B.words) 0), .inr q]
    have hg₀ : g (Fin.natAdd B.words 0) = .inl (Fin.natAdd (q + q + B.words) 0) :=
      Fin.append_right _ _ (0 : Fin 2)
    have hg₁ : g (Fin.natAdd B.words 1) = .inr q := Fin.append_right _ _ (1 : Fin 2)
    have hOut := Runs.out hAll g (Q' := fun w v s r s' c => ∀ x, dom₀ x → A.Holds x v s →
        Room D (size₀ x) (T x) w s →
        (B.Holds (F x (a₀ x)).1 (fun i => r (Fin.castAdd 2 i)) s' ∧
          (Layout.vec q Layout.nat.list).Holds (F x (a₀ x)).2 (fun i => r (Fin.natAdd B.words i)) s') ∧
        Extends s s' ∧ s'.frontier ≤ s.frontier + D * (T x + 1) ∧ c ≤ D * (T x + 1)) ?_
    · exact ⟨D, hOut⟩
    rintro w v s - - - r s' c ⟨hq, hQ⟩ - -
    refine ⟨fun i z => ?_, fun c' hc' x hx hA hr => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [g]
      · intro hz
        fin_cases i
        · exact absurd (hg₀.symm.trans hz) (by simp)
        · exact Sum.inr.inj (hg₁.symm.trans hz) ▸ hq
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hQ x hx hA hr
      refine ⟨⟨holds_congr g1 fun i => ?_, g2 _ ?_ ?_⟩, g3, g4, by omega⟩
      · exact congrArg (fun o => Sum.elim r id o) (Fin.append_left _ _ i)
      · exact congrArg (fun o => Sum.elim r id o) hg₀
      · exact congrArg (fun o => Sum.elim r id o) hg₁
  · rintro w v s ⟨x, hx, hA, hr⟩ hv hs
    refine ⟨⟨x, hx, hA, hr⟩, ?_⟩
    rintro r s₁ c hQ - -
    obtain ⟨-, -, -, -, -, -, -, g6, -⟩ := hQ x hx hA hr
    have hfit := hFit hr g6
    refine ⟨hfit, ?_⟩
    rintro r' s₂ c' ⟨a1, a2, a3, a4, a5⟩ c'' hc
    refine ⟨hfit.of_le (by omega), fun x hx hA hr => ?_⟩
    obtain ⟨b, rb, rfl, g1, g2, g3, g4, g6, g7⟩ := hQ x hx hA hr
    have hE : Extends s₁ s₂ := ⟨by omega, a4⟩
    have hle := hT x
    refine ⟨?_, fun v' h0 h1 => ?_, g4.trans hE, by omega, by omega⟩
    · exact holds_congr (B.mono g1 hE) fun i => by simp
    · rw [Fin.append_right] at h0
      refine vec_holds (h0.trans a1) h1 (holdsArrays_mono g2 hE) (by omega) fun i => ?_
      obtain ⟨t0, t1⟩ := a3 i
      rw [t0, t1, g3]
      simp only [bIx, nIx, Fin.append_left, Fin.append_right, and_self]

end MinCostFlowRandomizedNearLinear
