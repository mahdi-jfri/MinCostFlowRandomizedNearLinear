module

public import MinCostFlowRandomizedNearLinear.Program.Compose
public import MinCostFlowRandomizedNearLinear.Program.Rules.While
public import MinCostFlowRandomizedNearLinear.Program.Rules.Chain

/-!
# Rules for programs without overwriting

Each rule says that a function can be computed when its parts can. The first group is about registers,
branches and loops, and the second group is about lists. No rule overwrites anything that was stored
before, so all inputs and all intermediate results stay available.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y Z σ : Type*}

/-- The empty object needs no register. -/
def Layout.unit : Layout Unit where
  words := 0
  Holds _ _ _ := True
  mono _ _ := trivial

/-- The objects are stored in registers only. -/
def Layout.IsWords (A : Layout X) : Prop :=
  ∀ x v s s', A.Holds x v s → A.Holds x v s'

/-! ## Registers, branches and loops -/

/-- The output is already in the registers, in another order. -/
theorem Computes.rewire {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → Prop} (size : X → ℕ)
    (ix : Fin B.words → Fin A.words) (h : ∀ x v s, dom x → A.Holds x v s → B.Holds (F x) (v ∘ ix) s) :
    Computes A B F dom size (fun _ => 0) := by
  refine Comp.toComputes ((Comp.glue size (fun _ => 0) (fun i v => v (ix i)) (fun i v => v (ix i))
    (P := fun _ => True) 0 (fun i => .proj (ix i) fun _ _ => le_rfl) (fun _ _ _ _ => trivial)
    fun x v s w i _ hv _ _ => hv _).post (fun _ _ _ h => h) ?_)
  rintro x v s v' s' ⟨hx, hA⟩ ⟨rfl, rfl⟩
  exact ⟨h x v _ hx hA, le_rfl, fun _ _ => rfl⟩

/-- A fixed object that is stored in registers. -/
theorem Computes.const {A : Layout X} {B : Layout Y} (y : Y) (v₀ : Fin B.words → ℕ)
    (h : ∀ s, B.Holds y v₀ s) (dom : X → Prop) (size : X → ℕ) :
    Computes A B (fun _ => y) dom size (fun _ => 0) := by
  refine Comp.toComputes ((Comp.glue size (fun _ => 0) (fun i _ => v₀ i) (fun i _ => v₀ i)
    (P := fun _ => True) (∑ i, v₀ i) (fun i => .const (v₀ i) fun _ _ => le_rfl)
    (fun _ _ _ _ => trivial) fun x v s w i _ _ _ hK => hK.of_le ?_).post (fun _ _ _ h => h) ?_)
  · exact Finset.single_le_sum (f := v₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rintro x v s v' s' ⟨hx, hA⟩ ⟨rfl, rfl⟩
  exact ⟨h _, le_rfl, fun _ _ => rfl⟩

/-- One function after another. -/
theorem Computes.comp {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Y} {G : Y → Z}
    {dom : X → Prop} {dom' : Y → Prop} {size time : X → ℕ} {size' time' : Y → ℕ}
    (hG : Computes B C G dom' size' time') (hF : Computes A B F dom size time)
    (hdom : ∀ x, dom x → dom' (F x)) (hsize : ∀ x, dom x → size' (F x) ≤ size x) :
    Computes A C (fun x => G (F x)) dom size (fun x => time x + time' (F x)) := by
  refine Comp.toComputes (Comp.bind (time₂ := fun x => time' (F x)) hF.toComp
    (hG.toComp.reindex (Fin.natAdd A.words)) ?_)
  rintro x v s a s' ⟨hx, hA⟩ ⟨hB, he⟩
  refine ⟨F x, ⟨hdom x hx, ?_⟩, hsize x hx, le_rfl, fun b s'' h => ⟨h.1, he.trans h.2⟩⟩
  have : Fin.append v a ∘ Fin.natAdd A.words = a := funext fun i => Fin.append_right v a i
  rwa [this]

/-- Two functions of the same input. -/
theorem Computes.pair {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Y} {G : X → Z}
    {dom : X → Prop} {size time time' : X → ℕ} (hF : Computes A B F dom size time)
    (hG : Computes A C G dom size time') :
    Computes A (B.prod C) (fun x => (F x, G x)) dom size (fun x => time x + time' x) := by
  have h₁ : Computes (A.prod B) A Prod.fst (fun x => dom x.1) (fun x => size x.1) (fun _ => 0) :=
    .rewire _ (Fin.castAdd B.words) fun x v s _ h => h.1
  have h₂ := hG.comp h₁ (fun x h => h) fun x _ => le_rfl
  have h₃ : Computes ((A.prod B).prod C) (B.prod C) (fun x => (x.1.2, x.2)) (fun _ => True)
      (fun x => size x.1.1) (fun _ => 0) := by
    refine .rewire _ (Fin.addCases (fun i => Fin.castAdd C.words (Fin.natAdd A.words i))
      fun i => Fin.natAdd (A.words + B.words) i) fun x v s _ h => ⟨?_, ?_⟩
    · exact h.1.2.cast fun i => congrArg v (Fin.addCases_left i)
    · exact h.2.cast fun i => congrArg v (Fin.addCases_right i)
  exact (hF.bind (h₂.bind h₃ fun _ _ => trivial) fun x h => h).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by dsimp only; omega

/-- A branch. Only the time of the branch that is taken counts. -/
theorem Computes.ite {A : Layout X} {B : Layout Y} {c : X → Bool} {F G : X → Y} {dom : X → Prop}
    {size time time' : X → ℕ} (hc : Computes A Layout.bool c dom size time)
    (hF : Computes A B F (fun x => dom x ∧ c x = true) size time')
    (hG : Computes A B G (fun x => dom x ∧ c x = false) size time') :
    Computes A B (fun x => if c x then F x else G x) dom size (fun x => time x + time' x) := by
  let R : X → (Fin (A.words + 1) → ℕ) → Memory.State → Prop := fun x v s =>
    dom x ∧ A.Holds x (v ∘ Fin.castAdd 1) s ∧ v (Fin.natAdd A.words 0) = (c x).toNat
  have hb : Comp R (fun x _ s v' s' => B.Holds (if c x then F x else G x) v' s' ∧ Extends s s')
      size time' := by
    refine Comp.branchZero (Fin.natAdd A.words 0) ?_ ?_
    · refine (hG.toComp.reindex (Fin.castAdd 1)).post ?_ ?_
      · rintro x v s ⟨⟨hx, hA, hc⟩, ht⟩
        exact ⟨⟨hx, by cases hcx : c x <;> simp_all⟩, hA⟩
      · rintro x v s v' s' ⟨⟨hx, hA, hc⟩, ht⟩ hQ
        have : c x = false := by cases hcx : c x <;> simp_all
        rw [this]
        exact hQ
    · refine (hF.toComp.reindex (Fin.castAdd 1)).post ?_ ?_
      · rintro x v s ⟨⟨hx, hA, hc⟩, ht⟩
        exact ⟨⟨hx, by cases hcx : c x <;> simp_all⟩, hA⟩
      · rintro x v s v' s' ⟨⟨hx, hA, hc⟩, ht⟩ hQ
        have : c x = true := by cases hcx : c x <;> simp_all
        rw [this]
        exact hQ
  refine Comp.toComputes (Comp.bind (time₂ := time') hc.toComp hb ?_)
  rintro x v s a s' ⟨hx, hA⟩ ⟨hB, he⟩
  refine ⟨x, ⟨hx, (A.mono hA he).cast fun i => Fin.append_left v a i, ?_⟩, le_rfl, le_rfl,
    fun b s'' h => ⟨h.1, he.trans h.2⟩⟩
  exact (Fin.append_right v a (0 : Fin 1)).trans hB

/-- The state of a loop with two more registers: the value of `go` and a zero to compare it with. -/
theorem loop_flagged {A : Layout X} {S : Layout σ} {go : X × σ → Bool} {f L : X × σ → σ}
    {dom : X × σ → Prop} {size t T : X × σ → ℕ}
    (hgo : Computes (A.prod S) Layout.bool go dom size t)
    (hf : Computes (A.prod S) S f (fun x => dom x ∧ go x = true) size t)
    (hdom : ∀ x, dom x → go x = true → dom (x.1, f x) ∧ size (x.1, f x) ≤ size x)
    (hstop : ∀ x, dom x → go x = false → L x = x.2 ∧ t x + 1 ≤ T x)
    (hstep : ∀ x, dom x → go x = true → L x = L (x.1, f x) ∧ t x + 1 + T (x.1, f x) ≤ T x) :
    Computes ((A.prod S).prod (Layout.bool.prod .nat)) ((A.prod S).prod (Layout.bool.prod .nat))
      (fun y => ((y.1.1, L y.1), (go (y.1.1, L y.1), 0))) (fun y => dom y.1 ∧ y.2 = (go y.1, 0))
      (fun y => size y.1) (fun y => 2 * T y.1 - t y.1) := by
  let E := (A.prod S).prod (Layout.bool.prod .nat)
  have hT : ∀ x, dom x → t x + 1 ≤ T x := fun x hx => by
    cases h : go x
    · exact (hstop x hx h).2
    · have := (hstep x hx h).2
      omega
  -- one pass
  have h₁ : Computes E (A.prod S) Prod.fst (fun y => (dom y.1 ∧ go y.1 = true))
      (fun y => size y.1) (fun _ => 0) := .rewire _ (Fin.castAdd _) fun _ _ _ _ h => h.1
  have h₂ : Computes E A (fun y => y.1.1) (fun y => (dom y.1 ∧ go y.1 = true))
      (fun y => size y.1) (fun _ => 0) :=
    .rewire _ (fun i => Fin.castAdd _ (Fin.castAdd _ i)) fun _ _ _ _ h => h.1.1
  have h₃ := h₂.pair (hf.comp h₁ (fun _ h => h) fun _ _ => le_rfl)
  have h₄ := h₃.pair ((hgo.comp h₃ (fun y h => (hdom _ h.1 h.2).1) fun y h => (hdom _ h.1 h.2).2).pair
    (.const (B := .nat) 0 (fun _ => 0) (fun _ => rfl) _ _))
  let R : (X × σ) × Memory.State → (Fin E.words → ℕ) → Memory.State → Prop := fun x v s =>
    dom x.1 ∧ E.Holds (x.1, (go x.1, 0)) v s ∧ Extends x.2 s
  let bit : Fin E.words := Fin.natAdd (A.words + S.words) (0 : Fin 2)
  let zero : Fin E.words := Fin.natAdd (A.words + S.words) (1 : Fin 2)
  have htest : ∀ x v s, R x v s → (test (.lt zero bit) v ↔ go x.1 = true) := by
    intro x v s h
    have h0 : v zero = 0 := h.2.1.2.2
    have h1 : v bit = (go x.1).toNat := h.2.1.2.1
    change v zero < v bit ↔ _
    rw [h0, h1]
    cases go x.1 <;> simp
  have hloop : Comp R (fun x _ _ v' s' => R ((x.1.1, L x.1), x.2) v' s') (fun x => size x.1)
      (fun x => 2 * T x.1 - t x.1) := by
    refine Comp.loop (.lt zero bit) (fun x => ((x.1.1, f x.1), x.2))
      (fun x => ((x.1.1, L x.1), x.2)) (time := fun x => t x.1 + t (x.1.1, f x.1)) ?_ ?_ ?_ ?_
    · rintro x v s s' ⟨hx, hE, he⟩ h1 h2
      have h3 : Extends s s' := ⟨h1.ge, h2⟩
      exact ⟨hx, E.mono hE h3, he.trans h3⟩
    · refine h₄.toComp.conseq 2 fun x v s h => ⟨(x.1, (go x.1, 0)), ?_, ?_, ?_, ?_⟩
      · exact ⟨⟨h.1.1, (htest x v s h.1).mp h.2⟩, h.1.2.1⟩
      · intro v' s' hQ
        exact ⟨(hdom _ h.1.1 ((htest x v s h.1).mp h.2)).1, hQ.1, h.1.2.2.trans hQ.2⟩
      · dsimp only
        omega
      · dsimp only
        omega
    · intro x v s h ht
      have hgo := (htest x v s h).mp ht
      obtain ⟨g1, g2⟩ := hstep x.1 h.1 hgo
      obtain ⟨g3, g4⟩ := hdom x.1 h.1 hgo
      have := hT _ g3
      refine ⟨by dsimp only; rw [g1], g4, ?_⟩
      dsimp only
      omega
    · intro x v s h ht
      have hgo : go x.1 = false := by simpa using (htest x v s h).not.mp ht
      rw [(hstop x.1 h.1 hgo).1]
  refine Comp.toComputes (hloop.conseq 1 ?_)
  rintro ⟨x, b⟩ v s ⟨⟨hx, hb⟩, hE⟩
  obtain rfl : b = (go x, 0) := hb
  exact ⟨(x, s), ⟨hx, hE, le_rfl, fun _ _ => rfl⟩, fun v' s' h => ⟨h.2.1, h.2.2⟩, by dsimp only; omega,
    by dsimp only; omega⟩

/-- A loop: while `go` holds, replace the state by `f`. The function `L` is its result, given by its two
equations. The bound `T` on the time is a potential that pays for every pass, so the loop ends. -/
theorem Computes.loop {A : Layout X} {S : Layout σ} {go : X × σ → Bool} {f L : X × σ → σ}
    {dom : X × σ → Prop} {size t T : X × σ → ℕ}
    (hgo : Computes (A.prod S) Layout.bool go dom size t)
    (hf : Computes (A.prod S) S f (fun x => dom x ∧ go x = true) size t)
    (hdom : ∀ x, dom x → go x = true → dom (x.1, f x) ∧ size (x.1, f x) ≤ size x)
    (hstop : ∀ x, dom x → go x = false → L x = x.2 ∧ t x + 1 ≤ T x)
    (hstep : ∀ x, dom x → go x = true → L x = L (x.1, f x) ∧ t x + 1 + T (x.1, f x) ≤ T x) :
    Computes (A.prod S) S L dom size T := by
  have hT : ∀ x, dom x → t x ≤ T x := fun x hx => by
    cases h : go x
    · have := (hstop x hx h).2
      omega
    · have := (hstep x hx h).2
      omega
  have h₁ : Computes (A.prod S) (A.prod S) id dom size (fun _ => 0) :=
    .rewire _ id fun _ _ _ _ h => h
  have h₂ := h₁.pair (hgo.pair (.const (B := .nat) 0 (fun _ => 0) (fun _ => rfl) _ _))
  have h₃ := (loop_flagged hgo hf hdom hstop hstep).comp h₂ (fun x hx => ⟨hx, rfl⟩) fun _ _ => le_rfl
  have h₄ : Computes ((A.prod S).prod (Layout.bool.prod .nat)) S (fun y => y.1.2) (fun _ => True)
      (fun _ => 0) (fun _ => 0) :=
    .rewire _ (fun i => Fin.castAdd _ (Fin.natAdd _ i)) fun _ _ _ _ h => h.1.2
  refine (h₄.comp h₃ (fun _ _ => trivial) fun _ _ => Nat.zero_le _).weaken 3 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => ?_
  have := hT x hx
  dsimp only [id]
  omega

/-! ## Lists -/

/-- The end of entry `i` of a stored list lies below the frontier. -/
theorem list_entry_le {n i k a φ : ℕ} (h : a + n * k ≤ φ) (hi : i < n) : a + i * k + k ≤ φ := by
  have h1 : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- A constant multiple of a register. -/
theorem glue_proj_mul {k : ℕ} (i : Fin k) (c : ℕ) {P : (Fin k → ℕ) → Prop} {bound : (Fin k → ℕ) → ℕ}
    (hb : ∀ v, P v → v i * c ≤ bound v) : GlueComputable wordOps (fun v => v i * c) P bound := by
  cases c with
  | zero => exact .const 0 fun _ _ => Nat.zero_le _
  | succ c =>
    exact glue_mul (.proj i fun v hv => (Nat.le_mul_of_pos_right _ c.succ_pos).trans (hb v hv)) _ hb

/-- Entry `i` of a list, for any function that returns this entry on the inputs in `dom`. -/
theorem Computes.get_of (B : Layout Y) {F : List Y × ℕ → Y} {dom : List Y × ℕ → Prop}
    (hF : ∀ x, dom x → ∃ h : x.2 < x.1.length, F x = x.1[x.2]) (size : List Y × ℕ → ℕ) :
    Computes (B.list.prod .nat) B F dom size (fun _ => 0) := by
  refine Comp.toComputes ((Comp.readBlock (k := 2 + 1) (size := size) B.words
    (fun v => v (Fin.castAdd 1 (0 : Fin 2)) + v (Fin.natAdd 2 (0 : Fin 1)) * B.words)
    (P := fun _ => True) (fun bound hb => glue_add
      (.proj _ fun v hv => (Nat.le_add_right _ _).trans (hb v hv))
      (glue_proj_mul _ _ fun v hv => (Nat.le_add_left _ _).trans (hb v hv)) hb)
    (fun _ _ _ _ => trivial) ?_).post (fun _ _ _ h => h) ?_)
  · rintro ⟨l, i⟩ v s ⟨hx, ⟨h1, h2, h3⟩, h4⟩
    have h4 : v (Fin.natAdd 2 (0 : Fin 1)) = i := h4
    rw [h4]
    exact list_entry_le h2 (hF _ hx).1
  · rintro ⟨l, i⟩ v s v' s' ⟨hx, ⟨h1, h2, h3⟩, h4⟩ ⟨hv, rfl⟩
    have h4 : v (Fin.natAdd 2 (0 : Fin 1)) = i := h4
    obtain ⟨hi, he⟩ := hF _ hx
    rw [he]
    refine ⟨(h3 i hi).cast fun j => ?_, le_rfl, fun _ _ => rfl⟩
    rw [hv, h4]
    rfl

/-- Entry `i` of a list. -/
theorem Computes.get (B : Layout Y) (y₀ : Y) (size : List Y × ℕ → ℕ) :
    Computes (B.list.prod .nat) B (fun x => x.1[x.2]?.getD y₀) (fun x => x.2 < x.1.length) size
      (fun _ => 0) :=
  .get_of B (fun x hx => ⟨hx, by simp [List.getElem?_eq_getElem hx]⟩) size

/-- The length of a list. -/
theorem Computes.length (B : Layout Y) (size : List Y → ℕ) :
    Computes B.list .nat List.length (fun _ => True) size (fun _ => 0) :=
  .rewire size (fun _ => (1 : Fin 2)) fun _ _ _ _ h => h.1

/-- The part of a list from entry `i` on. It is not copied. -/
theorem Computes.drop (B : Layout Y) (size : List Y × ℕ → ℕ) :
    Computes (B.list.prod .nat) B.list (fun x => x.1.drop x.2) (fun x => x.2 ≤ x.1.length) size
      (fun _ => 0) := by
  let g : Fin 2 → (Fin (2 + 1) → ℕ) → ℕ := fun i v => ![v (Fin.castAdd 1 (0 : Fin 2)) +
    v (Fin.natAdd 2 (0 : Fin 1)) * B.words, v (Fin.castAdd 1 (1 : Fin 2)) - v (Fin.natAdd 2 (0 : Fin 1))] i
  refine Comp.toComputes ((Comp.glue (k := 2 + 1) (l := 2) size _ g
    (fun i v => ![v (Fin.castAdd 1 (0 : Fin 2)) + v (Fin.natAdd 2 (0 : Fin 1)) * B.words,
      v (Fin.castAdd 1 (1 : Fin 2))] i)
    (P := fun v => v (Fin.natAdd 2 (0 : Fin 1)) ≤ v (Fin.castAdd 1 (1 : Fin 2))) 0
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) ?_ ?_).post (fun _ _ _ h => h) ?_)
  · exact glue_add (.proj _ fun _ _ => Nat.le_add_right _ _)
      (glue_proj_mul _ _ fun _ _ => Nat.le_add_left _ _) fun _ _ => le_rfl
  · exact glue_sub (.proj _ fun _ _ => le_rfl) (.proj _ fun _ hv => hv) fun _ _ => Nat.sub_le _ _
  · rintro ⟨l, i⟩ v s ⟨hi, ⟨h1, -, -⟩, h4⟩
    have h1 : v (Fin.castAdd 1 (1 : Fin 2)) = l.length := h1
    have h4 : v (Fin.natAdd 2 (0 : Fin 1)) = i := h4
    rw [h1, h4]
    exact hi
  · rintro ⟨l, i⟩ v s w j ⟨hi, ⟨-, h2, -⟩, h4⟩ hv hw -
    have h4 : v (Fin.natAdd 2 (0 : Fin 1)) = i := h4
    have h2 : v (Fin.castAdd 1 (0 : Fin 2)) + l.length * B.words ≤ s.frontier := h2
    revert j
    refine Fin.forall_fin_two.mpr ⟨hw.frontier_fits.of_le ?_, hv _⟩
    change v (Fin.castAdd 1 (0 : Fin 2)) + v (Fin.natAdd 2 (0 : Fin 1)) * B.words ≤ _
    rw [h4]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans h2
  · rintro ⟨l, i⟩ v s v' s' ⟨hi, ⟨h1, h2, h3⟩, h4⟩ ⟨rfl, rfl⟩
    have h1 : v (Fin.castAdd 1 (1 : Fin 2)) = l.length := h1
    have h4 : v (Fin.natAdd 2 (0 : Fin 1)) = i := h4
    have hi : i ≤ l.length := hi
    have h2 : v (Fin.castAdd 1 (0 : Fin 2)) + l.length * B.words ≤ s'.frontier := h2
    have e0 : g 0 v = v (Fin.castAdd 1 (0 : Fin 2)) + i * B.words := by rw [← h4]; rfl
    have e1 : g 1 v = l.length - i := by rw [← h4, ← h1]; rfl
    refine ⟨⟨e1.trans List.length_drop.symm, ?_, fun j hj => ?_⟩, le_rfl, fun _ _ => rfl⟩
    · change g 0 v + (l.drop i).length * B.words ≤ _
      rw [e0, List.length_drop, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hi]
      exact h2
    · have hj : i + j < l.length := by
        have hj : j < (l.drop i).length := hj
        rw [List.length_drop] at hj
        omega
      dsimp only
      rw [List.getElem_drop]
      refine (h3 (i + j) hj).cast fun t => ?_
      rw [e0, Nat.add_mul, ← Nat.add_assoc]
      rfl

/-- The first `i` entries of a list. They are not copied. -/
theorem Computes.take (B : Layout Y) (size : List Y × ℕ → ℕ) :
    Computes (B.list.prod .nat) B.list (fun x => x.1.take x.2) (fun x => x.2 ≤ x.1.length) size
      (fun _ => 0) := by
  refine .rewire size ![Fin.castAdd 1 (0 : Fin 2), Fin.natAdd 2 (0 : Fin 1)] ?_
  rintro ⟨l, i⟩ v s hi ⟨⟨h1, h2, h3⟩, h4⟩
  have h4 : v (Fin.natAdd 2 (0 : Fin 1)) = i := h4
  have hi : i ≤ l.length := hi
  have hlen : (l.take i).length = i := by simpa using hi
  refine ⟨h4.trans hlen.symm, ?_, fun j hj => ?_⟩
  · dsimp only
    rw [hlen]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans h2
  · dsimp only at hj ⊢
    rw [List.getElem_take]
    exact h3 j (by omega)

/-- Two functions of the same input, both in constant time. -/
theorem Computes.pair₀ {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Y} {G : X → Z}
    {dom : X → Prop} {size : X → ℕ} (hF : Computes A B F dom size (fun _ => 0))
    (hG : Computes A C G dom size (fun _ => 0)) :
    Computes A (B.prod C) (fun x => (F x, G x)) dom size (fun _ => 0) :=
  hF.pair hG

/-- The input itself. -/
theorem Computes.self (A : Layout X) (dom : X → Prop) (size : X → ℕ) :
    Computes A A (fun x => x) dom size (fun _ => 0) :=
  .rewire _ id fun _ _ _ _ h => h

/-- Whether a number is not zero. -/
theorem Computes.nonzero (dom : ℕ → Prop) (size : ℕ → ℕ) :
    Computes .nat .bool (fun n => decide (n ≠ 0)) dom size (fun _ => 0) := by
  have h : ∀ b : ℕ, b ≤ 1 → ∀ R : ℕ → (Fin 1 → ℕ) → Memory.State → Prop,
      Comp R (fun _ _ s (v' : Fin 1 → ℕ) s' => v' = (fun _ => b) ∧ s' = s) size (fun _ => 0) :=
    fun b hb R => Comp.glue size _ (fun _ _ => b) (fun _ _ => b) (P := fun _ => True) 1
      (fun _ => .const _ fun _ _ => le_rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ h => h.of_le hb
  refine Comp.toComputes (Comp.branchZero (k := 1) (l := 1) 0
    ((h 0 (by omega) _).post (fun _ _ _ h => h) ?_) ((h 1 le_rfl _).post (fun _ _ _ h => h) ?_))
  · rintro n v s v' s' ⟨⟨hx, hn⟩, h0⟩ ⟨rfl, rfl⟩
    obtain rfl : v 0 = n := hn
    exact ⟨by simp [Layout.bool, h0], le_rfl, fun _ _ => rfl⟩
  · rintro n v s v' s' ⟨⟨hx, hn⟩, h0⟩ ⟨rfl, rfl⟩
    obtain rfl : v 0 = n := hn
    exact ⟨by simp [Layout.bool, h0], le_rfl, fun _ _ => rfl⟩

/-- Whether `x.1 < x.2`. -/
theorem Computes.ltBit (dom : ℕ × ℕ → Prop) (size : ℕ × ℕ → ℕ) :
    Computes (.prod .nat .nat) .bool (fun x => decide (x.1 < x.2)) dom size (fun _ => 0) := by
  have h : ∀ b : ℕ, b ≤ 1 → ∀ R : ℕ × ℕ → (Fin 2 → ℕ) → Memory.State → Prop,
      Comp R (fun _ _ s (v' : Fin 1 → ℕ) s' => v' = (fun _ => b) ∧ s' = s) size (fun _ => 0) :=
    fun b hb R => Comp.glue size _ (fun _ _ => b) (fun _ _ => b) (P := fun _ => True) 1
      (fun _ => .const _ fun _ _ => le_rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ h => h.of_le hb
  refine Comp.toComputes (Comp.branch (k := 2) (l := 1) (.lt 0 1)
    ((h 1 le_rfl _).post (fun _ _ _ h => h) ?_) ((h 0 (by omega) _).post (fun _ _ _ h => h) ?_))
  · rintro ⟨i, n⟩ v s v' s' ⟨⟨hx, hi, hn⟩, h0⟩ ⟨rfl, rfl⟩
    obtain rfl : v 0 = i := hi
    obtain rfl : v 1 = n := hn
    have h0 : v 0 < v 1 := h0
    exact ⟨by simp [Layout.bool, h0], le_rfl, fun _ _ => rfl⟩
  · rintro ⟨i, n⟩ v s v' s' ⟨⟨hx, hi, hn⟩, h0⟩ ⟨rfl, rfl⟩
    obtain rfl : v 0 = i := hi
    obtain rfl : v 1 = n := hn
    have h0 : ¬ v 0 < v 1 := h0
    exact ⟨by simp [Layout.bool, h0], le_rfl, fun _ _ => rfl⟩

/-- The next number, when it is at most a number that is stored. -/
theorem Computes.succBelow (dom : ℕ × ℕ → Prop) (hdom : ∀ x, dom x → x.1 < x.2) (size : ℕ × ℕ → ℕ) :
    Computes (.prod .nat .nat) .nat (fun x => x.1 + 1) dom size (fun _ => 0) := by
  refine Comp.toComputes ((Comp.glue (k := 2) (l := 1) size _ (fun _ v => v 0 + 1) (fun _ v => v 0 + 1)
    (P := fun _ => True) 0 (fun _ => glue_add (.proj _ fun _ _ => Nat.le_add_right _ _)
      (.const _ fun _ _ => Nat.le_add_left _ _) fun _ _ => le_rfl) (fun _ _ _ _ => trivial) ?_).post
    (fun _ _ _ h => h) ?_)
  · rintro ⟨i, n⟩ v s w _ ⟨hx, hi, hn⟩ hv _ _
    obtain rfl : v 0 = i := hi
    obtain rfl : v 1 = n := hn
    exact (hv 1).of_le (hdom _ hx)
  · rintro ⟨i, n⟩ v s v' s' ⟨hx, hi, hn⟩ ⟨rfl, rfl⟩
    exact ⟨congrArg (· + 1) hi, le_rfl, fun _ _ => rfl⟩

/-- A loop over a list, with any set `D` of allowed states and any bound `T` that pays for every pass. -/
theorem Computes.fold_of {A : Layout X} {S : Layout σ} {B : Layout Y} {f : X × σ × Y → σ}
    {dom : X × σ × Y → Prop} {size : X → ℕ} {t : X × σ × Y → ℕ}
    (hf : Computes (A.prod (S.prod B)) S f dom (fun x => size x.1) t)
    (D : X → σ → List Y → Prop) (T : X → σ → List Y → ℕ)
    (hD : ∀ x s y l, D x s (y :: l) → dom (x, s, y) ∧ D x (f (x, s, y)) l)
    (hT : ∀ x s y l, D x s (y :: l) → t (x, s, y) + 1 + T x (f (x, s, y)) l ≤ T x s (y :: l)) :
    Computes (A.prod (S.prod B.list)) S (fun x => x.2.2.foldl (fun s y => f (x.1, s, y)) x.2.1)
      (fun x => D x.1 x.2.1 x.2.2) (fun x => size x.1) (fun x => T x.1 x.2.1 x.2.2) := by
  have hfst : Computes (A.prod (S.prod B.list)) S (fun x => x.2.1) (fun _ => True) (fun x => size x.1)
      (fun _ => 0) :=
    .rewire _ (fun i => Fin.natAdd _ (Fin.castAdd _ i)) fun _ _ _ _ h => h.2.1
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · refine hfst.weaken 1 (fun _ _ => trivial) (fun x _ => ?_) (fun _ _ => by omega) fun _ _ => by omega
    obtain ⟨x, s, l⟩ := x
    cases l with
    | nil => rfl
    | cons y l => exact isEmptyElim y
  let hd : List Y → Y := fun l => l[0]?.getD y₀
  let f' : X × σ × List Y → σ × List Y := fun x => (f (x.1, x.2.1, hd x.2.2), x.2.2.drop 1)
  let L : X × σ × List Y → σ × List Y := fun x => (x.2.2.foldl (fun s y => f (x.1, s, y)) x.2.1, [])
  let t' : X × σ × List Y → ℕ := fun x => match x.2.2 with
    | [] => 0
    | y :: _ => t (x.1, x.2.1, y)
  let D' : X × σ × List Y → Prop := fun x => D x.1 x.2.1 x.2.2
  have hlist : ∀ dom' : X × σ × List Y → Prop, Computes (A.prod (S.prod B.list)) B.list
      (fun x => x.2.2) dom' (fun x => size x.1) (fun _ => 0) := fun _ =>
    .rewire _ (fun i => Fin.natAdd _ (Fin.natAdd _ i)) fun _ _ _ _ h => h.2.2
  have henv : ∀ dom' : X × σ × List Y → Prop, Computes (A.prod (S.prod B.list)) A
      (fun x => x.1) dom' (fun x => size x.1) (fun _ => 0) := fun _ =>
    .rewire _ (fun i => Fin.castAdd _ i) fun _ _ _ _ h => h.1
  have hst : ∀ dom' : X × σ × List Y → Prop, Computes (A.prod (S.prod B.list)) S
      (fun x => x.2.1) dom' (fun x => size x.1) (fun _ => 0) := fun _ =>
    .rewire _ (fun i => Fin.natAdd _ (Fin.castAdd _ i)) fun _ _ _ _ h => h.2.1
  have hgo : Computes (A.prod (S.prod B.list)) .bool (fun x => decide (x.2.2.length ≠ 0)) D'
      (fun x => size x.1) t' :=
    ((Computes.nonzero (fun _ => True) (fun _ => 0)).comp
      ((Computes.length B (fun _ => 0)).comp (hlist D') (fun _ _ => trivial) fun _ _ => Nat.zero_le _)
      (fun _ _ => trivial) fun _ _ => Nat.zero_le _).weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun _ _ => by omega) fun _ _ => by omega
  have hnum : ∀ (c : ℕ) (dom' : X × σ × List Y → Prop), Computes (A.prod (S.prod B.list)) .nat
      (fun _ => c) dom' (fun x => size x.1) (fun _ => 0) := fun c dom' =>
    .const c (fun _ => c) (fun _ => rfl) _ _
  let D₁ : X × σ × List Y → Prop := fun x => D' x ∧ decide (x.2.2.length ≠ 0) = true
  have hcons : ∀ x, D₁ x → ∃ y l, x.2.2 = y :: l := by
    rintro ⟨x, s, l⟩ ⟨-, h⟩
    cases l with
    | nil => simp at h
    | cons y l => exact ⟨y, l, rfl⟩
  have hhd : Computes (A.prod (S.prod B.list)) B (fun x => hd x.2.2) D₁ (fun x => size x.1)
      (fun _ => 0) := by
    refine ((Computes.get B y₀ (fun _ => 0)).comp ((hlist D₁).pair (hnum 0 D₁)) (fun x hx => ?_)
      fun _ _ => Nat.zero_le _).weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun _ _ => by omega) fun _ _ => by omega
    obtain ⟨y, l, h⟩ := hcons x hx
    simp [h]
  have htl : Computes (A.prod (S.prod B.list)) B.list (fun x => x.2.2.drop 1) D₁ (fun x => size x.1)
      (fun _ => 0) := by
    refine ((Computes.drop B (fun _ => 0)).comp ((hlist D₁).pair (hnum 1 D₁)) (fun x hx => ?_)
      fun _ _ => Nat.zero_le _).weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun _ _ => by omega) fun _ _ => by omega
    obtain ⟨y, l, h⟩ := hcons x hx
    simp [h]
  have hf' : Computes (A.prod (S.prod B.list)) (S.prod B.list) f' D₁ (fun x => size x.1) t' := by
    refine ((hf.comp ((henv D₁).pair ((hst D₁).pair hhd)) (fun x hx => ?_) fun _ _ => le_rfl).pair
      htl).weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => ?_
    · obtain ⟨y, l, h⟩ := hcons x hx
      have h1 : D x.1 x.2.1 x.2.2 := hx.1
      rw [h] at h1
      have h2 : hd x.2.2 = y := by simp [hd, h]
      rw [h2]
      exact (hD _ _ _ _ h1).1
    · obtain ⟨x, s, l⟩ := x
      obtain ⟨y, l, rfl⟩ := hcons _ hx
      have h2 : hd (y :: l) = y := by simp [hd]
      dsimp only [t']
      rw [h2]
      omega
  have hloop := Computes.loop (L := L) (T := fun x => T x.1 x.2.1 x.2.2 + 1) hgo hf' (by
    rintro ⟨x, s, l⟩ hx hg
    obtain ⟨y, l, rfl⟩ := hcons _ ⟨hx, hg⟩
    have h2 : hd (y :: l) = y := by simp [hd]
    refine ⟨?_, le_rfl⟩
    dsimp only [D', f']
    rw [h2]
    exact (hD _ _ _ _ hx).2) (by
    rintro ⟨x, s, l⟩ hx hg
    cases l with
    | nil => exact ⟨rfl, by dsimp only [t']; omega⟩
    | cons y l => simp at hg) (by
    rintro ⟨x, s, l⟩ hx hg
    obtain ⟨y, l, rfl⟩ := hcons _ ⟨hx, hg⟩
    have h2 : hd (y :: l) = y := by simp [hd]
    have h3 := hT x s y l hx
    dsimp only [L, f', t']
    rw [h2]
    refine ⟨rfl, ?_⟩
    change t (x, s, y) + 1 + (T x (f (x, s, y)) l + 1) ≤ T x s (y :: l) + 1
    omega)
  have hres : Computes (S.prod B.list) S Prod.fst (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    .rewire _ (fun i => Fin.castAdd _ i) fun _ _ _ _ h => h.1
  exact (hres.comp hloop (fun _ _ => trivial) fun _ _ => Nat.zero_le _).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

/-! Programs build lists as linked lists, with the last entry first. -/

/-- The empty linked list. -/
theorem Computes.nilChain (A : Layout X) (B : Layout Y) (dom : X → Prop) (size : X → ℕ) :
    Computes A B.chain (fun _ => []) dom size (fun _ => 0) :=
  .const (B := B.chain) [] (fun _ => (0 : ℕ)) (fun _ => ⟨rfl, trivial⟩) _ _

/-- Add all entries of a list at the front of a linked list. -/
theorem Computes.pushAll (B : Layout Y) (size : List Y × List Y → ℕ) :
    Computes (B.chain.prod B.list) B.chain (fun x => x.2.reverse ++ x.1) (fun _ => True) size
      (fun x => x.2.length) := by
  have h₁ : Computes (Layout.unit.prod (B.chain.prod B)) (B.prod B.chain) (fun x => (x.2.2, x.2.1))
      (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    Computes.pair₀ (.rewire _ (fun i => Fin.natAdd _ (Fin.natAdd _ i)) fun _ _ _ _ h => h.2.2)
      (.rewire _ (fun i => Fin.natAdd _ (Fin.castAdd _ i)) fun _ _ _ _ h => h.2.1)
  have h₂ := (Computes.push B (fun _ => 0)).comp h₁ (fun _ _ => trivial) fun _ _ => le_rfl
  have h₃ := Computes.fold_of (size := fun _ => 0) h₂ (fun _ _ _ => True) (fun _ _ l => l.length)
    (fun _ _ _ _ _ => ⟨trivial, trivial⟩) fun _ _ _ _ _ => by simp; omega
  have h₄ : Computes (B.chain.prod B.list) (Layout.unit.prod (B.chain.prod B.list)) (fun x => ((), x))
      (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    Computes.pair₀ (.const () (fun i => i.elim0) (fun _ => trivial) _ _)
      (.rewire _ id fun _ _ _ _ h => h)
  refine (h₃.comp h₄ (fun _ _ => trivial) fun _ _ => le_rfl).weaken 1 (fun _ h => h) (fun x _ => ?_)
    (fun _ _ => by omega) fun _ _ => by dsimp only; omega
  obtain ⟨c, l⟩ := x
  dsimp only
  induction l generalizing c with
  | nil => rfl
  | cons y l ih => simp [← ih]

/-- A linked list as an array, with the first entry last. -/
theorem Computes.finish (B : Layout Y) (size : List Y → ℕ) :
    Computes B.chain B.list List.reverse (fun _ => True) size List.length := by
  have h₁ := Computes.freeze B (fun _ => 0)
  have h₂ := (Computes.pushAll B (fun _ => 0)).comp ((Computes.nilChain B.list B (fun _ => True)
    (fun _ => 0)).pair₀ (.self _ _ _)) (fun _ _ => trivial) fun _ _ => le_rfl
  have h₃ := h₁.comp (h₂.comp h₁ (fun _ _ => trivial) fun _ _ => le_rfl) (fun _ _ => trivial)
    fun _ _ => le_rfl
  refine h₃.weaken 3 (fun _ h => h) (fun x _ => by simp) (fun _ _ => by omega) fun x _ => ?_
  simp only [id, List.append_nil, List.length_reverse]
  omega

/-- Build a list in a loop over another list. The function `g` gives the new entries of a pass. -/
theorem Computes.collect {A : Layout X} {B : Layout Y} {C : Layout Z} {g : X × Y → List Z}
    {dom : X × Y → Prop} {size : X → ℕ} {t : X × Y → ℕ}
    (hg : Computes (A.prod (C.chain.prod B)) C.chain (fun x => (g (x.1, x.2.2)).reverse ++ x.2.1)
      (fun x => dom (x.1, x.2.2)) (fun x => size x.1) (fun x => t (x.1, x.2.2)))
    (hlen : ∀ x, dom x → (g x).length ≤ t x + 1) :
    Computes (A.prod B.list) C.list (fun x => x.2.flatMap fun y => g (x.1, y))
      (fun x => ∀ y ∈ x.2, dom (x.1, y)) (fun x => size x.1)
      (fun x => (x.2.map fun y => t (x.1, y) + 1).sum) := by
  have h₁ := Computes.fold_of hg (fun x _ l => ∀ y ∈ l, dom (x, y))
    (fun x _ l => (l.map fun y => t (x, y) + 1).sum)
    (fun x s y l h => ⟨h y (by simp), fun y hy => h y (by simp [hy])⟩) fun x s y l _ => by simp
  have h₂ : Computes (A.prod B.list) (A.prod (C.chain.prod B.list)) (fun x => (x.1, ([], x.2)))
      (fun x => ∀ y ∈ x.2, dom (x.1, y)) (fun x => size x.1) (fun _ => 0) :=
    Computes.pair₀ (.rewire _ (fun i => Fin.castAdd _ i) fun _ _ _ _ h => h.1)
      ((Computes.nilChain _ C _ _).pair₀ (.rewire _ (fun i => Fin.natAdd _ i) fun _ _ _ _ h => h.2))
  have h₃ := (Computes.finish C (fun _ => 0)).comp (h₁.comp h₂ (fun _ h => h) fun _ _ => le_rfl)
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have key : ∀ (x : X) (l : List Y) (c : List Z),
      l.foldl (fun s y => (g (x, y)).reverse ++ s) c = (l.flatMap fun y => g (x, y)).reverse ++ c := by
    intro x l
    induction l with
    | nil => intro c; rfl
    | cons y l ih => intro c; simp [ih]
  refine h₃.weaken 2 (fun _ h => h) (fun x _ => ?_) (fun _ _ => by omega) fun x hx => ?_
  · dsimp only
    rw [key]
    simp
  · dsimp only
    rw [key]
    have : ∀ l : List Y, (∀ y ∈ l, dom (x.1, y)) →
        (l.flatMap fun y => g (x.1, y)).length ≤ (l.map fun y => t (x.1, y) + 1).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons y l ih =>
        intro h
        have h1 := hlen _ (h y (by simp))
        have h2 := ih fun y hy => h y (by simp [hy])
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        omega
    have := this x.2 hx
    simp only [List.append_nil, List.length_reverse]
    omega

/-- The same as `Computes.collect`, for a bound on the word size that depends on the whole list. -/
theorem Computes.collect' {A : Layout X} {B : Layout Y} {C : Layout Z} {V : Layout σ} {f : X × Y → σ}
    {g : σ → List Z} {dom : X × Y → Prop} {size t : X × Y → ℕ}
    (hf : Computes (A.prod B) V f dom size t)
    (hg : Computes (V.prod C.chain) C.chain (fun x => (g x.1).reverse ++ x.2) (fun _ => True)
      (fun _ => 0) (fun _ => 0)) (hlen : ∀ v, (g v).length ≤ 1)
    (size' : X × List Y → ℕ) (hsize : ∀ x, ∀ y ∈ x.2, dom (x.1, y) → size (x.1, y) ≤ size' x) :
    Computes (A.prod B.list) C.list (fun x => x.2.flatMap fun y => g (f (x.1, y)))
      (fun x => ∀ y ∈ x.2, dom (x.1, y)) size' (fun x => (x.2.map fun y => t (x.1, y) + 1).sum) := by
  let dom' : (X × List Y) × Y → Prop := fun x => dom (x.1.1, x.2) ∧ x.2 ∈ x.1.2
  have h₁ : Computes ((A.prod B.list).prod (C.chain.prod B)) (A.prod B) (fun x => (x.1.1, x.2.2))
      (fun x => dom' (x.1, x.2.2)) (fun x => size' x.1) (fun _ => 0) :=
    Computes.pair₀ (.rewire _ (fun i => Fin.castAdd _ (Fin.castAdd _ i)) fun _ _ _ _ h => h.1.1)
      (.rewire _ (fun i => Fin.natAdd _ (Fin.natAdd _ i)) fun _ _ _ _ h => h.2.2)
  have h₂ : Computes ((A.prod B.list).prod (C.chain.prod B)) C.chain (fun x => x.2.1)
      (fun x => dom' (x.1, x.2.2)) (fun x => size' x.1) (fun _ => 0) :=
    .rewire _ (fun i => Fin.natAdd _ (Fin.castAdd _ i)) fun _ _ _ _ h => h.2.1
  have h₃ := hg.comp ((hf.comp h₁ (fun _ h => h.1) fun x h => hsize x.1 _ h.2 h.1).pair h₂)
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have h₄ := Computes.collect (g := fun x : (X × List Y) × Y => g (f (x.1.1, x.2))) (dom := dom') (size := size')
    (t := fun x => t (x.1.1, x.2)) (h₃.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
      fun _ _ => by dsimp only; omega) fun x _ => (hlen _).trans (by omega)
  have h₅ : Computes (A.prod B.list) ((A.prod B.list).prod B.list) (fun x => (x, x.2))
      (fun x => ∀ y ∈ x.2, dom (x.1, y)) size' (fun _ => 0) :=
    Computes.pair₀ (.rewire _ id fun _ _ _ _ h => h)
      (.rewire _ (fun i => Fin.natAdd _ i) fun _ _ _ _ h => h.2)
  exact (h₄.comp h₅ (fun x h y hy => ⟨h y hy, hy⟩) fun _ _ => le_rfl).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by dsimp only; omega

/-- The numbers `0, …, n - 1`. -/
theorem Computes.range (size : ℕ → ℕ) :
    Computes .nat Layout.nat.list List.range (fun _ => True) size (fun n => n) := by
  let St := Layout.nat.prod Layout.nat.chain
  let D : ℕ × ℕ × List ℕ → Prop := fun x => x.2.1 ≤ x.1
  have hc : ∀ dom : ℕ × ℕ × List ℕ → Prop, Computes (Layout.nat.prod St) (.prod .nat .nat)
      (fun x => (x.2.1, x.1)) dom (fun _ => 0) (fun _ => 0) := fun _ =>
    Computes.pair₀ (.rewire _ (fun i => Fin.natAdd _ (Fin.castAdd _ i)) fun _ _ _ _ h => h.2.1)
      (.rewire _ (fun i => Fin.castAdd _ i) fun _ _ _ _ h => h.1)
  have hgo : Computes (Layout.nat.prod St) .bool (fun x => decide (x.2.1 < x.1)) D (fun _ => 0)
      (fun _ => 0) :=
    (Computes.ltBit (fun _ => True) (fun _ => 0)).comp (hc D) (fun _ _ => trivial) fun _ _ => le_rfl
  let D₁ : ℕ × ℕ × List ℕ → Prop := fun x => D x ∧ decide (x.2.1 < x.1) = true
  have hf : Computes (Layout.nat.prod St) St (fun x => (x.2.1 + 1, x.2.1 :: x.2.2)) D₁ (fun _ => 0)
      (fun _ => 0) :=
    ((Computes.succBelow (fun x => x.1 < x.2) (fun _ h => h) (fun _ => 0)).comp (hc D₁)
      (fun x h => by simpa using h.2) fun _ _ => le_rfl).pair
      ((Computes.push .nat (fun _ => 0)).comp
        (.rewire (B := Layout.nat.prod Layout.nat.chain) _ (fun i => Fin.natAdd _ i)
          fun _ _ _ _ h => h.2) (fun _ _ => trivial) fun _ _ => le_rfl)
  have h₁ := Computes.loop (T := fun x => x.1 - x.2.1 + 1)
    (L := fun x => (x.1, (List.range' x.2.1 (x.1 - x.2.1)).reverse ++ x.2.2)) hgo hf (by
      rintro ⟨n, i, c⟩ hx hg
      exact ⟨of_decide_eq_true hg, le_rfl⟩) (by
      rintro ⟨n, i, c⟩ hx hg
      have h1 : ¬ i < n := of_decide_eq_false hg
      obtain rfl : i = n := Nat.le_antisymm hx (Nat.le_of_not_lt h1)
      simp) (by
      rintro ⟨n, i, c⟩ hx hg
      have h1 : i < n := of_decide_eq_true hg
      have h2 : n - i = n - (i + 1) + 1 := by omega
      dsimp only
      refine ⟨?_, by omega⟩
      rw [h2, List.range'_succ]
      simp)
  have h₂ : Computes .nat (Layout.nat.prod St) (fun n => (n, (0, []))) (fun _ => True) (fun _ => 0)
      (fun _ => 0) :=
    Computes.pair₀ (.rewire _ id fun _ _ _ _ h => h)
      (.pair₀ (.const (B := .nat) 0 (fun _ => 0) (fun _ => rfl) _ _) (.nilChain _ _ _ _))
  have h₃ : Computes St Layout.nat.chain Prod.snd (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    .rewire _ (fun i => Fin.natAdd _ i) fun _ _ _ _ h => h.2
  have h₄ := (Computes.finish .nat (fun _ => 0)).comp (h₃.comp (h₁.comp h₂
    (fun _ _ => Nat.zero_le _) fun _ _ => le_rfl) (fun _ _ => trivial) fun _ _ => le_rfl)
    (fun _ _ => trivial) fun _ _ => le_rfl
  refine h₄.weaken 3 (fun _ h => h) (fun n _ => ?_) (fun _ _ => by omega) fun n _ => ?_
  · simp [List.range_eq_range']
  · simp
    omega

/-- Apply a function to every entry. The function also gets a fixed input `x.1`. -/
theorem Computes.map {A : Layout X} {B : Layout Y} {C : Layout Z} {f : X × Y → Z}
    {dom : X × Y → Prop} {size t : X × Y → ℕ} (hf : Computes (A.prod B) C f dom size t)
    (size' : X × List Y → ℕ) (hsize : ∀ x, ∀ y ∈ x.2, dom (x.1, y) → size (x.1, y) ≤ size' x) :
    Computes (A.prod B.list) C.list (fun x => x.2.map fun y => f (x.1, y))
      (fun x => ∀ y ∈ x.2, dom (x.1, y)) size' (fun x => (x.2.map fun y => t (x.1, y) + 1).sum) :=
  (Computes.collect' (g := fun z => [z]) hf (Computes.push C (fun _ => 0)) (fun _ => le_rfl) size'
    hsize).weaken 1 (fun _ h => h) (fun x _ => by simp [List.map_eq_flatMap]) (fun _ _ => by omega)
    fun _ _ => by omega

/-- The time of a loop over a list: the sum of the times `t` of the passes, plus one for each pass. -/
def foldCost (f : X × σ × Y → σ) (t : X × σ × Y → ℕ) (x : X) : σ → List Y → ℕ
  | _, [] => 0
  | s, y :: l => t (x, s, y) + 1 + foldCost f t x (f (x, s, y)) l

/-- Every pass of a loop over a list starts in `dom`. -/
def FoldDom (f : X × σ × Y → σ) (dom : X × σ × Y → Prop) (x : X) : σ → List Y → Prop
  | _, [] => True
  | s, y :: l => dom (x, s, y) ∧ FoldDom f dom x (f (x, s, y)) l

/-- A loop over a list. -/
theorem Computes.foldl {A : Layout X} {S : Layout σ} {B : Layout Y} {f : X × σ × Y → σ}
    {dom : X × σ × Y → Prop} {size : X → ℕ} {t : X × σ × Y → ℕ}
    (hf : Computes (A.prod (S.prod B)) S f dom (fun x => size x.1) t) :
    Computes (A.prod (S.prod B.list)) S
      (fun x => x.2.2.foldl (fun s y => f (x.1, s, y)) x.2.1)
      (fun x => FoldDom f dom x.1 x.2.1 x.2.2) (fun x => size x.1)
      (fun x => foldCost f t x.1 x.2.1 x.2.2) :=
  .fold_of hf (FoldDom f dom) (foldCost f t) (fun _ _ _ _ h => h) fun _ _ _ _ _ => le_rfl

/-- Two lists, one after the other. -/
theorem Computes.append (B : Layout Y) (size : List Y × List Y → ℕ) :
    Computes (B.list.prod B.list) B.list (fun x => x.1 ++ x.2) (fun _ => True) size
      (fun x => x.1.length + x.2.length) := by
  have h₁ : Computes (B.list.prod B.list) (B.chain.prod B.list) (fun x => ([], x.1)) (fun _ => True)
      (fun _ => 0) (fun _ => 0) :=
    (Computes.nilChain _ B _ _).pair₀ (.rewire _ (fun i => Fin.castAdd _ i) fun _ _ _ _ h => h.1)
  have h₂ : Computes (B.list.prod B.list) B.list Prod.snd (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    .rewire _ (fun i => Fin.natAdd _ i) fun _ _ _ _ h => h.2
  have h₃ := Computes.pushAll B (fun _ => 0)
  have h₄ := (Computes.finish B (fun _ => 0)).comp (h₃.comp
    ((h₃.comp h₁ (fun _ _ => trivial) fun _ _ => le_rfl).pair h₂) (fun _ _ => trivial)
    fun _ _ => le_rfl) (fun _ _ => trivial) fun _ _ => le_rfl
  refine h₄.weaken 2 (fun _ h => h) (fun _ _ => by simp) (fun _ _ => by omega) fun _ _ => ?_
  simp
  omega

/-- A list of lists, one after the other. -/
theorem Computes.flatten (B : Layout Y) (size : List (List Y) → ℕ) :
    Computes B.list.list B.list List.flatten (fun _ => True) size
      (fun l => l.length + l.flatten.length) := by
  have h₁ : Computes (Layout.unit.prod (B.chain.prod B.list)) (B.chain.prod B.list) Prod.snd
      (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    .rewire _ (fun i => Fin.natAdd _ i) fun _ _ _ _ h => h.2
  have h₂ := Computes.fold_of (size := fun _ => 0) ((Computes.pushAll B (fun _ => 0)).comp h₁
    (fun _ _ => trivial) fun _ _ => le_rfl) (fun _ _ _ => True)
    (fun _ _ l => l.length + l.flatten.length) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
    fun _ _ _ _ _ => by simp; omega
  have h₃ : Computes B.list.list (Layout.unit.prod (B.chain.prod B.list.list)) (fun l => ((), ([], l)))
      (fun _ => True) (fun _ => 0) (fun _ => 0) :=
    Computes.pair₀ (.const () (fun i => i.elim0) (fun _ => trivial) _ _)
      ((Computes.nilChain _ B _ _).pair₀ (.rewire _ id fun _ _ _ _ h => h))
  have h₄ := (Computes.finish B (fun _ => 0)).comp (h₂.comp h₃ (fun _ _ => trivial) fun _ _ => le_rfl)
    (fun _ _ => trivial) fun _ _ => le_rfl
  have key : ∀ (l : List (List Y)) (c : List Y),
      l.foldl (fun s y => y.reverse ++ s) c = l.flatten.reverse ++ c := by
    intro l
    induction l with
    | nil => intro c; rfl
    | cons y l ih => intro c; simp [ih]
  refine h₄.weaken 2 (fun _ h => h) (fun l _ => ?_) (fun _ _ => by omega) fun l _ => ?_
  · dsimp only
    rw [key]
    simp
  · dsimp only
    rw [key]
    simp only [List.append_nil, List.length_reverse]
    omega

/-- A list in reverse order. -/
theorem Computes.reverse (B : Layout Y) (size : List Y → ℕ) :
    Computes B.list B.list List.reverse (fun _ => True) size List.length := by
  have h₁ := (Computes.pushAll B (fun _ => 0)).comp ((Computes.nilChain B.list B (fun _ => True)
    (fun _ => 0)).pair₀ (.self _ _ _)) (fun _ _ => trivial) fun _ _ => le_rfl
  refine ((Computes.freeze B (fun _ => 0)).comp h₁ (fun _ _ => trivial) fun _ _ => le_rfl).weaken 2
    (fun _ h => h) (fun _ _ => by simp) (fun _ _ => by omega) fun _ _ => ?_
  simp
  omega

/-- Add an entry at the front of a linked list, if there is one. -/
theorem Computes.pushOption (B : Layout Y) :
    Computes (B.option.prod B.chain) B.chain (fun x => x.1.toList.reverse ++ x.2) (fun _ => True)
      (fun _ => 0) (fun _ => 0) := by
  have hc : ∀ dom : Option Y × List Y → Prop, Computes (B.option.prod B.chain) B.chain Prod.snd dom
      (fun _ => 0) (fun _ => 0) := fun _ =>
    .rewire _ (fun i => Fin.natAdd _ i) fun _ _ _ _ h => h.2
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · refine (hc _).weaken 1 (fun _ h => h) (fun x _ => ?_) (fun _ _ => by omega) fun _ _ => by omega
    obtain ⟨y, c⟩ := x
    cases y with
    | none => rfl
    | some y => exact isEmptyElim y
  have hb : Computes (B.option.prod B.chain) .bool (fun x => x.1.isSome) (fun _ => True) (fun _ => 0)
      (fun _ => 0) := by
    refine .rewire _ (fun _ => Fin.castAdd B.chain.words (Fin.last B.words)) ?_
    rintro ⟨y, c⟩ v s - ⟨⟨h, -⟩, -⟩
    refine Eq.trans h ?_
    cases y <;> rfl
  have hy : Computes (B.option.prod B.chain) B (fun x => x.1.getD y₀)
      (fun x => True ∧ x.1.isSome = true) (fun _ => 0) (fun _ => 0) := by
    refine .rewire _ (fun i => Fin.castAdd B.chain.words i.castSucc) ?_
    rintro ⟨y, c⟩ v s ⟨-, hy⟩ ⟨⟨-, h⟩, -⟩
    cases y with
    | none => simp at hy
    | some y => exact h y rfl
  refine (Computes.ite hb ((Computes.push B (fun _ => 0)).comp (hy.pair (hc _)) (fun _ _ => trivial)
    fun _ _ => le_rfl) (hc _)).weaken 1 (fun _ h => h) (fun x _ => ?_) (fun _ _ => by omega)
    fun _ _ => by omega
  obtain ⟨y, c⟩ := x
  cases y <;> simp

/-- The entries that `f` keeps, with the new values that it gives them. -/
theorem Computes.filterMap {A : Layout X} {B : Layout Y} {C : Layout Z} {f : X × Y → Option Z}
    {dom : X × Y → Prop} {size t : X × Y → ℕ} (hf : Computes (A.prod B) C.option f dom size t)
    (size' : X × List Y → ℕ) (hsize : ∀ x, ∀ y ∈ x.2, dom (x.1, y) → size (x.1, y) ≤ size' x) :
    Computes (A.prod B.list) C.list (fun x => x.2.filterMap fun y => f (x.1, y))
      (fun x => ∀ y ∈ x.2, dom (x.1, y)) size' (fun x => (x.2.map fun y => t (x.1, y) + 1).sum) :=
  (Computes.collect' (g := Option.toList) hf (Computes.pushOption C)
    (fun v => by cases v <;> simp) size' hsize).weaken 1 (fun _ h => h)
    (fun x _ => by simp [List.filterMap_eq_flatMap_toList]) (fun _ _ => by omega)
    fun _ _ => by omega

end MinCostFlowRandomizedNearLinear
