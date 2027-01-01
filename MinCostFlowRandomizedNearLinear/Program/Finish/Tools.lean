module

public import MinCostFlowRandomizedNearLinear.Program.Check.Tools

/-!
# Tools for the steps after the loop of Algorithm 2

Rules for programs that overwrite arrays, where every step takes constant time, and one rule for a loop
that starts with arrays of zeros. The result of the loop is described by an invariant.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace FinishProgram

open Cslib.WordRAM BoxProgram ArrayRuns

variable {X Y Z σ : Type*} {q : ℕ} {A : Layout X} {B : Layout Y} {C : Layout Z}
  {D : X → (Fin q → List ℕ) → Prop} {dom : X → Prop} {h T : X → ℕ}

/-! ### Natural numbers with `O(h)` bits -/

/-- The number `f x` is computed in `O(T)` steps and has `O(h)` bits. -/
def Nn (A : Layout X) (dom : X → Prop) (h T : X → ℕ) (f : X → ℕ) : Prop :=
  Computes A .nat f dom h T ∧ ∃ k, ∀ x, dom x → Nat.size (f x) ≤ k * (h x + 1)

theorem Nn.sub {f g : X → ℕ} (hf : Nn A dom h T f) (hg : Nn A dom h T g) :
    Nn A dom h T fun x => f x - g x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨hg, l, hl⟩ := hg
  refine ⟨comp computes_sub (pair hf hg) (k + l) (fun _ _ => trivial) (fun x hx => ?_)
    fun _ _ => Nat.zero_le _, k, fun x hx => (Nat.size_le_size (Nat.sub_le _ _)).trans (hk x hx)⟩
  have := hk x hx; have := hl x hx
  simp only [bits₂, Nat.add_mul]; omega

theorem Nn.add {f g : X → ℕ} (hf : Nn A dom h T f) (hg : Nn A dom h T g) :
    Nn A dom h T fun x => f x + g x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨hg, l, hl⟩ := hg
  refine ⟨comp computes_add (pair hf hg) (k + l) (fun _ _ => trivial) (fun x hx => ?_)
    fun _ _ => Nat.zero_le _, k + l + 1, fun x hx => ?_⟩
  · have := hk x hx; have := hl x hx
    simp only [bits₂, Nat.add_mul]; omega
  · have := hk x hx; have := hl x hx; have := size_add_le (f x) (g x)
    simp only [Nat.add_mul]; omega

theorem Nn.const (c : ℕ) : Nn A dom h T fun _ => c :=
  ⟨natConst c dom h T, Nat.size c, fun _ _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

/-- A comparison. It needs no bound on the numbers. -/
theorem natLt {f g : X → ℕ} (hf : Computes A .nat f dom h T) (hg : Computes A .nat g dom h T) :
    Computes A .bool (fun x => decide (f x < g x)) dom h T :=
  comp (F := fun x => (f x, g x)) (treeFast_lt fun _ => 0) (pair hf hg) 0
    (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

/-! ### Constant time programs that overwrite arrays -/

/-- A program in constant time that overwrites arrays. -/
abbrev Up (A : Layout X) (B : Layout Y) (F : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ))
    (D : X → (Fin q → List ℕ) → Prop) (h : X → ℕ) : Prop :=
  Updates A B F D (fun x _ => h x) fun _ _ => 0

theorem Up.weaken {F F' : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)}
    {D' : X → (Fin q → List ℕ) → Prop} (hF : Up A B F D h) (hD : ∀ x a, D' x a → D x a)
    (e : ∀ x a, D' x a → F' x a = F x a) : Up A B F' D' h :=
  updates_precomp hF id id 1 (fun _ _ _ h => h) hD e (fun _ _ _ => by simp only [id]; omega)
    fun _ _ _ => by omega

/-- A program that does not use the arrays. -/
theorem Up.pure (hB : B.IsWords) {F : X → Y} (hF : Computes A B F dom h fun _ => 0)
    (hD : ∀ x a, D x a → dom x) : Up A B (fun x a => (F x, a)) D h :=
  Up.weaken (Updates.of_computes hB hF) hD fun _ _ _ => rfl

/-- One program after another. -/
theorem Up.bind {F : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)}
    {G : X × Y → (Fin q → List ℕ) → Z × (Fin q → List ℕ)}
    {D' : X × Y → (Fin q → List ℕ) → Prop} (hF : Up A B F D h)
    (hG : Up (A.prod B) C G D' fun y => h y.1)
    (hD : ∀ x a, D x a → D' (x, (F x a).1) (F x a).2) :
    Up A C (fun x a => G (x, (F x a).1) (F x a).2) D h :=
  Updates.bind hF hG fun x a hx => ⟨hD x a hx, le_rfl⟩

/-- One program after another, when the first one only changes the arrays. -/
theorem Up.seq {F : X → (Fin q → List ℕ) → Unit × (Fin q → List ℕ)}
    {G : X → (Fin q → List ℕ) → Z × (Fin q → List ℕ)} {D' : X → (Fin q → List ℕ) → Prop}
    (hF : Up A .unit F D h) (hG : Up A C G D' h) (hD : ∀ x a, D x a → D' x (F x a).2) :
    Up A C (fun x a => G x (F x a).2) D h :=
  hF.bind (G := fun y => G y.1) (D' := fun y => D' y.1)
    (updates_precomp hG (fun y => y.1) (fun i => Fin.castAdd _ i) 1 (fun _ _ _ h => h.1)
      (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => by dsimp only; omega) fun _ _ _ => by omega) hD

/-- Read an entry of array `i`. -/
theorem Up.read (i : Fin q) {j : X → ℕ} (hj : Computes A .nat j dom h fun _ => 0)
    (hD : ∀ x a, D x a → dom x ∧ j x < (a i).length) :
    Up A .nat (fun x a => ((a i).getD (j x) 0, a)) D h := by
  have h1 : Up (q := q) A .nat (fun x a => (j x, a)) D h :=
    .pure (fun _ _ _ _ h => h) hj fun x a hx => (hD x a hx).1
  have h2 : Up (q := q) (A.prod .nat) .nat (fun y a => ((a i)[y.2]?.getD 0, a))
      (fun y a => y.2 < (a i).length) fun y => h y.1 :=
    updates_precomp (Updates.read i fun _ _ => 0) (fun y => y.2) (fun i => Fin.natAdd _ i) 1
      (fun _ _ _ h => h.2) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => by omega)
      fun _ _ _ => by omega
  exact (h1.bind h2 fun x a hx => (hD x a hx).2).weaken (fun _ _ h => h) fun x a _ => by
    simp [List.getD_eq_getElem?_getD]

/-- Write an entry of array `i`. -/
theorem Up.write (i : Fin q) {j v : X → ℕ} (hj : Computes A .nat j dom h fun _ => 0)
    (hv : Computes A .nat v dom h fun _ => 0) (hD : ∀ x a, D x a → dom x ∧ j x < (a i).length) :
    Up A .unit (fun x a => ((), Function.update a i ((a i).set (j x) (v x)))) D h := by
  have h1 : Up (q := q) A (Layout.nat.prod .nat) (fun x a => ((j x, v x), a)) D h :=
    .pure (fun _ _ _ _ h => h) (pair hj hv) fun x a hx => (hD x a hx).1
  have h2 : Up (q := q) (A.prod (Layout.nat.prod .nat)) .unit
      (fun y a => ((), Function.update a i ((a i).set y.2.1 y.2.2)))
      (fun y a => y.2.1 < (a i).length) fun y => h y.1 :=
    updates_precomp (Updates.write i fun _ _ => 0) (fun y => y.2) (fun i => Fin.natAdd _ i) 1
      (fun _ _ _ h => h.2) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => by omega)
      fun _ _ _ => by omega
  exact h1.bind h2 fun x a hx => (hD x a hx).2

/-- A branch. The condition does not use the arrays. -/
theorem Up.ite {c : X → Bool} {F G : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)}
    (hc : Computes A .bool c dom h fun _ => 0) (hD : ∀ x a, D x a → dom x)
    (hF : Up A B F (fun x a => D x a ∧ c x = true) h)
    (hG : Up A B G (fun x a => D x a ∧ c x = false) h) :
    Up A B (fun x a => if c x then F x a else G x a) D h :=
  Updates.ite (c := fun x _ => c x) (Up.pure (fun _ _ _ _ h => h) hc hD) hF hG

/-! ### Loops -/

/-- At most `n` passes of a loop. -/
def iter {go : X × σ → Bool} {f : X × σ → (Fin q → List ℕ) → σ × (Fin q → List ℕ)} :
    ℕ → X × σ → (Fin q → List ℕ) → σ × (Fin q → List ℕ)
  | 0, x, a => (x.2, a)
  | n + 1, x, a => if go x then iter (go := go) (f := f) n (x.1, (f x a).1) (f x a).2 else (x.2, a)

/-- A loop over a state `s` in registers and over arrays. It starts at `s₀ x` with arrays of zeros of the
lengths `n x i`. The invariant `I` holds before every pass, and the potential `P` falls in every pass. The
program returns the final arrays. -/
theorem exists_loop {S : Layout σ} (hS : S.IsWords) {go : X × σ → Bool}
    {f : X × σ → (Fin q → List ℕ) → σ × (Fin q → List ℕ)} {s₀ : X → σ} {n : X → Fin q → ℕ}
    (I : X × σ → (Fin q → List ℕ) → Prop) (P : X × σ → (Fin q → List ℕ) → ℕ)
    (hdom : ∀ y a, I y a → dom y.1)
    (hgo : Computes (A.prod S) .bool go (fun y => dom y.1) (fun y => h y.1) fun _ => 0)
    (hf : Up (A.prod S) S f (fun y a => I y a ∧ go y = true) fun y => h y.1)
    (hstep : ∀ y a, I y a → go y = true → I (y.1, (f y a).1) (f y a).2 ∧
      P (y.1, (f y a).1) (f y a).2 + 1 ≤ P y a)
    (hs : Computes A S s₀ dom h fun _ => 0)
    (hn : ∀ i, Computes A .nat (fun x => n x i) dom h fun _ => 0)
    (h0 : ∀ x, dom x → I (x, s₀ x) fun i => List.replicate (n x i) 0) (K : ℕ)
    (hK : ∀ x, dom x → ∑ i, n x i + P (x, s₀ x) (fun i => List.replicate (n x i) 0) ≤ K * (T x + 1)) :
    ∃ G : X → Fin q → List ℕ, (∀ x, dom x → ∃ s, I (x, s) (G x) ∧ go (x, s) = false) ∧
      ∀ i, Computes A Layout.nat.list (fun x => G x i) dom h T := by
  let it := iter (go := go) (f := f)
  have hfuel : ∀ (m m' : ℕ) (y : X × σ) (a : Fin q → List ℕ), I y a → P y a ≤ m → P y a ≤ m' →
      it m y a = it m' y a ∧ I (y.1, (it m y a).1) (it m y a).2 ∧ go (y.1, (it m y a).1) = false := by
    intro m
    induction m with
    | zero =>
      intro m' y a hI h1 h2
      have hg : go y = false := by
        by_contra hg
        have := (hstep y a hI (by simpa using hg)).2
        omega
      refine ⟨?_, hI, hg⟩
      cases m' with
      | zero => rfl
      | succ m' => simp [it, iter, hg]
    | succ m ih =>
      intro m' y a hI h1 h2
      cases hg : go y with
      | false =>
        refine ⟨?_, by simpa [it, iter, hg] using hI, by simp [it, iter, hg]⟩
        cases m' with
        | zero => simp [it, iter, hg]
        | succ m' => simp [it, iter, hg]
      | true =>
        obtain ⟨g1, g2⟩ := hstep y a hI hg
        cases m' with
        | zero => omega
        | succ m' =>
          have := ih m' (y.1, (f y a).1) (f y a).2 g1 (by omega) (by omega)
          simpa only [it, iter, hg, ite_true] using this
  let L : X × σ → (Fin q → List ℕ) → σ × (Fin q → List ℕ) := fun y a => it (P y a) y a
  have hL : Updates (A.prod S) S L I (fun y _ => h y.1) fun y a => P y a + 1 := by
    refine Updates.loop hS (t := fun _ _ => 0)
      (Up.pure (D := I) (fun _ _ _ _ h => h) hgo hdom) hf ?_ ?_ ?_
    · exact fun y a hI hg => ⟨(hstep y a hI hg).1, le_rfl⟩
    · intro y a hI hg
      refine ⟨?_, by omega⟩
      change it (P y a) y a = _
      rw [(hfuel (P y a) (P y a + 1) y a hI le_rfl (by omega)).1]
      simp [it, iter, hg]
    · intro y a hI hg
      obtain ⟨g1, g2⟩ := hstep y a hI hg
      refine ⟨?_, by omega⟩
      obtain ⟨p, hp⟩ : ∃ p, P y a = p + 1 := ⟨P y a - 1, by omega⟩
      change it (P y a) y a = it _ _ _
      rw [hp]
      refine Eq.trans ?_ (hfuel p _ _ _ g1 (by omega) le_rfl).1
      simp only [it, iter, hg, ite_true]
  have h1 : Up (q := q) A S (fun x a => (s₀ x, a)) (fun x a => dom x ∧ I (x, s₀ x) a) h :=
    .pure hS hs fun _ _ h => h.1
  have h2 := Updates.bind h1 hL fun x a hx => ⟨hx.2, le_rfl⟩
  have h3 := Updates.run hS h2 hn fun x hx => ⟨⟨hx, h0 x hx⟩, le_rfl⟩
  have h4 := BoxProgram.mono (T' := T) h3 (fun _ h => h) (K + 1) fun x hx => by
    have := hK x hx
    dsimp only at this ⊢
    have e : (K + 1) * (T x + 1) = K * (T x + 1) + (T x + 1) := by ring
    omega
  refine ⟨fun x => (L (x, s₀ x) fun i => List.replicate (n x i) 0).2, fun x hx => ?_, fun i => ?_⟩
  · exact ⟨_, (hfuel _ _ _ _ (h0 x hx) le_rfl le_rfl).2⟩
  · have h5 := uncomap (B := Layout.nat.list.list) List.ofFn (snd h4)
    exact BoxProgram.congr (CheckProgram.entry [] h5 (natConst i dom h T) fun x _ => by simp)
      fun x _ => by simp

end FinishProgram

end MinCostFlowRandomizedNearLinear
