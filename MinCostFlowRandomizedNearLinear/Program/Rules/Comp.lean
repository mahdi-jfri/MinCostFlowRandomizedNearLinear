module

public import CslibFrontier.Computability.WordRAM.Realization.GlueVector
public import CslibFrontier.Computability.WordRAM.Realization.Branch
public import CslibFrontier.Computability.WordRAM.Realization.Primitive
public import MinCostFlowRandomizedNearLinear.Program.Compose

/-!
# Contracts with a precondition and a postcondition

`Comp R Q size time` is a more flexible form of `Computes`, used only in the proofs of the rules. The
precondition `R` and the postcondition `Q` are any relations between the object, the registers and the
memory. So `Comp` can also describe single instructions and programs that write into fresh cells.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y Z : Type*} {k l m : ℕ}

/-- Replace the registers by registers with the same values. -/
theorem Layout.Holds.cast {A : Layout X} {x : X} {v v' : Fin A.words → ℕ} {s : Memory.State}
    (h : A.Holds x v s) (e : ∀ i, v' i = v i) : A.Holds x v' s :=
  (funext e : v' = v) ▸ h

/-- One program takes every state with `R x v s` to a state with `Q x v s v' s'`, with the bounds on
time and memory of `Computes`. -/
def Comp (R : X → (Fin k → ℕ) → Memory.State → Prop)
    (Q : X → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop) (size time : X → ℕ) :
    Prop :=
  ∃ (p : (Fin k → ℕ) → Memory.Prog (Fin l → ℕ)) (C : ℕ) (work : (Fin k → ℕ) → Memory.State → ℕ),
    Realizes wordOps p (.refl _) (.refl _)
      (fun w v s => ∃ x, R x v s ∧ Room C (size x) (time x) w s) work ∧
    ∀ x v s w, R x v s → Room C (size x) (time x) w s → (∀ i, Fits w (v i)) →
      Memory.WellFormed w s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p v)) ∧
      Q x v s ((Memory.spec w).clientResult s (p v)) ((Memory.spec w).clientState s (p v)) ∧
      ((Memory.spec w).clientState s (p v)).frontier ≤ s.frontier + C * (time x + 1) ∧
      memoryCost (p v) s + work v s ≤ C * (time x + 1)

theorem Computes.toComp {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → Prop} {size time : X → ℕ}
    (h : Computes A B F dom size time) :
    Comp (fun x v s => dom x ∧ A.Holds x v s) (fun x _ s v' s' => B.Holds (F x) v' s' ∧ Extends s s')
      size time := by
  obtain ⟨p, C, work, hp, hrun⟩ := h
  refine ⟨p, C, work, hp.consequence (fun w v s _ _ hs => ?_) fun _ _ => le_rfl, ?_⟩
  · obtain ⟨x, ⟨hx, hA⟩, hr⟩ := hs
    exact ⟨x, hx, hA, hr⟩
  · intro x v s w hR hr hv hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrun x v s w hR.1 hR.2 hr hv hw
    exact ⟨h1, ⟨h2, h3⟩, h4, h5⟩

theorem Comp.toComputes {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → Prop} {size time : X → ℕ}
    (h : Comp (fun x v s => dom x ∧ A.Holds x v s)
      (fun x _ s v' s' => B.Holds (F x) v' s' ∧ Extends s s') size time) :
    Computes A B F dom size time := by
  obtain ⟨p, C, work, hp, hrun⟩ := h
  refine ⟨p, C, work, hp.consequence (fun w v s _ _ hs => ?_) fun _ _ => le_rfl, ?_⟩
  · obtain ⟨x, hx, hA, hr⟩ := hs
    exact ⟨x, ⟨hx, hA⟩, hr⟩
  · intro x v s w hx hA hr hv hw
    obtain ⟨h1, h2, h4, h5⟩ := hrun x v s w ⟨hx, hA⟩ hr hv hw
    exact ⟨h1, h2.1, h2.2, h4, h5⟩

/-- Change the objects, the precondition, the postcondition and the bounds. -/
theorem Comp.conseq {R : X → (Fin k → ℕ) → Memory.State → Prop}
    {Q : X → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop} {size time : X → ℕ}
    {R' : Y → (Fin k → ℕ) → Memory.State → Prop}
    {Q' : Y → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop} {size' time' : Y → ℕ}
    (h : Comp R Q size time) (K : ℕ)
    (hR : ∀ y v s, R' y v s → ∃ x, R x v s ∧ (∀ v' s', Q x v s v' s' → Q' y v s v' s') ∧
      size x ≤ K * (size' y + 1) ∧ time x ≤ K * (time' y + 1)) : Comp R' Q' size' time' := by
  obtain ⟨p, C, work, hp, hrun⟩ := h
  have hle : ∀ a b : ℕ, a ≤ K * (b + 1) → C * (a + 1) ≤ C * (K + 1) * (b + 1) := fun a b hab => by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left C ?_
    have : (K + 1) * (b + 1) = K * (b + 1) + (b + 1) := by ring
    omega
  have hroom : ∀ x y w s, size x ≤ K * (size' y + 1) → time x ≤ K * (time' y + 1) →
      Room (C * (K + 1)) (size' y) (time' y) w s → Room C (size x) (time x) w s :=
    fun x y w s h1 h2 hr => ⟨(hle _ _ h1).trans hr.1, by
      have := hle _ _ h2
      have := hr.2
      omega⟩
  refine ⟨p, C * (K + 1), work, hp.consequence (fun w v s _ _ hs => ?_) fun _ _ => le_rfl, ?_⟩
  · obtain ⟨y, hy, hr⟩ := hs
    obtain ⟨x, hx, -, h1, h2⟩ := hR y v s hy
    exact ⟨x, hx, hroom x y w s h1 h2 hr⟩
  · intro y v s w hy hr hv hw
    obtain ⟨x, hx, hQ, h1, h2⟩ := hR y v s hy
    obtain ⟨g1, g2, g3, g4⟩ := hrun x v s w hx (hroom x y w s h1 h2 hr) hv hw
    have := hle _ _ h2
    exact ⟨g1, hQ _ _ g2, by omega, by omega⟩

/-- Change only the conditions. -/
theorem Comp.post {R R' : X → (Fin k → ℕ) → Memory.State → Prop}
    {Q Q' : X → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop} {size time : X → ℕ}
    (h : Comp R Q size time) (hR : ∀ x v s, R' x v s → R x v s)
    (hQ : ∀ x v s v' s', R' x v s → Q x v s v' s' → Q' x v s v' s') : Comp R' Q' size time :=
  h.conseq 1 fun x v s hx => ⟨x, hR x v s hx, fun v' s' => hQ x v s v' s' hx, by omega, by omega⟩

/-- The state after a sequence of two programs. -/
theorem runClient_seq {α β : Type} (w : ℕ) (p : Memory.Prog α) (q : α → Memory.Prog β)
    (s : Memory.State) :
    (Memory.spec w).clientResult s (p.bind q) = (Memory.spec w).clientResult
        ((Memory.spec w).clientState s p) (q ((Memory.spec w).clientResult s p)) ∧
      (Memory.spec w).clientState s (p.bind q) = (Memory.spec w).clientState
        ((Memory.spec w).clientState s p) (q ((Memory.spec w).clientResult s p)) := by
  constructor <;> simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
    StateTransitionSpec.runClient_bind]

/-- One program after another. The second one gets the input registers and the result of the first one. -/
theorem Comp.bind {R : X → (Fin k → ℕ) → Memory.State → Prop}
    {M : X → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop}
    {R' : Y → (Fin (k + l) → ℕ) → Memory.State → Prop}
    {N : Y → (Fin (k + l) → ℕ) → Memory.State → (Fin m → ℕ) → Memory.State → Prop}
    {Q : X → (Fin k → ℕ) → Memory.State → (Fin m → ℕ) → Memory.State → Prop}
    {size time time₂ : X → ℕ} {size' time' : Y → ℕ}
    (hp : Comp R M size time) (hq : Comp R' N size' time')
    (h : ∀ x v s a s', R x v s → M x v s a s' → ∃ y, R' y (Fin.append v a) s' ∧
      size' y ≤ size x ∧ time' y ≤ time₂ x ∧ ∀ b s'', N y (Fin.append v a) s' b s'' → Q x v s b s'') :
    Comp R Q size (fun x => time x + time₂ x) := by
  obtain ⟨p, C₁, work₁, hp, hrun₁⟩ := hp
  obtain ⟨q, C₂, work₂, hq, hrun₂⟩ := hq
  let q' : (Fin k → ℕ) × (Fin l → ℕ) → Memory.Prog (Fin m → ℕ) := fun d => q (Fin.append d.1 d.2)
  have hq' := hq.reindex (fun d : (Fin k → ℕ) × (Fin l → ℕ) => Fin.append d.1 d.2)
    (appendWords (.refl _) (.refl _)) id (fun _ _ => rfl)
  have hb := Realizes.bind hp hq'
  have hexp : ∀ x, (C₁ + C₂ + 1) * (time x + time₂ x + 1) =
      C₁ * (time x + 1) + C₂ * (time₂ x + 1) + C₁ * time₂ x + C₂ * time x +
        (time x + time₂ x + 1) := fun x => by ring
  have hmid : ∀ x v s w, R x v s → Room (C₁ + C₂ + 1) (size x) (time x + time₂ x) w s →
      (∀ i, Fits w (v i)) → Memory.WellFormed w s →
      let v' := (Memory.spec w).clientResult s (p v)
      let s' := (Memory.spec w).clientState s (p v)
      Room C₁ (size x) (time x) w s ∧ (∀ i, Fits w (Fin.append v v' i)) ∧ Memory.WellFormed w s' ∧
        ∃ y, R' y (Fin.append v v') s' ∧ time' y ≤ time₂ x ∧ Room C₂ (size' y) (time' y) w s' ∧
          ∀ b s'', N y (Fin.append v v') s' b s'' → Q x v s b s'' := by
    intro x v s w hx hr hv hw v' s'
    have hexp' : (C₁ + C₂ + 1) * (size x + 1) =
        C₁ * (size x + 1) + C₂ * (size x + 1) + (size x + 1) := by ring
    have hexp := hexp x
    have hr₁ : Room C₁ (size x) (time x) w s := ⟨by have := hr.1; omega, by have := hr.2; omega⟩
    obtain ⟨h1, h2, h4, -⟩ := hrun₁ x v s w hx hr₁ hv hw
    obtain ⟨y, hy, hys, hyt, hyN⟩ := h x v s v' s' hx h2
    refine ⟨hr₁, fun i => ?_, ?_, y, hy, hyt, ⟨?_, ?_⟩, hyN⟩
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simpa using hv a
      · simpa using fits_result hp hv hw ⟨x, hx, hr₁⟩ h1 b
    · have := hw.run h1
      rwa [StateTransitionSpec.run_runClient] at this
    · have := Nat.mul_le_mul_left C₂ (Nat.add_le_add_right hys 1)
      have := hr.1
      omega
    · have := Nat.mul_le_mul_left C₂ (Nat.add_le_add_right hyt 1)
      have := hr.2
      change s'.frontier ≤ _ at h4
      omega
  refine ⟨fun v => (p v).bind fun a => q' (v, a), C₁ + C₂ + 1, _,
    hb.consequence (fun w v s hv hw hs => ?_) fun _ _ => le_rfl, ?_⟩
  · obtain ⟨x, hx, hr⟩ := hs
    obtain ⟨m1, -, -, y, m2, -, m3, -⟩ := hmid x v s w hx hr hv hw
    rw [clientResult_width, clientState_width] at m2
    rw [clientState_width] at m3
    exact ⟨⟨x, hx, m1⟩, ⟨y, m2, m3⟩⟩
  · intro x v s w hx hr hv hw
    obtain ⟨m1, m4, m5, y, m2, mt, m3, mN⟩ := hmid x v s w hx hr hv hw
    obtain ⟨h1, h2, h4, h5⟩ := hrun₁ x v s w hx m1 hv hw
    obtain ⟨g1, g2, g4, g5⟩ := hrun₂ y _ _ w m2 m3 m4 m5
    have hexp := hexp x
    have := Nat.mul_le_mul_left C₂ (Nat.add_le_add_right mt 1)
    rw [(runClient_seq w _ _ s).1, (runClient_seq w _ _ s).2]
    refine ⟨(validHistory_bind w _ _ s).mpr ⟨h1, g1⟩, mN _ _ g2, ?_, ?_⟩
    · refine g4.trans ?_
      change _ ≤ s.frontier + (C₁ + C₂ + 1) * (time x + time₂ x + 1)
      omega
    · rw [memoryCost_bind]
      change _ ≤ (C₁ + C₂ + 1) * (time x + time₂ x + 1)
      rw [clientResult_width, clientState_width] at g5
      refine le_trans (b := (memoryCost (p v) s + work₁ v s) + C₂ * (time' y + 1) + 1) ?_ (by omega)
      refine le_trans (le_of_eq ?_) (Nat.add_le_add_right (Nat.add_le_add_left g5 _) 1)
      simp only [q']
      ring

/-- Feed the program from other registers. -/
theorem Comp.reindex {R : X → (Fin k → ℕ) → Memory.State → Prop}
    {Q : X → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop} {size time : X → ℕ}
    (h : Comp R Q size time) (ix : Fin k → Fin m) :
    Comp (fun x v s => R x (v ∘ ix) s) (fun x v s v' s' => Q x (v ∘ ix) s v' s') size time := by
  obtain ⟨p, C, work, hp, hrun⟩ := h
  refine ⟨fun v => p (v ∘ ix), C, fun v s => work (v ∘ ix) s,
    hp.reindex (fun v : Fin m → ℕ => v ∘ ix) (.refl _) ix (fun _ _ => rfl), ?_⟩
  intro x v s w hx hr hv hw
  exact hrun x _ s w hx hr (fun i => hv _) hw

/-- A branch on a condition on the registers. -/
theorem Comp.branch {R : X → (Fin k → ℕ) → Memory.State → Prop}
    {Q : X → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop} {size time : X → ℕ}
    (c : Cond k) (hp : Comp (fun x v s => R x v s ∧ test c v) Q size time)
    (hn : Comp (fun x v s => R x v s ∧ ¬ test c v) Q size time) : Comp R Q size time := by
  obtain ⟨p, C₁, work₁, hp, hrun₁⟩ := hp
  obtain ⟨q, C₂, work₂, hq, hrun₂⟩ := hn
  have hb := Realizes.branch c hp hq
  have h1 : ∀ t, C₁ * (t + 1) + 2 ≤ (C₁ + C₂ + 2) * (t + 1) := fun t => by
    have : (C₁ + C₂ + 2) * (t + 1) = C₁ * (t + 1) + C₂ * (t + 1) + 2 * t + 2 := by ring
    omega
  have h2 : ∀ t, C₂ * (t + 1) + 2 ≤ (C₁ + C₂ + 2) * (t + 1) := fun t => by
    have : (C₁ + C₂ + 2) * (t + 1) = C₁ * (t + 1) + C₂ * (t + 1) + 2 * t + 2 := by ring
    omega
  have hr₁ : ∀ x w s, Room (C₁ + C₂ + 2) (size x) (time x) w s → Room C₁ (size x) (time x) w s :=
    fun x w s hr => ⟨by have := h1 (size x); have := hr.1; omega,
      by have := h1 (time x); have := hr.2; omega⟩
  have hr₂ : ∀ x w s, Room (C₁ + C₂ + 2) (size x) (time x) w s → Room C₂ (size x) (time x) w s :=
    fun x w s hr => ⟨by have := h2 (size x); have := hr.1; omega,
      by have := h2 (time x); have := hr.2; omega⟩
  refine ⟨_, C₁ + C₂ + 2, _, hb.consequence (fun w v s _ _ hs => ?_) fun _ _ => le_rfl, ?_⟩
  · obtain ⟨x, hx, hr⟩ := hs
    change if test c v then _ else _
    split_ifs with ht
    · exact ⟨x, ⟨hx, ht⟩, hr₁ x w s hr⟩
    · exact ⟨x, ⟨hx, ht⟩, hr₂ x w s hr⟩
  · intro x v s w hx hr hv hw
    have h1 := h1 (time x)
    have h2 := h2 (time x)
    by_cases ht : test c v
    · have ht' : test c ((Function.Embedding.refl (Fin k → ℕ)) v) := ht
      simp only [ite_eq_left ht']
      obtain ⟨g1, g2, g3, g4⟩ := hrun₁ x v s w ⟨hx, ht⟩ (hr₁ x w s hr) hv hw
      exact ⟨g1, g2, by omega, by omega⟩
    · have ht' : ¬ test c ((Function.Embedding.refl (Fin k → ℕ)) v) := ht
      simp only [ite_eq_right ht']
      obtain ⟨g1, g2, g3, g4⟩ := hrun₂ x v s w ⟨hx, ht⟩ (hr₂ x w s hr) hv hw
      exact ⟨g1, g2, by omega, by omega⟩

/-! ## Single instructions -/

/-- Return the registers that encode the answer, instead of the answer. -/
theorem Realizes.toWords {α : Type} {p : (Fin k → ℕ) → Memory.Prog α} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → (Fin k → ℕ) → Memory.State → Prop} {work : (Fin k → ℕ) → Memory.State → ℕ}
    (h : Realizes wordOps p (.refl _) output safe work) :
    Realizes wordOps (fun v => (p v).bind fun a => .pure (output a)) (.refl _) (.refl _) safe work := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, emit, ?_⟩
  intro r frontier src tmp hi hd hf hs
  obtain ⟨h1, h2⟩ := he frontier src tmp hi hd hf hs
  refine ⟨h1, fun w v x hx hin hsafe hv => ?_⟩
  obtain ⟨y, hy, hm, ho, hfr⟩ := h2 w v x hx hin hsafe ((validHistory_bind w _ _ _).mp hv).1
  refine ⟨y, ?_, ?_, ?_, hfr⟩
  · rw [memoryCost_bind]
    exact hy
  · rw [(runClient_seq w _ _ _).2]
    exact hm
  · intro i
    rw [(runClient_seq w _ _ _).1]
    exact ho i

/-- New registers computed from the old ones, without memory. A constant `K` is given; numbers up to `K`
fit in a word. -/
theorem Comp.glue {R : X → (Fin k → ℕ) → Memory.State → Prop} (size time : X → ℕ)
    (g bound : Fin l → (Fin k → ℕ) → ℕ) {P : (Fin k → ℕ) → Prop} (K : ℕ)
    (hg : ∀ i, GlueComputable wordOps (g i) P (bound i)) (hP : ∀ x v s, R x v s → P v)
    (hfit : ∀ x v s w i, R x v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s → Fits w K →
      Fits w (bound i v)) :
    Comp R (fun _ v s v' s' => v' = (fun i => g i v) ∧ s' = s) size time := by
  choose t ht using hg
  have h := Realizes.glueVector (B := wordOps) (.refl (Fin k → ℕ)) (.refl (Fin l → ℕ))
    (fun v i => g i v) g bound t (fun _ _ => rfl) ht
  have hK : ∀ x w s, Room (K + (∑ i, t i) + l) (size x) (time x) w s → Fits w K := fun x w s hr => by
    have h1 := Nat.le_mul_of_pos_right (K + (∑ i, t i) + l) (Nat.succ_pos (time x))
    have h2 := hr.2
    simp only [Nat.succ_eq_add_one] at h1
    change K < 2 ^ w
    omega
  refine ⟨_, K + (∑ i, t i) + l, _, h.consequence (fun w v s hv hw hs => ?_) fun _ _ => le_rfl, ?_⟩
  · obtain ⟨x, hx, hr⟩ := hs
    exact ⟨hP x v s hx, fun i => hfit x v s w i hx hv hw (hK x w s hr)⟩
  · intro x v s w hx hr hv hw
    refine ⟨trivial, ⟨rfl, rfl⟩, Nat.le_add_right _ _, ?_⟩
    have h1 := Nat.le_mul_of_pos_right (K + (∑ i, t i) + l) (Nat.succ_pos (time x))
    change 0 + ((∑ i, t i) + l) ≤ _
    simp only [Nat.succ_eq_add_one] at h1
    omega

/-- A branch on whether a register is zero. -/
theorem Comp.branchZero {R : X → (Fin k → ℕ) → Memory.State → Prop}
    {Q : X → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop} {size time : X → ℕ}
    (i : Fin k) (hp : Comp (fun x v s => R x v s ∧ v i = 0) Q size time)
    (hn : Comp (fun x v s => R x v s ∧ v i ≠ 0) Q size time) : Comp R Q size time := by
  have hz : Comp R (fun _ _ s v' s' => v' = (fun _ : Fin 1 => 0) ∧ s' = s) size (fun _ => 0) :=
    Comp.glue size _ (fun _ _ => 0) (fun _ _ => 0) (P := fun _ => True) 0
      (fun _ => .const 0 fun _ _ => le_rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ h => h
  have hb : Comp (fun x v s => R x (v ∘ Fin.castAdd 1) s ∧ v (Fin.natAdd k 0) = 0)
      (fun x v s v' s' => Q x (v ∘ Fin.castAdd 1) s v' s') size time := by
    refine Comp.branch (.eq (Fin.castAdd 1 i) (Fin.natAdd k 0)) ?_ ?_
    · refine (hp.reindex (Fin.castAdd 1)).post ?_ fun _ _ _ _ _ _ h => h
      rintro x v s ⟨⟨hR, h0⟩, ht⟩
      exact ⟨hR, (show v (Fin.castAdd 1 i) = v (Fin.natAdd k 0) from ht).trans h0⟩
    · refine (hn.reindex (Fin.castAdd 1)).post ?_ fun _ _ _ _ _ _ h => h
      rintro x v s ⟨⟨hR, h0⟩, ht⟩
      exact ⟨hR, fun h => ht (show v (Fin.castAdd 1 i) = v (Fin.natAdd k 0) from h.trans h0.symm)⟩
  refine (Comp.bind (time₂ := time) (Q := Q) hz hb ?_).conseq 1
    fun x v s hx => ⟨x, hx, fun _ _ h => h, by omega, by omega⟩
  rintro x v s a s' hx ⟨rfl, rfl⟩
  have : Fin.append v (fun _ : Fin 1 => 0) ∘ Fin.castAdd 1 = v := funext fun i => Fin.append_left _ _ i
  refine ⟨x, ⟨?_, Fin.append_right _ _ _⟩, le_rfl, le_rfl, fun b s'' h => ?_⟩
  · rwa [this]
  · rwa [this] at h

/-- Read a cell. -/
theorem Comp.read {R : X → (Fin k → ℕ) → Memory.State → Prop} (size time : X → ℕ) (i : Fin k)
    (h : ∀ x v s, R x v s → v i < s.frontier) :
    Comp R (fun _ v s v' s' => v' = (fun _ : Fin 1 => s.mem (v i)) ∧ s' = s) size time := by
  refine ⟨_, 1, _, (Realizes.toWords (Realizes.read (B := wordOps) (.refl (Fin k → ℕ)) i)).consequence
    (fun _ _ _ _ _ _ => trivial) fun _ _ => le_rfl, ?_⟩
  intro x v s w hx hr hv hw
  exact ⟨⟨h x v s hx, trivial⟩, ⟨rfl, rfl⟩, Nat.le_add_right _ _,
    (by omega : 1 + 0 ≤ 1 * (time x + 1))⟩

/-- Write a cell. -/
theorem Comp.write {R : X → (Fin k → ℕ) → Memory.State → Prop} (size time : X → ℕ) (i j : Fin k)
    (h : ∀ x v s, R x v s → v i < s.frontier) :
    Comp R (fun _ v s (_ : Fin 0 → ℕ) s' => s' = ⟨Function.update s.mem (v i) (v j), s.frontier⟩)
      size time := by
  refine ⟨_, 1, _, (Realizes.toWords (Realizes.write (B := wordOps) (.refl (Fin k → ℕ)) i j)).consequence
    (fun _ _ _ _ _ _ => trivial) fun _ _ => le_rfl, ?_⟩
  intro x v s w hx hr hv hw
  exact ⟨⟨⟨h x v s hx, hv j⟩, trivial⟩, rfl, Nat.le_add_right _ _,
    (by omega : 1 + 0 ≤ 1 * (time x + 1))⟩

/-- Addition is one of the operations of `wordOps`. -/
def addOp : wordOps.Op := ⟨.bin .add, by simp⟩

theorem addOp_eval {r w : ℕ} (d a b : Fin r) (x : Data r) (h : Fits w (x.regs a + x.regs b)) :
    (Op.alu addOp d ![a, b] : Op wordOps r).eval w x = some (x.set d (x.regs a + x.regs b)) :=
  Data.put_of_fits h

/-- Take `v i` new cells, without clearing them. The number `v i` is at most a constant `K`. -/
theorem Comp.alloc {R : X → (Fin k → ℕ) → Memory.State → Prop} (size time : X → ℕ) (i : Fin k)
    (K : ℕ) (h : ∀ x v s, R x v s → v i ≤ K) :
    Comp R (fun _ v s v' s' => v' = (fun _ : Fin 1 => s.frontier) ∧
      s' = ⟨s.mem, s.frontier + v i⟩) size time := by
  have hreal : Realizes wordOps (fun v : Fin k → ℕ => Memory.allocDirty (v i)) (.refl _)
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun _ _ _ => True) (fun _ _ => 0) := by
    refine ⟨0, 1, fun frontier src tmp =>
      .seq (.op (.copy (tmp 0) frontier)) (.op (.alu addOp frontier ![frontier, src i])), ?_⟩
    intro r frontier src tmp hi hd hf hs
    refine ⟨by simp [Code.ReadsWidth, Op.ReadsWidth, addOp, wordOps, Basis.restrict], ?_⟩
    intro w v x hx hin hsafe hv
    have harg : x.regs (src i) = v i := congrFun hin i
    have hfit : Fits w (x.regs frontier + v i) := hv.1
    let a := x.set (tmp 0) (x.regs frontier)
    let y := a.set frontier (x.regs frontier + v i)
    have ha : a.regs frontier = x.regs frontier := Function.update_of_ne (hf 0).symm _ _
    have hai : a.regs (src i) = v i := (Function.update_of_ne (hd i 0) _ _).trans harg
    have hcopy : ExecWithin (B := wordOps) w (.op (.copy (tmp 0) frontier)) x a 1 := ExecWithin.copy
    have hadd : ExecWithin w (.op (.alu addOp frontier ![frontier, src i])) a y 1 := by
      apply ExecWithin.op
      rw [addOp_eval _ _ _ _ (by rw [ha, hai]; exact hfit), ha, hai]
    refine ⟨y, (hcopy.seq hadd).mono (by change 1 + 1 ≤ 1 * (1 + 0 + 1); omega), ?_, ?_, ?_⟩
    · apply Memory.State.ext
      · rfl
      · change (a.set frontier _).regs frontier = x.regs frontier + v i
        simp [Data.set]
    · intro j
      rw [Fin.eq_zero j]
      change y.regs (tmp 0) = x.regs frontier
      simp [y, a, Data.set, Function.update_of_ne (hf 0)]
    · intro j hj htmp
      simp [y, a, Data.set, Function.update_of_ne hj, Function.update_of_ne (htmp 0).symm]
  refine ⟨_, K + 1, _, (Realizes.toWords hreal).consequence
    (fun _ _ _ _ _ _ => trivial) fun _ _ => le_rfl, ?_⟩
  intro x v s w hx hr hv hw
  have hK := h x v s hx
  have h1 := Nat.le_mul_of_pos_right (K + 1) (Nat.succ_pos (time x))
  simp only [Nat.succ_eq_add_one] at h1
  have h2 := hr.2
  refine ⟨⟨?_, trivial⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · change s.frontier + v i < 2 ^ w
    omega
  · change s.frontier + v i ≤ _
    omega
  · change 1 + 0 ≤ _
    omega

/-! ## Numbers computed from registers -/

theorem glue_add {f g bound : (Fin k → ℕ) → ℕ} {P : (Fin k → ℕ) → Prop}
    (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound)
    (hb : ∀ v, P v → f v + g v ≤ bound v) : GlueComputable wordOps (fun v => f v + g v) P bound := by
  obtain ⟨tf, hf⟩ := hf
  obtain ⟨tg, hg⟩ := hg
  exact (GlueComputes.binary hf hg (h := fun v => f v + g v) addOp id
    (by simp [addOp, wordOps, Basis.restrict]) (fun _ _ _ => rfl) hb).computable

/-- Subtraction is one of the operations of `wordOps`. -/
def subOp : wordOps.Op := ⟨.bin .sub, by simp⟩

theorem glue_sub {f g bound : (Fin k → ℕ) → ℕ} {P : (Fin k → ℕ) → Prop}
    (hf : GlueComputable wordOps f P bound) (hg : GlueComputable wordOps g P bound)
    (hb : ∀ v, P v → f v - g v ≤ bound v) : GlueComputable wordOps (fun v => f v - g v) P bound := by
  obtain ⟨tf, hf⟩ := hf
  obtain ⟨tg, hg⟩ := hg
  exact (GlueComputes.binary hf hg (h := fun v => f v - g v) subOp id
    (by simp [subOp, wordOps, Basis.restrict]) (fun _ _ _ => rfl) hb).computable

/-- A constant multiple is a repeated sum. -/
theorem glue_mul {f bound : (Fin k → ℕ) → ℕ} {P : (Fin k → ℕ) → Prop}
    (hf : GlueComputable wordOps f P bound) (c : ℕ) (hb : ∀ v, P v → f v * c ≤ bound v) :
    GlueComputable wordOps (fun v => f v * c) P bound := by
  induction c with
  | zero => exact GlueComputable.const 0 fun _ _ => Nat.zero_le _
  | succ c ih =>
    have h := fun v hv => Nat.mul_succ (f v) c ▸ hb v hv
    refine glue_add (ih fun v hv => (Nat.le_add_right _ _).trans (h v hv)) hf h

end MinCostFlowRandomizedNearLinear
