module

public import CslibFrontier.Computability.WordRAM.Realization.Bind
public import CslibFrontier.Computability.WordRAM.Realization.Glue
public import MinCostFlowRandomizedNearLinear.Program.Basic

/-!
# Putting programs together

`Computes.bind` runs one program after another and keeps the first input. `Computes.weaken` changes the
bounds and the set of inputs.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y Z : Type*}

theorem Extends.trans {s s' s'' : Memory.State} (h : Extends s s') (h' : Extends s' s'') :
    Extends s s'' :=
  ⟨h.frontier_le.trans h'.frontier_le, fun a ha =>
    (h'.mem_eq a (ha.trans_le h.frontier_le)).trans (h.mem_eq a ha)⟩

/-- The answer of a realized program fits in words, since the machine holds it in registers. -/
theorem fits_result {k l : ℕ} {p : (Fin k → ℕ) → Memory.Prog (Fin l → ℕ)}
    {safe : ℕ → (Fin k → ℕ) → Memory.State → Prop} {work : (Fin k → ℕ) → Memory.State → ℕ}
    (h : Realizes wordOps p (.refl _) (.refl _) safe work) {w : ℕ} {v : Fin k → ℕ} {s : Memory.State}
    (hv : ∀ i, Fits w (v i)) (hs : Memory.WellFormed w s) (hsafe : safe w v s)
    (hval : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p v))) (i : Fin l) :
    Fits w ((Memory.spec w).clientResult s (p v) i) := by
  obtain ⟨n, C, emit, he⟩ := h
  let src : Fin k → Fin (k + (l + n + 1) + 1) := fun i => (Fin.castAdd (l + n + 1) i).castSucc
  let tmp : Fin (l + n + 1) → Fin (k + (l + n + 1) + 1) := fun j => (Fin.natAdd k j).castSucc
  let x : Data (k + (l + n + 1) + 1) :=
    ⟨Fin.snoc (Fin.append v fun _ => 0) s.frontier, s.mem⟩
  have hx : x.Bounded w := by
    refine ⟨fun j => ?_, hs.mem_fits⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [x] using hs.frontier_fits
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simpa [x] using hv a
      · have : x.regs (Fin.castSucc (Fin.natAdd k b)) = 0 := by
          change Fin.snoc (α := fun _ => ℕ) _ _ (Fin.castSucc (Fin.natAdd k b)) = 0
          rw [Fin.snoc_castSucc, Fin.append_right]
        rw [this]
        exact fits_zero w
  have hstate : memoryState (Fin.last _) x = s := by
    simp [memoryState, x]
  obtain ⟨-, hrun⟩ := he (Fin.last _) src tmp
    (fun a b hab => by simpa [tmp, Fin.ext_iff] using hab)
    (fun a b hab => by
      have := congrArg Fin.val hab
      simp [src, tmp] at this
      omega)
    (fun j => (Fin.castSucc_lt_last _).ne) (fun j => (Fin.castSucc_lt_last _).ne)
  obtain ⟨y, hy, -, hout, -⟩ := hrun w v x hx (by funext a; simp [x, src])
    (by rw [hstate]; exact hsafe) (by rw [hstate]; exact hval)
  rw [hstate] at hout
  have := (ExecWithin.bounded hy hx).1 (tmp (Fin.castAdd (n + 1) i))
  rwa [hout i] at this

/-- Fewer inputs, and larger bounds up to a constant factor. -/
theorem Computes.weaken {A : Layout X} {B : Layout Y} {F F' : X → Y} {dom dom' : X → Prop}
    {size size' time time' : X → ℕ} (h : Computes A B F dom size time) (K : ℕ)
    (hdom : ∀ x, dom' x → dom x) (hF : ∀ x, dom' x → F' x = F x)
    (hsize : ∀ x, dom' x → size x ≤ K * (size' x + 1))
    (htime : ∀ x, dom' x → time x ≤ K * (time' x + 1)) : Computes A B F' dom' size' time' := by
  obtain ⟨p, C, work, hp, hrun⟩ := h
  have hle : ∀ a b : ℕ, a ≤ K * (b + 1) → C * (a + 1) ≤ C * (K + 1) * (b + 1) := fun a b hab => by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left C ?_
    have : (K + 1) * (b + 1) = K * (b + 1) + (b + 1) := by ring
    omega
  have hroom : ∀ x w s, dom' x → Room (C * (K + 1)) (size' x) (time' x) w s →
      Room C (size x) (time x) w s := fun x w s hx hr =>
    ⟨(hle _ _ (hsize x hx)).trans hr.1, by
      have := hle _ _ (htime x hx)
      have := hr.2
      omega⟩
  refine ⟨p, C * (K + 1), work, hp.consequence (fun w v s _ _ hs => ?_) fun _ _ => le_rfl, ?_⟩
  · obtain ⟨x, hx, hA, hr⟩ := hs
    exact ⟨x, hdom x hx, hA, hroom x w s hx hr⟩
  · intro x v s w hx hA hr hv hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrun x v s w (hdom x hx) hA (hroom x w s hx hr) hv hw
    have := hle _ _ (htime x hx)
    exact ⟨h1, hF x hx ▸ h2, h3, by omega, by omega⟩

/-- **Sequencing.** The second program gets the input and the output of the first one. -/
theorem Computes.bind {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Y} {G : X × Y → Z}
    {dom : X → Prop} {dom' : X × Y → Prop} {size time : X → ℕ} {time' : X × Y → ℕ}
    (hF : Computes A B F dom size time)
    (hG : Computes (A.prod B) C G dom' (fun x => size x.1) time')
    (hdom : ∀ x, dom x → dom' (x, F x)) :
    Computes A C (fun x => G (x, F x)) dom size (fun x => time x + time' (x, F x)) := by
  obtain ⟨p, C₁, work₁, hp, hrun₁⟩ := hF
  obtain ⟨q, C₂, work₂, hq, hrun₂⟩ := hG
  let q' : (Fin A.words → ℕ) × (Fin B.words → ℕ) → Memory.Prog (Fin C.words → ℕ) :=
    fun d => q (Fin.append d.1 d.2)
  have hq' := hq.reindex (fun d : (Fin A.words → ℕ) × (Fin B.words → ℕ) => Fin.append d.1 d.2)
    (appendWords (.refl _) (.refl _)) id (fun _ _ => rfl)
  have hb := Realizes.bind hp hq'
  have hmid : ∀ x v s w, dom x → A.Holds x v s →
      Room (C₁ + C₂ + 1) (size x) (time x + time' (x, F x)) w s → (∀ i, Fits w (v i)) →
      Memory.WellFormed w s →
      let v' := (Memory.spec w).clientResult s (p v)
      let s' := (Memory.spec w).clientState s (p v)
      Room C₁ (size x) (time x) w s ∧ (A.prod B).Holds (x, F x) (Fin.append v v') s' ∧
        Room C₂ (size x) (time' (x, F x)) w s' ∧ (∀ i, Fits w (Fin.append v v' i)) ∧
        Memory.WellFormed w s' := by
    intro x v s w hx hA hr hv hw v' s'
    have hexp : (C₁ + C₂ + 1) * (time x + time' (x, F x) + 1) =
        C₁ * (time x + 1) + C₂ * (time' (x, F x) + 1) + C₁ * time' (x, F x) + C₂ * time x +
          (time x + time' (x, F x) + 1) := by ring
    have hexp' : (C₁ + C₂ + 1) * (size x + 1) =
        C₁ * (size x + 1) + C₂ * (size x + 1) + (size x + 1) := by ring
    have hr₁ : Room C₁ (size x) (time x) w s := ⟨by have := hr.1; omega, by have := hr.2; omega⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := hrun₁ x v s w hx hA hr₁ hv hw
    refine ⟨hr₁, ⟨?_, ?_⟩, ⟨by have := hr.1; omega, ?_⟩, fun i => ?_, ?_⟩
    · simpa using A.mono hA h3
    · simpa using h2
    · have := hr.2
      change s'.frontier + _ < _
      change s'.frontier ≤ _ at h4
      omega
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simpa using hv a
      · simpa using fits_result hp hv hw ⟨x, hx, hA, hr₁⟩ h1 b
    · have := hw.run h1
      rwa [StateTransitionSpec.run_runClient] at this
  refine ⟨fun v => (p v).bind fun a => q' (v, a), C₁ + C₂ + 1, _,
    hb.consequence (fun w v s hv hw hs => ?_) fun _ _ => le_rfl, ?_⟩
  · obtain ⟨x, hx, hA, hr⟩ := hs
    obtain ⟨m1, m2, m3, -, -⟩ := hmid x v s w hx hA hr hv hw
    rw [clientResult_width, clientState_width] at m2
    rw [clientState_width] at m3
    exact ⟨⟨x, hx, hA, m1⟩, ⟨(x, F x), hdom x hx, m2, m3⟩⟩
  · intro x v s w hx hA hr hv hw
    obtain ⟨m1, m2, m3, m4, m5⟩ := hmid x v s w hx hA hr hv hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrun₁ x v s w hx hA m1 hv hw
    obtain ⟨g1, g2, g3, g4, g5⟩ := hrun₂ (x, F x) _ _ w (hdom x hx) m2 m3 m4 m5
    have hres : (Memory.spec w).clientResult s ((p v).bind fun a => q' (v, a)) =
        (Memory.spec w).clientResult ((Memory.spec w).clientState s (p v))
          (q' (v, (Memory.spec w).clientResult s (p v))) := by
      simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
        StateTransitionSpec.runClient_bind]
    have hst : (Memory.spec w).clientState s ((p v).bind fun a => q' (v, a)) =
        (Memory.spec w).clientState ((Memory.spec w).clientState s (p v))
          (q' (v, (Memory.spec w).clientResult s (p v))) := by
      simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
        StateTransitionSpec.runClient_bind]
    rw [hres, hst]
    have hexp : (C₁ + C₂ + 1) * (time x + time' (x, F x) + 1) =
        C₁ * (time x + 1) + C₂ * (time' (x, F x) + 1) + C₁ * time' (x, F x) + C₂ * time x +
          (time x + time' (x, F x) + 1) := by ring
    refine ⟨(validHistory_bind w _ _ s).mpr ⟨h1, g1⟩, g2, h3.trans g3, ?_, ?_⟩
    · refine g4.trans ?_
      change _ ≤ s.frontier + (C₁ + C₂ + 1) * (time x + time' (x, F x) + 1)
      omega
    · rw [memoryCost_bind]
      rw [clientResult_width, clientState_width] at g5
      change _ ≤ (C₁ + C₂ + 1) * (time x + time' (x, F x) + 1)
      refine le_trans (b := (memoryCost (p v) s + work₁ v s) + C₂ * (time' (x, F x) + 1) + 1) ?_
        (by omega)
      refine le_trans (le_of_eq ?_) (Nat.add_le_add_right (Nat.add_le_add_left g5 _) 1)
      simp only [q']
      ring

end MinCostFlowRandomizedNearLinear
