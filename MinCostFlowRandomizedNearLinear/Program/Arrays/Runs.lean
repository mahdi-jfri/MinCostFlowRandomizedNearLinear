module

public import CslibFrontier.Computability.WordRAM.Realization.GlueVector
public import CslibFrontier.Computability.WordRAM.Realization.Primitive
public import CslibFrontier.Computability.WordRAM.Realization.Branch
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import MinCostFlowRandomizedNearLinear.Program.Compose

/-!
# Programs with a precondition and a postcondition

Helpers for the proofs of `Program/Arrays.lean`. `Runs P Q` says that some program of the word RAM
goes from every state with `P` to a state with `Q`. The rules below put such programs together. The
statements about `Updates` are special cases, and their proofs only have to compare conditions.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.ArrayRuns

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

/-- A condition on the word size, the input registers and the memory. -/
abbrev Pre (k : ℕ) := ℕ → (Fin k → ℕ) → Memory.State → Prop

/-- A condition on the word size, the input registers, the first state, the output registers, the last
state and the cost. -/
abbrev Post (k l : ℕ) :=
  ℕ → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → ℕ → Prop

/-- One program goes from `P` to `Q`. The cost counts memory operations and local work. -/
def Runs {k l : ℕ} (P : Pre k) (Q : Post k l) : Prop :=
  ∃ (p : (Fin k → ℕ) → Memory.Prog (Fin l → ℕ)) (work : (Fin k → ℕ) → Memory.State → ℕ),
    Realizes wordOps p (.refl _) (.refl _) P work ∧
    ∀ w v s, P w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p v)) ∧
      Q w v s ((Memory.spec 0).clientResult s (p v)) ((Memory.spec 0).clientState s (p v))
        (memoryCost (p v) s + work v s)

variable {k l m : ℕ}

/-- A stronger precondition and a weaker postcondition. The results fit in words. -/
theorem Runs.conseq {P P' : Pre k} {Q Q' : Post k l} (h : Runs P Q)
    (hP : ∀ w v s, P' w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s → P w v s)
    (hQ : ∀ w v s, P' w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s → ∀ r s' c,
      Q w v s r s' c → (∀ i, Fits w (r i)) → Memory.WellFormed w s' → Q' w v s r s' c) :
    Runs P' Q' := by
  obtain ⟨p, work, hp, hrun⟩ := h
  refine ⟨p, work, hp.consequence (fun w v s hv hs h => hP w v s h hv hs) fun _ _ => le_rfl, ?_⟩
  intro w v s h hv hs
  have h' := hP w v s h hv hs
  obtain ⟨h1, h2⟩ := hrun w v s h' hv hs
  refine ⟨h1, hQ w v s h hv hs _ _ _ h2 (fun i => ?_) (wellFormed_clientState hs h1)⟩
  have := fits_result hp hv hs h' h1 i
  rwa [clientResult_width] at this

/-- The input registers are a rearrangement of the given ones. -/
theorem Runs.reindex {P : Pre k} {Q : Post k l} (h : Runs P Q) (ix : Fin k → Fin m) :
    Runs (fun w v s => P w (v ∘ ix) s) (fun w v s r s' c => Q w (v ∘ ix) s r s' c) := by
  obtain ⟨p, work, hp, hrun⟩ := h
  exact ⟨fun v => p (v ∘ ix), fun v => work (v ∘ ix),
    hp.reindex (fun v : Fin m → ℕ => v ∘ ix) (.refl _) ix (fun _ _ => rfl),
    fun w v s h hv hs => hrun w (v ∘ ix) s h (fun i => hv (ix i)) hs⟩

/-- One program after another. The second one gets the input and the result of the first one. -/
theorem Runs.bind {P P' : Pre k} {Q : Post k l} {P₂ : Pre (k + l)} {Q₂ : Post (k + l) m}
    {Q' : Post k m} (h₁ : Runs P Q) (h₂ : Runs P₂ Q₂)
    (h : ∀ w v s, P' w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s → P w v s ∧
      ∀ r s₁ c, Q w v s r s₁ c → (∀ i, Fits w (r i)) → Memory.WellFormed w s₁ →
        P₂ w (Fin.append v r) s₁ ∧
        ∀ r' s₂ c', Q₂ w (Fin.append v r) s₁ r' s₂ c' → Q' w v s r' s₂ (c + c' + 1)) :
    Runs P' Q' := by
  obtain ⟨p, work₁, hp, hrun₁⟩ := h₁
  obtain ⟨q, work₂, hq, hrun₂⟩ := h₂
  let q' : (Fin k → ℕ) × (Fin l → ℕ) → Memory.Prog (Fin m → ℕ) := fun d => q (Fin.append d.1 d.2)
  have hq' := hq.reindex (fun d : (Fin k → ℕ) × (Fin l → ℕ) => Fin.append d.1 d.2)
    (appendWords (.refl _) (.refl _)) id (fun _ _ => rfl)
  have hb := Realizes.bind hp hq'
  have hmid : ∀ w v s, P' w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s →
      let r := (Memory.spec 0).clientResult s (p v)
      let s₁ := (Memory.spec 0).clientState s (p v)
      P w v s ∧ (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p v)) ∧
        P₂ w (Fin.append v r) s₁ ∧ (∀ i, Fits w (Fin.append v r i)) ∧ Memory.WellFormed w s₁ ∧
        ∀ r' s₂ c', Q₂ w (Fin.append v r) s₁ r' s₂ c' →
          Q' w v s r' s₂ (memoryCost (p v) s + work₁ v s + c' + 1) := by
    intro w v s hP hv hs r s₁
    obtain ⟨a1, a2⟩ := h w v s hP hv hs
    obtain ⟨b1, b2⟩ := hrun₁ w v s a1 hv hs
    have hr : ∀ i, Fits w (r i) := fun i => by
      have := fits_result hp hv hs a1 b1 i
      rwa [clientResult_width] at this
    have hs₁ : Memory.WellFormed w s₁ := wellFormed_clientState hs b1
    obtain ⟨c1, c2⟩ := a2 _ _ _ b2 hr hs₁
    refine ⟨a1, b1, c1, fun i => ?_, hs₁, c2⟩
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa using hv a
    · simpa using hr b
  refine ⟨fun v => (p v).bind fun a => q' (v, a), _,
    hb.consequence (fun w v s hv hs hP => ?_) fun _ _ => le_rfl, ?_⟩
  · obtain ⟨a1, -, a3, -⟩ := hmid w v s hP hv hs
    exact ⟨a1, a3⟩
  · intro w v s hP hv hs
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hmid w v s hP hv hs
    obtain ⟨b1, b2⟩ := hrun₂ w _ _ a3 a4 a5
    refine ⟨(validHistory_bind w _ _ s).mpr ⟨a2, ?_⟩, ?_⟩
    · rw [clientResult_width, clientState_width]
      exact b1
    · have := a6 _ _ _ b2
      have hres : (Memory.spec 0).clientResult s ((p v).bind fun a => q' (v, a)) =
          (Memory.spec 0).clientResult ((Memory.spec 0).clientState s (p v))
            (q' (v, (Memory.spec 0).clientResult s (p v))) := by
        simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
          StateTransitionSpec.runClient_bind]
      have hst : (Memory.spec 0).clientState s ((p v).bind fun a => q' (v, a)) =
          (Memory.spec 0).clientState ((Memory.spec 0).clientState s (p v))
            (q' (v, (Memory.spec 0).clientResult s (p v))) := by
        simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
          StateTransitionSpec.runClient_bind]
      rw [hres, hst, memoryCost_bind]
      refine Eq.subst (motive := fun c => Q' w v s _ _ c) ?_ this
      simp only [q']
      ring

/-- A branch on a comparison of two registers. -/
theorem Runs.ite (c : Cond k) {P₁ P₂ P' : Pre k} {Q₁ Q₂ Q' : Post k l}
    (h₁ : Runs P₁ Q₁) (h₂ : Runs P₂ Q₂)
    (ht : ∀ w v s, P' w v s → test c v → (∀ i, Fits w (v i)) → Memory.WellFormed w s → P₁ w v s ∧
      ∀ r s' c', Q₁ w v s r s' c' → Q' w v s r s' (c' + 2))
    (hf : ∀ w v s, P' w v s → ¬test c v → (∀ i, Fits w (v i)) → Memory.WellFormed w s → P₂ w v s ∧
      ∀ r s' c', Q₂ w v s r s' c' → Q' w v s r s' (c' + 2)) :
    Runs P' Q' := by
  obtain ⟨p, work₁, hp, hrun₁⟩ := h₁
  obtain ⟨q, work₂, hq, hrun₂⟩ := h₂
  refine ⟨_, _, (Realizes.branch c hp hq).consequence (fun w v s hv hs hP => ?_)
    fun _ _ => le_rfl, ?_⟩
  · by_cases h : test c v
    · simpa [h] using (ht w v s hP h hv hs).1
    · simpa [h] using (hf w v s hP h hv hs).1
  · intro w v s hP hv hs
    by_cases h : test c v
    · obtain ⟨a1, a2⟩ := ht w v s hP h hv hs
      obtain ⟨b1, b2⟩ := hrun₁ w v s a1 hv hs
      simp only [Function.Embedding.refl_apply, h, ite_true]
      exact ⟨b1, by simpa only [Nat.add_assoc] using a2 _ _ _ b2⟩
    · obtain ⟨a1, a2⟩ := hf w v s hP h hv hs
      obtain ⟨b1, b2⟩ := hrun₂ w v s a1 hv hs
      simp only [Function.Embedding.refl_apply, h, ite_false]
      exact ⟨b1, by simpa only [Nat.add_assoc] using a2 _ _ _ b2⟩

/-- Every output register is a copy of an input register or a constant. -/
theorem Runs.words (g : Fin l → Fin k ⊕ ℕ) :
    Runs (fun w _ _ => ∀ i z, g i = .inr z → Fits w z)
      (fun _ v s r s' c => r = (fun i => (g i).elim v id) ∧ s' = s ∧ c ≤ 2 * l) := by
  have hc : ∀ i, GlueComputes wordOps (fun _ : Fin k → ℕ => True) (fun v => (g i).elim v id)
      (fun v => (g i).elim v id) 1 := fun i => by
    rcases g i with j | z
    · exact GlueComputes.proj j fun _ _ => le_rfl
    · exact GlueComputes.const z fun _ _ => le_rfl
  have h := Realizes.glueVector (B := wordOps) (.refl (Fin k → ℕ)) (.refl (Fin l → ℕ))
    (fun v i => (g i).elim v id) (fun i v => (g i).elim v id) (fun i v => (g i).elim v id)
    (fun _ => 1) (fun _ _ => rfl) hc
  refine ⟨_, _, h.consequence (fun w v s hv hs hP => ⟨trivial, fun i => ?_⟩) fun _ _ => le_rfl,
    fun w v s _ _ _ => ⟨trivial, rfl, rfl, ?_⟩⟩
  · rcases hg : g i with j | z
    · simpa [hg] using hv j
    · simpa [hg] using hP i z hg
  · simp
    omega

/-- The sum of two registers. -/
theorem Runs.add (i j : Fin k) :
    Runs (l := 1) (fun w v _ => Fits w (v i + v j))
      (fun _ v s r s' c => r 0 = v i + v j ∧ s' = s ∧ c ≤ 5) := by
  have ha : GlueComputes wordOps (fun _ : Fin k → ℕ => True) (fun v => v i)
      (fun v => v i + v j) _ := GlueComputes.proj i (fun _ _ => Nat.le_add_right _ _)
  have hb : GlueComputes wordOps (fun _ : Fin k → ℕ => True) (fun v => v j)
      (fun v => v i + v j) _ := GlueComputes.proj j (fun _ _ => Nat.le_add_left _ _)
  have h := GlueComputes.binary ha hb (h := fun v => v i + v j)
    (⟨.bin .add, by simp⟩ : wordOps.Op) id (by simp [wordOps, Basis.restrict]) (fun _ _ _ => rfl)
    fun v _ => le_rfl
  have hg := Realizes.glueVector (B := wordOps) (.refl (Fin k → ℕ)) (.refl (Fin 1 → ℕ))
    (fun v _ => v i + v j) (fun _ v => v i + v j) (fun _ v => v i + v j)
    (fun _ => _) (fun _ _ => rfl) fun _ => h
  refine ⟨_, _, hg.consequence (fun w v s hv hs hP => ⟨trivial, fun _ => hP⟩) fun _ _ => le_rfl,
    fun w v s _ _ _ => ⟨trivial, rfl, rfl, ?_⟩⟩
  simp

/-- One word as a vector of length one. -/
abbrev oneWord : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

/-- Turn a program with a one word result into one whose result is a vector. -/
theorem realizes_vector {α : Type} {p : (Fin k → ℕ) → Memory.Prog α} {out : α ↪ (Fin l → ℕ)}
    {safe : Pre k} {work : (Fin k → ℕ) → Memory.State → ℕ}
    (h : Realizes wordOps p (.refl _) out safe work) :
    Realizes wordOps (fun v => (p v).bind fun a => pure (out a)) (.refl _) (.refl _) safe work := by
  have hres : ∀ v s, (Memory.spec 0).clientResult s ((p v).bind fun a => pure (out a)) =
      out ((Memory.spec 0).clientResult s (p v)) := fun v s => by
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.runClient_bind,
      StateTransitionSpec.runClient_pure']
  have hst : ∀ v s, (Memory.spec 0).clientState s ((p v).bind fun a => pure (out a)) =
      (Memory.spec 0).clientState s (p v) := fun v s => by
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.runClient_bind,
      StateTransitionSpec.runClient_pure']
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, emit, fun frontier src tmp hi hd hf hs => ?_⟩
  obtain ⟨h1, h2⟩ := he frontier src tmp hi hd hf hs
  refine ⟨h1, fun w v x hx hin hsafe hv => ?_⟩
  obtain ⟨y, y1, y2, y3, y4⟩ := h2 w v x hx hin hsafe ((validHistory_bind w _ _ _).mp hv).1
  refine ⟨y, ?_, ?_, ?_, y4⟩
  · rw [memoryCost_bind, memoryCost_pure, Nat.add_zero]
    exact y1
  · refine y2.trans ?_
    rw [clientState_width]
    exact (hst v _).symm.trans (clientState_width w _ _).symm
  · intro i
    refine (y3 i).trans ?_
    rw [clientResult_width]
    exact congrFun ((hres v _).symm.trans (clientResult_width w _ _).symm) i

/-- Read the cell whose address is in register `i`. -/
theorem Runs.read (i : Fin k) :
    Runs (l := 1) (fun _ v s => v i < s.frontier)
      (fun _ v s r s' c => r 0 = s.mem (v i) ∧ s' = s ∧ c ≤ 1) :=
  ⟨_, _, (realizes_vector (Realizes.read (B := wordOps) (.refl _) i)).consequence
    (fun _ _ _ _ _ _ => trivial) fun _ _ => le_rfl,
    fun _ _ _ h _ _ => ⟨⟨h, trivial⟩, rfl, rfl, le_rfl⟩⟩

/-- Write register `j` to the cell whose address is in register `i`. -/
theorem Runs.write (i j : Fin k) :
    Runs (l := 0) (fun _ v s => v i < s.frontier)
      (fun _ v s _ s' c => s' = ⟨Function.update s.mem (v i) (v j), s.frontier⟩ ∧ c ≤ 1) :=
  ⟨_, _, (realizes_vector (Realizes.write (B := wordOps) (.refl _) i j)).consequence
    (fun _ _ _ _ _ _ => trivial) fun _ _ => le_rfl,
    fun _ _ _ h hv _ => ⟨⟨⟨h, hv j⟩, trivial⟩, rfl, le_rfl⟩⟩

/-- The addition of `wordOps` as an instruction. -/
def addOp {r : ℕ} (d a b : Fin r) : Op wordOps r :=
  .alu (⟨.bin .add, by simp⟩ : wordOps.Op) d (show Fin 2 → Fin r from ![a, b])

theorem addOp_eval {r w : ℕ} (d a b : Fin r) (x : Data r) (h : Fits w (x.regs a + x.regs b)) :
    (addOp d a b).eval w x = some (x.set d (x.regs a + x.regs b)) := by
  change (x.put w d (x.regs a + x.regs b)) = _
  exact Data.put_of_fits h

/-- Raise the frontier by the number in register `i`, and return the old frontier. The machine copies
the frontier and adds the number to it. -/
theorem realizes_allocDirty (i : Fin k) :
    Realizes wordOps (fun v => Memory.allocDirty (v i)) (.refl _) oneWord
      (fun _ _ _ => True) (fun _ _ => 0) := by
  refine ⟨0, 1, fun frontier src tmp =>
    .seq (.op (.copy (tmp 0) frontier)) (.op (addOp frontier frontier (src i))), ?_⟩
  intro r frontier src tmp hi hd hf hs
  refine ⟨by simp [Code.ReadsWidth, Op.ReadsWidth, addOp, wordOps, Basis.restrict], ?_⟩
  intro w v x hx hin _ hv
  have harg : x.regs (src i) = v i := congrFun hin i
  have hfit : Fits w (x.regs frontier + v i) := hv.1
  have hne : frontier ≠ tmp 0 := (hf 0).symm
  let a := x.set (tmp 0) (x.regs frontier)
  have ha : a.regs frontier = x.regs frontier := by simp [a, Data.set, hne]
  have hai : a.regs (src i) = v i := by simp [a, Data.set, hd i 0, harg]
  have hadd : (addOp frontier frontier (src i)).eval w a =
      some (a.set frontier (x.regs frontier + v i)) := by
    rw [addOp_eval _ _ _ _ (by rwa [ha, hai]), ha, hai]
  refine ⟨_, ((ExecWithin.copy).seq (ExecWithin.op hadd)).mono ?_, ?_, ?_, ?_⟩
  · change 1 + 1 ≤ 1 * (1 + 0 + 1)
    omega
  · refine Memory.State.ext rfl ?_
    change (a.set frontier _).regs frontier = x.regs frontier + v i
    simp [Data.set]
  · intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    change (a.set frontier _).regs (tmp 0) = x.regs frontier
    simp [a, Data.set, hf 0]
  · intro j hj ht
    simp [a, Data.set, hj, (ht 0).symm]

/-- Take as many new cells as register `i` says. The result is the address of the first one. -/
theorem Runs.alloc (i : Fin k) :
    Runs (l := 1) (fun w v s => Fits w (s.frontier + v i))
      (fun _ v s r s' c => r 0 = s.frontier ∧ s' = ⟨s.mem, s.frontier + v i⟩ ∧ c ≤ 1) :=
  ⟨_, _, (realizes_vector (realizes_allocDirty i)).consequence
    (fun _ _ _ _ _ _ => trivial) fun _ _ => le_rfl,
    fun _ _ _ h _ _ => ⟨⟨h, trivial⟩, rfl, rfl, le_rfl⟩⟩

end MinCostFlowRandomizedNearLinear.ArrayRuns
