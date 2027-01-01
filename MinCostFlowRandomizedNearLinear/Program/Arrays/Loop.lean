module

public import CslibFrontier.Computability.WordRAM.RegisterCopy
public import MinCostFlowRandomizedNearLinear.Program.Arrays.Runs

/-!
# Loops whose number of passes depends on the memory

The loop rule of the library needs a bound on the number of passes that is a function of the input
registers. The number of passes of our loops also depends on the arrays in memory. So this file proves a
loop rule of its own.

The machine code is the usual one: test a condition on registers, run the body, copy its result over the
old state. The rule has to name one program `Memory.Prog`, that is, one tree of memory operations without
infinite paths, with the same effect. `loopProg` is such a program. It first asks for the frontier `F` and
makes at most `F` passes. If the loop is still running, then it has made `F` passes, so there is time to
read all cells below the frontier. After that everything about the rest of the loop is known, and a bound
on the number of passes can be chosen.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.ArrayRuns

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {k l m : ℕ}

/-- The registers `v`, with the new state `r` at the positions that `sel` names. -/
def upd (sel : Fin m → Option (Fin l)) (v : Fin m → ℕ) (r : Fin l → ℕ) : Fin m → ℕ :=
  fun i => (sel i).elim (v i) r

/-- A finished run of a loop at word size `w`, with its number of passes and its cost. `J` holds before
every test. -/
inductive LoopRun (cond : Cond m) (sel : Fin m → Option (Fin l))
    (body : (Fin m → ℕ) → Memory.Prog (Fin l → ℕ)) (work : (Fin m → ℕ) → Memory.State → ℕ)
    (J : (Fin m → ℕ) → Memory.State → Prop) (w : ℕ) :
    (Fin m → ℕ) → Memory.State → (Fin m → ℕ) → Memory.State → ℕ → ℕ → Prop
  /-- The condition is false, so the loop stops. -/
  | stop {v s} : J v s → ¬test cond v → LoopRun cond sel body work J w v s v s 0 0
  /-- One pass, and the rest of the loop. -/
  | step {v s v₂ s₂ n T} : J v s → test cond v →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (body v)) →
      LoopRun cond sel body work J w (upd sel v ((Memory.spec 0).clientResult s (body v)))
        ((Memory.spec 0).clientState s (body v)) v₂ s₂ n T →
      LoopRun cond sel body work J w v s v₂ s₂ (n + 1) (memoryCost (body v) s + work v s + 1 + T)

/-! ## The machine code -/

/-- The registers for the state of the loop. -/
def stateSlot {n : ℕ} (i : Fin l) : Fin (l + (l + n + 1) + 1) := ⟨i.val, by omega⟩

/-- The registers for the result and the scratch space of the body. -/
def bodySlot {n : ℕ} (i : Fin (l + n + 1)) : Fin (l + (l + n + 1) + 1) := ⟨l + i.val, by omega⟩

/-- Where the body finds its input: the state in the registers of the state, and the rest in the input
registers of the loop. -/
def loopSrc {r n : ℕ} (sel : Fin m → Option (Fin l)) (src : Fin m → Fin r)
    (tmp : Fin (l + (l + n + 1) + 1) → Fin r) (i : Fin m) : Fin r :=
  (sel i).elim (src i) fun j => tmp (stateSlot j)

/-- Copy the state, then test, run the body and copy its result, until the test fails. -/
def loopEmit {n : ℕ} (cond : Cond m) (sel : Fin m → Option (Fin l)) (st : Fin l → Fin m)
    (emit : ∀ {r : ℕ}, Fin r → (Fin m → Fin r) → (Fin (l + n + 1) → Fin r) → Code wordOps r)
    {r : ℕ} (frontier : Fin r) (src : Fin m → Fin r) (tmp : Fin (l + (l + n + 1) + 1) → Fin r) :
    Code wordOps r :=
  .seq (copyBank (src ∘ st) (tmp ∘ stateSlot) (tmp (Fin.last _)))
    (.loop (cond.rename (loopSrc sel src tmp))
      (.seq (emit frontier (loopSrc sel src tmp) (tmp ∘ bodySlot))
        (copyBank (fun i : Fin l => tmp (bodySlot (Fin.castAdd (n + 1) i))) (tmp ∘ stateSlot)
          (tmp (Fin.last _)))))

/-- The machine's data `y` at a test of the loop that started from `x`. -/
structure LoopInv {r n : ℕ} (sel : Fin m → Option (Fin l)) (frontier : Fin r) (src : Fin m → Fin r)
    (tmp : Fin (l + (l + n + 1) + 1) → Fin r) (w : ℕ) (x : Data r) (v : Fin m → ℕ)
    (s : Memory.State) (y : Data r) : Prop where
  /-- All registers and cells hold words. -/
  bounded : y.Bounded w
  /-- The memory and the frontier are those of `s`. -/
  memory : memoryState frontier y = s
  /-- The body finds the registers `v`. -/
  regs : y.regs ∘ loopSrc sel src tmp = v
  /-- The other registers are as before the loop. -/
  frame : ∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → y.regs i = x.regs i

/-- The machine code runs a loop, for every program `p` with the effect of the loop. -/
theorem realizes_loop (cond : Cond m) {sel : Fin m → Option (Fin l)} {st : Fin l → Fin m}
    (hst : ∀ i j, sel i = some j → st j = i) (hsel : ∀ j, sel (st j) = some j)
    {body : (Fin m → ℕ) → Memory.Prog (Fin l → ℕ)} {safe : Pre m}
    {work : (Fin m → ℕ) → Memory.State → ℕ}
    (h : Realizes wordOps body (.refl _) (.refl _) safe work)
    {p : (Fin m → ℕ) → Memory.Prog (Fin l → ℕ)} {safe' : Pre m}
    {work' : (Fin m → ℕ) → Memory.State → ℕ} {J : ℕ → (Fin m → ℕ) → Memory.State → Prop}
    (hJ : ∀ w v s, J w v s → test cond v → safe w v s)
    (hp : ∀ w v s, (∀ i, Fits w (v i)) → Memory.WellFormed w s → safe' w v s →
      ∃ v₂ s₂ n T, LoopRun cond sel body work (J w) w v s v₂ s₂ n T ∧
        (Memory.spec 0).clientResult s (p v) = v₂ ∘ st ∧ (Memory.spec 0).clientState s (p v) = s₂ ∧
        T ≤ memoryCost (p v) s + work' v s) :
    Realizes wordOps p (.refl _) (.refl _) safe' work' := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨l + n + 1, C + 2 * l + 4, loopEmit cond sel st emit, ?_⟩
  intro r frontier src tmp hi hd hf hs
  have hsi : Function.Injective (tmp ∘ stateSlot (n := n) (l := l)) := fun a b hab => by
    have := congrArg Fin.val (hi hab)
    exact Fin.ext this
  have hbi : Function.Injective (tmp ∘ bodySlot (n := n) (l := l)) := fun a b hab => by
    have := congrArg Fin.val (hi hab)
    simp only [bodySlot] at this
    exact Fin.ext (by omega)
  have hsb : ∀ (i : Fin l) (j : Fin (l + n + 1)), tmp (stateSlot i) ≠ tmp (bodySlot j) :=
    fun i j hij => by
      have := congrArg Fin.val (hi hij)
      simp only [bodySlot, stateSlot] at this
      omega
  have hsrcb : ∀ i j, loopSrc sel src tmp i ≠ (tmp ∘ bodySlot) j := fun i j => by
    unfold loopSrc
    cases sel i with
    | none => exact hd _ _
    | some a => exact hsb _ _
  have hsrcf : ∀ i, loopSrc sel src tmp i ≠ frontier := fun i => by
    unfold loopSrc
    cases sel i with
    | none => exact hs _
    | some a => exact hf _
  obtain ⟨hnw, hrun⟩ := he frontier (loopSrc sel src tmp) (tmp ∘ bodySlot) hbi hsrcb
    (fun _ => hf _) hsrcf
  refine ⟨by simpa [loopEmit, Code.ReadsWidth, copyBank_not_readsWidth] using hnw, ?_⟩
  intro w v x hx hin hsafe hv
  have aux : ∀ v s v₂ s₂ N T, LoopRun cond sel body work (J w) w v s v₂ s₂ N T →
      ∀ y, LoopInv sel frontier src tmp w x v s y →
      ∃ z, ExecWithin w (.loop (cond.rename (loopSrc sel src tmp))
        (.seq (emit frontier (loopSrc sel src tmp) (tmp ∘ bodySlot))
          (copyBank (fun i : Fin l => tmp (bodySlot (Fin.castAdd (n + 1) i))) (tmp ∘ stateSlot)
            (tmp (Fin.last _))))) y z ((C + l + 3) * T + 2) ∧
        LoopInv sel frontier src tmp w x v₂ s₂ z := by
    intro v s v₂ s₂ N T hL
    induction hL with
    | stop _ hc =>
      intro y hy
      exact ⟨y, (ExecWithin.loop_exit ((test_rename cond _ y _ hy.regs).not.mpr hc)).mono (by omega),
        hy⟩
    | @step v s v₂ s₂ N T hj hc hvalid _ ih =>
      intro y hy
      obtain ⟨u, hu, hum, huo, huf⟩ := hrun w v y hy.bounded hy.regs
        (by rw [hy.memory]; exact hJ w v s hj hc) (by rw [hy.memory]; exact hvalid)
      rw [hy.memory] at hu hum huo
      rw [clientState_width] at hum
      rw [clientResult_width] at huo
      obtain ⟨z, hz, hzm, hzs, hzf⟩ := copyBank_exec (B := wordOps)
        (fun i : Fin l => tmp (bodySlot (Fin.castAdd (n + 1) i))) (tmp ∘ stateSlot)
        (tmp (Fin.last _)) hsi (fun i j => (hsb j _).symm) w u
      have hexec := hu.seq hz
      have hinv : LoopInv sel frontier src tmp w x
          (upd sel v ((Memory.spec 0).clientResult s (body v)))
          ((Memory.spec 0).clientState s (body v)) z := by
        refine ⟨hexec.bounded hy.bounded, ?_, ?_, ?_⟩
        · exact (Memory.State.ext hzm (hzf frontier fun _ => hf _) :
            memoryState frontier z = memoryState frontier u).trans hum
        · funext i
          have hyi := congrFun hy.regs i
          simp only [Function.comp_apply, loopSrc, upd] at hyi ⊢
          cases hsi : sel i with
          | none =>
            rw [hsi] at hyi
            simp only [Option.elim_none] at hyi ⊢
            rw [hzf _ fun _ => (hd _ _).symm, huf _ (hs _) fun _ => (hd _ _).symm, hyi]
          | some j =>
            simp only [Option.elim_some]
            exact (hzs j).trans (huo j)
        · intro i hif ht
          rw [hzf _ fun _ => ht _, huf _ hif fun _ => ht _]
          exact hy.frame i hif ht
      obtain ⟨z', hz', hI⟩ := ih z hinv
      refine ⟨z', (ExecWithin.loop_iter ((test_rename cond _ y _ hy.regs).mpr hc) hexec hz').mono ?_,
        hI⟩
      have e : (C + l + 3) * (memoryCost (body v) s + work v s + 1 + T) =
        C * (memoryCost (body v) s + work v s + 1) +
          (l + 3) * (memoryCost (body v) s + work v s) + (l + 3) + (C + l + 3) * T := by ring
      rw [e]
      omega
  obtain ⟨a, ha, ham, has, haf⟩ := copyBank_exec (B := wordOps) (src ∘ st)
    (tmp ∘ stateSlot (n := n)) (tmp (Fin.last _)) hsi (fun _ _ => hd _ _) w x
  have hfits : ∀ i, Fits w (v i) := fun i => by
    have := hx.1 (src i)
    rwa [show x.regs (src i) = v i from congrFun hin i] at this
  obtain ⟨v₂, s₂, N, T, hL, h1, h2, h3⟩ := hp w v _ hfits (wellFormed_memoryState hx) hsafe
  have hinv : LoopInv sel frontier src tmp w x v (memoryState frontier x) a := by
    refine ⟨ha.bounded hx, ?_, ?_, ?_⟩
    · exact Memory.State.ext ham (haf frontier fun _ => hf _)
    · funext i
      have hii : x.regs (src i) = v i := congrFun hin i
      simp only [Function.comp_apply, loopSrc]
      cases hsi : sel i with
      | none =>
        simp only [Option.elim_none]
        rw [haf _ fun _ => (hd _ _).symm, hii]
      | some j =>
        simp only [Option.elim_some]
        refine (has j).trans ?_
        rw [Function.comp_apply, hst i j hsi, hii]
    · exact fun i _ ht => haf i fun _ => ht _
  obtain ⟨z, hz, hI⟩ := aux _ _ _ _ _ _ hL a hinv
  refine ⟨z, (ha.seq hz).mono ?_, ?_, ?_, hI.frame⟩
  · have := Nat.mul_le_mul_left (C + l + 3) h3
    have e : (C + 2 * l + 4) * (memoryCost (p v) (memoryState frontier x) +
        work' v (memoryState frontier x) + 1) =
      (C + l + 3) * (memoryCost (p v) (memoryState frontier x) +
        work' v (memoryState frontier x)) + (C + l + 3) +
        (l + 1) * (memoryCost (p v) (memoryState frontier x) +
        work' v (memoryState frontier x)) + (l + 1) := by ring
    rw [e]
    omega
  · rw [clientState_width, h2]
    exact hI.memory
  · intro i
    rw [clientResult_width, h1]
    have := congrFun hI.regs (st i)
    simp only [Function.comp_apply, loopSrc, hsel, Option.elim_some] at this
    exact this

/-! ## A program with the same effect -/

/-- The program `p`, started in `s`, is valid, returns `a` in the state `s'`, and costs at most `c`. -/
structure Does {α : Type} (w : ℕ) (s : Memory.State) (p : Memory.Prog α) (a : α)
    (s' : Memory.State) (c : ℕ) : Prop where
  /-- All operations are allowed. -/
  valid : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)
  /-- The result. -/
  result : (Memory.spec 0).clientResult s p = a
  /-- The last state. -/
  state : (Memory.spec 0).clientState s p = s'
  /-- The cost. -/
  cost : memoryCost p s ≤ c

theorem Does.pure {α : Type} (w : ℕ) (s : Memory.State) (a : α) :
    Does w s (Pure.pure a : Memory.Prog α) a s 0 :=
  ⟨trivial, rfl, rfl, le_rfl⟩

theorem Does.bind {α β : Type} {w : ℕ} {s s₁ s₂ : Memory.State} {p : Memory.Prog α}
    {q : α → Memory.Prog β} {a : α} {b : β} {c₁ c₂ : ℕ} (h₁ : Does w s p a s₁ c₁)
    (h₂ : Does w s₁ (q a) b s₂ c₂) : Does w s (p.bind q) b s₂ (c₁ + c₂) := by
  obtain ⟨v1, r1, t1, k1⟩ := h₁
  obtain ⟨v2, r2, t2, k2⟩ := h₂
  refine ⟨(validHistory_bind w _ _ s).mpr ⟨v1, ?_⟩, ?_, ?_, ?_⟩
  · rwa [clientResult_width, clientState_width, r1, t1]
  · simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient_bind] at *
    rw [r1, t1, r2]
  · simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient_bind] at *
    rw [r1, t1, t2]
  · rw [memoryCost_bind, r1, t1]
    omega

theorem Does.mono {α : Type} {w : ℕ} {s s' : Memory.State} {p : Memory.Prog α} {a : α} {c c' : ℕ}
    (h : Does w s p a s' c) (hc : c ≤ c') : Does w s p a s' c' :=
  ⟨h.valid, h.result, h.state, h.cost.trans hc⟩

/-- Ask for the frontier. -/
theorem does_frontier {w : ℕ} {s : Memory.State} (hs : Memory.WellFormed w s) :
    Does w s (Memory.allocDirty 0) s.frontier s 1 :=
  ⟨⟨hs.frontier_fits, trivial⟩, rfl, rfl, le_rfl⟩

/-- Read the cells `0, …, n - 1`. -/
def readAll : ℕ → Memory.Prog (ℕ → ℕ)
  | 0 => pure fun _ => 0
  | n + 1 => (readAll n).bind fun f => (Memory.read n).bind fun x => pure (Function.update f n x)

theorem does_readAll (w : ℕ) (s : Memory.State) (n : ℕ) (hn : n ≤ s.frontier) :
    Does w s (readAll n) (fun a => if a < n then s.mem a else 0) s n := by
  induction n with
  | zero => simpa [readAll] using Does.pure w s fun _ => 0
  | succ n ih =>
    have h1 : Does w s (Memory.read n) (s.mem n) s 1 := ⟨⟨hn, trivial⟩, rfl, rfl, le_rfl⟩
    have h := (ih (by omega)).bind (q := fun f => (Memory.read n).bind fun x =>
      pure (Function.update f n x)) (h1.bind (Does.pure w s _))
    have e : (fun a => if a < n + 1 then s.mem a else 0) =
        Function.update (fun a => if a < n then s.mem a else 0) n (s.mem n) := by
      funext a
      by_cases ha : a = n
      · subst ha
        simp
      · have : a < n + 1 ↔ a < n := by omega
        simp [Function.update_of_ne ha, this]
    rw [e]
    exact h

/-- At most `N` passes of the loop. -/
def passes (cond : Cond m) (sel : Fin m → Option (Fin l))
    (body : (Fin m → ℕ) → Memory.Prog (Fin l → ℕ)) : ℕ → (Fin m → ℕ) → Memory.Prog (Fin m → ℕ)
  | 0, v => pure v
  | N + 1, v => if test cond v then (body v).bind fun r => passes cond sel body N (upd sel v r)
      else pure v

section Runs

variable {cond : Cond m} {sel : Fin m → Option (Fin l)}
  {body : (Fin m → ℕ) → Memory.Prog (Fin l → ℕ)} {work : (Fin m → ℕ) → Memory.State → ℕ}
  {J : (Fin m → ℕ) → Memory.State → Prop} {w : ℕ}

theorem LoopRun.start {v v₂ : Fin m → ℕ} {s s₂ : Memory.State} {n T : ℕ}
    (h : LoopRun cond sel body work J w v s v₂ s₂ n T) : J v s := by
  cases h <;> assumption

theorem LoopRun.length_le {v v₂ : Fin m → ℕ} {s s₂ : Memory.State} {n T : ℕ}
    (h : LoopRun cond sel body work J w v s v₂ s₂ n T) : n ≤ T := by
  induction h with
  | stop => exact le_rfl
  | step _ _ _ _ ih => omega

/-- After at most `N` passes, the rest of the run is left. -/
theorem LoopRun.does_passes {v v₂ : Fin m → ℕ} {s s₂ : Memory.State} {n T : ℕ}
    (h : LoopRun cond sel body work J w v s v₂ s₂ n T) (N : ℕ) :
    ∃ v₁ s₁ T₁, Does w s (passes cond sel body N v) v₁ s₁ T ∧
      LoopRun cond sel body work J w v₁ s₁ v₂ s₂ (n - N) T₁ ∧ T₁ ≤ T := by
  induction h generalizing N with
  | @stop v s hj hc =>
    refine ⟨v, s, 0, ?_, by simpa using LoopRun.stop hj hc, le_rfl⟩
    cases N with
    | zero => exact Does.pure w s v
    | succ N =>
      simp only [passes, hc, ite_false]
      exact Does.pure w s v
  | @step v s v₂ s₂ n T hj hc hv hr ih =>
    cases N with
    | zero => exact ⟨v, s, _, (Does.pure w s v).mono (Nat.zero_le _), .step hj hc hv hr, le_rfl⟩
    | succ N =>
      obtain ⟨v₁, s₁, T₁, h1, h2, h3⟩ := ih N
      refine ⟨v₁, s₁, T₁, ?_, by simpa using h2, by omega⟩
      simp only [passes, hc, ite_true]
      exact (Does.bind (c₁ := memoryCost (body v) s) ⟨hv, rfl, rfl, le_rfl⟩ h1).mono (by omega)

/-- If the loop is over, nothing changes any more. -/
theorem LoopRun.of_zero {v v₂ : Fin m → ℕ} {s s₂ : Memory.State} {T : ℕ}
    (h : LoopRun cond sel body work J w v s v₂ s₂ 0 T) : ¬test cond v ∧ v₂ = v ∧ s₂ = s := by
  cases h with
  | stop _ hc => exact ⟨hc, rfl, rfl⟩

theorem LoopRun.pos_of_test {v v₂ : Fin m → ℕ} {s s₂ : Memory.State} {n T : ℕ}
    (h : LoopRun cond sel body work J w v s v₂ s₂ n T) (hc : test cond v) : 0 < n := by
  cases h with
  | stop _ hc' => exact absurd hc hc'
  | step => omega

end Runs

/-- The state `s` with zeros in all free cells. -/
def cut (s : Memory.State) : Memory.State := ⟨fun a => if a < s.frontier then s.mem a else 0, s.frontier⟩

/-- The effect of a loop. The function `bd` bounds the number of passes, given the registers and the cells
below the frontier. -/
def loopProg (cond : Cond m) (sel : Fin m → Option (Fin l)) (st : Fin l → Fin m)
    (body : (Fin m → ℕ) → Memory.Prog (Fin l → ℕ)) (bd : (Fin m → ℕ) → Memory.State → ℕ)
    (v : Fin m → ℕ) : Memory.Prog (Fin l → ℕ) :=
  (Memory.allocDirty 0).bind fun F => (passes cond sel body F v).bind fun v₁ =>
    if test cond v₁ then
      (Memory.allocDirty 0).bind fun F' => (readAll F').bind fun f =>
        (passes cond sel body (bd v₁ ⟨f, F'⟩) v₁).bind fun v₂ => pure (v₂ ∘ st)
    else pure (v₁ ∘ st)

theorem LoopRun.does_loopProg {cond : Cond m} {sel : Fin m → Option (Fin l)} (st : Fin l → Fin m)
    {body : (Fin m → ℕ) → Memory.Prog (Fin l → ℕ)} {work : (Fin m → ℕ) → Memory.State → ℕ}
    {J : (Fin m → ℕ) → Memory.State → Prop} {w : ℕ} {v v₂ : Fin m → ℕ} {s s₂ : Memory.State}
    {n T M : ℕ} (h : LoopRun cond sel body work J w v s v₂ s₂ n T)
    {bd : (Fin m → ℕ) → Memory.State → ℕ} (hwf : ∀ v s, J v s → Memory.WellFormed w s)
    (hbd : ∀ v₁ s₁ v₂ s₂ n T, LoopRun cond sel body work J w v₁ s₁ v₂ s₂ n T → n ≤ bd v₁ (cut s₁))
    (hM : ∀ v₁ s₁, J v₁ s₁ → Does w s (passes cond sel body s.frontier v) v₁ s₁ T →
      s₁.frontier ≤ s.frontier + M) :
    Does w s (loopProg cond sel st body bd v) (v₂ ∘ st) s₂ (3 * T + M + 2) := by
  obtain ⟨v₁, s₁, T₁, h1, h2, h3⟩ := h.does_passes s.frontier
  have hwf₀ := does_frontier (hwf _ _ h.start)
  by_cases hc : test cond v₁
  · have hpos := h2.pos_of_test hc
    have hn := h.length_le
    have hF := hM v₁ s₁ h2.start h1
    obtain ⟨v₃, s₃, T₃, g1, g2, g3⟩ := h2.does_passes (bd v₁ (cut s₁))
    rw [Nat.sub_eq_zero_of_le (hbd _ _ _ _ _ _ h2)] at g2
    obtain ⟨-, rfl, rfl⟩ := g2.of_zero
    have h4 := (does_frontier (hwf _ _ h2.start)).bind
      (q := fun F' => (readAll F').bind fun f =>
        (passes cond sel body (bd v₁ ⟨f, F'⟩) v₁).bind fun v₂ => pure (v₂ ∘ st))
      ((does_readAll w s₁ s₁.frontier le_rfl).bind (g1.bind (Does.pure w _ _)))
    refine (hwf₀.bind (h1.bind (c₂ := 1 + (s₁.frontier + (T₁ + 0))) ?_)).mono (by omega)
    simp only [hc, ite_true]
    exact h4
  · have : n - s.frontier = 0 := by
      generalize n - s.frontier = n' at h2
      cases h2 with
      | stop => rfl
      | step _ hc' => exact absurd hc' hc
    rw [this] at h2
    obtain ⟨-, rfl, rfl⟩ := h2.of_zero
    refine (hwf₀.bind (h1.bind (c₂ := 0) ?_)).mono (by omega)
    simp only [hc, ite_false]
    exact Does.pure w _ _

/-! ## The rule -/

/-- **The loop rule.** The invariant `I` has a ghost parameter `g`, and `pot g` pays for the cost of all
passes that are left and for all cells that they take. `I` speaks only about cells in use, and it does not
break when words get longer. `R` is the conclusion. It is proved from the last pass to the first one. -/
theorem Runs.loop {G : Type*} (cond : Cond m) {sel : Fin m → Option (Fin l)} {st : Fin l → Fin m}
    (hst : ∀ i j, sel i = some j → st j = i) (hsel : ∀ j, sel (st j) = some j)
    {P : Pre m} {Q : Post m l} (h : Runs P Q)
    (I : G → Pre m) (pot : G → ℕ)
    (R : ℕ → (Fin m → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop)
    (hstep : ∀ g w v s, I g w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s → test cond v →
      P w v s ∧ ∀ r s' c, Q w v s r s' c → (∀ i, Fits w (r i)) → Memory.WellFormed w s' →
        ∃ g', I g' w (upd sel v r) s' ∧ c + 1 + pot g' ≤ pot g ∧
          s'.frontier + pot g' ≤ s.frontier + pot g)
    (hloc : ∀ g w w' v s s', I g w v s → w ≤ w' → s'.frontier = s.frontier →
      (∀ a < s.frontier, s'.mem a = s.mem a) → I g w' v s')
    (hR₀ : ∀ g w v s, I g w v s → ¬test cond v → R w v s (v ∘ st) s)
    (hR₁ : ∀ g w v s, I g w v s → test cond v → ∀ r s' c, Q w v s r s' c → ∀ r₂ s₂,
      R w (upd sel v r) s' r₂ s₂ → R w v s r₂ s₂) :
    Runs (fun w v s => ∃ g, I g w v s)
      (fun w v s r s' c => R w v s r s' ∧ ∀ g, I g w v s → c ≤ 5 * pot g + 2) := by
  classical
  obtain ⟨body, work, hbody, hrun⟩ := h
  let J : ℕ → (Fin m → ℕ) → Memory.State → Prop := fun w v s =>
    (∀ i, Fits w (v i)) ∧ Memory.WellFormed w s ∧ ∃ g, I g w v s
  have hstep' : ∀ g w v s, I g w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s → test cond v →
      P w v s ∧ (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (body v)) ∧
      Q w v s ((Memory.spec 0).clientResult s (body v)) ((Memory.spec 0).clientState s (body v))
        (memoryCost (body v) s + work v s) ∧
      (∀ i, Fits w (upd sel v ((Memory.spec 0).clientResult s (body v)) i)) ∧
      Memory.WellFormed w ((Memory.spec 0).clientState s (body v)) ∧
      ∃ g', I g' w (upd sel v ((Memory.spec 0).clientResult s (body v)))
          ((Memory.spec 0).clientState s (body v)) ∧
        memoryCost (body v) s + work v s + 1 + pot g' ≤ pot g ∧
        ((Memory.spec 0).clientState s (body v)).frontier + pot g' ≤ s.frontier + pot g := by
    intro g w v s hI hv hs hc
    obtain ⟨a1, a2⟩ := hstep g w v s hI hv hs hc
    obtain ⟨b1, b2⟩ := hrun w v s a1 hv hs
    have hr : ∀ i, Fits w ((Memory.spec 0).clientResult s (body v) i) := fun i => by
      have := fits_result hbody hv hs a1 b1 i
      rwa [clientResult_width] at this
    have hs' := wellFormed_clientState hs b1
    refine ⟨a1, b1, b2, fun i => ?_, hs', a2 _ _ _ b2 hr hs'⟩
    unfold upd
    cases sel i with
    | none => exact hv i
    | some j => exact hr j
  -- The loop ends, because every pass costs something.
  have hex : ∀ K g w v s, pot g ≤ K → I g w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s →
      ∃ v₂ s₂ n T, LoopRun cond sel body work (J w) w v s v₂ s₂ n T := by
    intro K
    induction K with
    | zero =>
      intro g w v s hK hI hv hs
      by_cases hc : test cond v
      · obtain ⟨-, -, -, -, -, g', -, b, -⟩ := hstep' g w v s hI hv hs hc
        omega
      · exact ⟨_, _, _, _, .stop ⟨hv, hs, g, hI⟩ hc⟩
    | succ K ih =>
      intro g w v s hK hI hv hs
      by_cases hc : test cond v
      · obtain ⟨-, a2, -, a4, a5, g', a6, b, -⟩ := hstep' g w v s hI hv hs hc
        obtain ⟨v₂, s₂, n, T, hL⟩ := ih g' w _ _ (by omega) a6 a4 a5
        exact ⟨_, _, _, _, .step ⟨hv, hs, g, hI⟩ hc a2 hL⟩
      · exact ⟨_, _, _, _, .stop ⟨hv, hs, g, hI⟩ hc⟩
  have hcost : ∀ w v s v₂ s₂ n T, LoopRun cond sel body work (J w) w v s v₂ s₂ n T →
      ∀ g w', w ≤ w' → I g w' v s → n ≤ pot g ∧ T ≤ pot g := by
    intro w v s v₂ s₂ n T hL
    induction hL with
    | stop => exact fun _ _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
    | @step v s v₂ s₂ n T hj hc _ _ ih =>
      intro g w' hw hI
      obtain ⟨-, -, -, -, -, g', a6, b, -⟩ := hstep' g w' v s hI
        (fun i => (hj.1 i).mono hw)
        ⟨hj.2.1.frontier_fits.mono hw, fun a => (hj.2.1.mem_fits a).mono hw⟩ hc
      have := ih g' w' hw a6
      omega
  have hfront : ∀ w N v s g, I g w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s →
      ((Memory.spec 0).clientState s (passes cond sel body N v)).frontier ≤ s.frontier + pot g := by
    intro w N
    induction N with
    | zero => exact fun v s g _ _ _ => Nat.le_add_right _ _
    | succ N ih =>
      intro v s g hI hv hs
      by_cases hc : test cond v
      · obtain ⟨-, a2, -, a4, a5, g', a6, -, b⟩ := hstep' g w v s hI hv hs hc
        have := ih _ _ g' a6 a4 a5
        simp only [passes, hc, ite_true]
        simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
          StateTransitionSpec.runClient_bind] at *
        omega
      · simp only [passes, hc, ite_false]
        exact Nat.le_add_right _ _
  -- A bound on the number of passes, from the registers and the cells in use.
  let bd : (Fin m → ℕ) → Memory.State → ℕ := fun v s =>
    if h : ∃ g, ∃ w, I g w v s then pot h.choose else 0
  have hbd : ∀ w v₁ s₁ v₂ s₂ n T, LoopRun cond sel body work (J w) w v₁ s₁ v₂ s₂ n T →
      n ≤ bd v₁ (cut s₁) := by
    intro w v₁ s₁ v₂ s₂ n T hL
    obtain ⟨-, -, g, hI⟩ := hL.start
    have hcut : ∀ a < s₁.frontier, (cut s₁).mem a = s₁.mem a := fun a ha => by simp [cut, ha]
    have hE : ∃ g, ∃ w, I g w v₁ (cut s₁) := ⟨g, w, hloc g w w v₁ s₁ _ hI le_rfl rfl hcut⟩
    simp only [bd, hE, dite_true]
    obtain ⟨w', hI'⟩ := hE.choose_spec
    exact (hcost w v₁ s₁ v₂ s₂ n T hL _ (max w w') (le_max_left _ _)
      (hloc _ w' _ v₁ (cut s₁) s₁ hI' (le_max_right _ _) rfl
        fun a ha => (hcut a ha).symm)).1
  -- The cost of the passes, as a function of the first state.
  let work' : (Fin m → ℕ) → Memory.State → ℕ := fun v s =>
    if h : ∃ T, ∃ w v₂ s₂ n, LoopRun cond sel body work (J w) w v s v₂ s₂ n T then Nat.find h else 0
  have hdet : ∀ w w' v s v₂ s₂ n T v₂' s₂' n' T', LoopRun cond sel body work (J w) w v s v₂ s₂ n T →
      LoopRun cond sel body work (J w') w' v s v₂' s₂' n' T' → T = T' := by
    intro w w' v s v₂ s₂ n T v₂' s₂' n' T' h1
    induction h1 generalizing n' T' with
    | stop _ hc =>
      intro h2
      cases h2 with
      | stop => rfl
      | step _ hc' => exact absurd hc' hc
    | step _ hc _ _ ih =>
      intro h2
      cases h2 with
      | stop _ hc' => exact absurd hc hc'
      | step _ _ _ h2 => rw [ih _ _ h2]
  have hwork : ∀ w v s v₂ s₂ n T, LoopRun cond sel body work (J w) w v s v₂ s₂ n T →
      work' v s = T := by
    intro w v s v₂ s₂ n T hL
    have hE : ∃ T, ∃ w v₂ s₂ n, LoopRun cond sel body work (J w) w v s v₂ s₂ n T :=
      ⟨T, w, v₂, s₂, n, hL⟩
    simp only [work', hE, dite_true]
    obtain ⟨w', v₂', s₂', n', hL'⟩ := Nat.find_spec hE
    exact hdet _ _ _ _ _ _ _ _ _ _ _ _ hL' hL
  have hdoes : ∀ w v s v₂ s₂ n T g, LoopRun cond sel body work (J w) w v s v₂ s₂ n T → I g w v s →
      Does w s (loopProg cond sel st body bd v) (v₂ ∘ st) s₂ (3 * T + pot g + 2) := by
    intro w v s v₂ s₂ n T g hL hI
    refine hL.does_loopProg st (fun v s hj => hj.2.1) (hbd w) fun v₁ s₁ _ hd => ?_
    have := hfront w s.frontier v s g hI hL.start.1 hL.start.2.1
    rwa [hd.state] at this
  refine ⟨loopProg cond sel st body bd, work', ?_, ?_⟩
  · refine realizes_loop cond hst hsel hbody (J := J) ?_ ?_
    · rintro w v s ⟨hv, hs, g, hI⟩ hc
      exact (hstep' g w v s hI hv hs hc).1
    · rintro w v s hv hs ⟨g, hI⟩
      obtain ⟨v₂, s₂, n, T, hL⟩ := hex _ g w v s le_rfl hI hv hs
      have hd := hdoes _ _ _ _ _ _ _ g hL hI
      exact ⟨v₂, s₂, n, T, hL, hd.result, hd.state, by rw [hwork _ _ _ _ _ _ _ hL]; omega⟩
  · rintro w v s ⟨g, hI⟩ hv hs
    obtain ⟨v₂, s₂, n, T, hL⟩ := hex _ g w v s le_rfl hI hv hs
    have hd := hdoes _ _ _ _ _ _ _ g hL hI
    refine ⟨hd.valid, ?_, fun g' hI' => ?_⟩
    · rw [hd.result, hd.state]
      clear hd hwork hdoes hbd hI hv hs
      induction hL with
      | stop hj hc =>
        obtain ⟨-, -, g, hI⟩ := hj
        exact hR₀ g w _ _ hI hc
      | step hj hc _ _ ih =>
        obtain ⟨hv, hs, g, hI⟩ := hj
        exact hR₁ g w _ _ hI hc _ _ _ (hstep' g w _ _ hI hv hs hc).2.2.1 _ _ ih
    · have := (hdoes _ _ _ _ _ _ _ g' hL hI').cost
      have := (hcost _ _ _ _ _ _ _ hL g' w le_rfl hI').2
      rw [hwork _ _ _ _ _ _ _ hL]
      omega

end MinCostFlowRandomizedNearLinear.ArrayRuns
