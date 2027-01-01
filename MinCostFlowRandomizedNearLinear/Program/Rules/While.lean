module

public import CslibFrontier.Computability.WordRAM.RegisterCopy
public import MinCostFlowRandomizedNearLinear.Program.Rules.Comp
public import MinCostFlowRandomizedNearLinear.Program.Rules.Tree

/-!
# Loops

`Comp.loop` is the rule for a loop whose number of passes is not known to the program. The library's rule
for loops needs a bound on the number of passes that is a function of the registers. Here the bound can
depend on the memory. The code is the same loop, and `hasTree` gives the `Memory.Prog` that it realizes.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X : Type*} {l : ℕ}

/-- The loop with at most `n` passes. -/
def iter (c : Cond l) (p : (Fin l → ℕ) → Memory.Prog (Fin l → ℕ)) :
    ℕ → (Fin l → ℕ) → Memory.Prog (Fin l → ℕ)
  | 0, v => .pure v
  | n + 1, v => if test c v then (p v).bind (iter c p n) else .pure v

/-- `LoopRun … n v s v' s' os W`: the loop takes the registers `v` and the memory `s` to `v'` and `s'` in
`n` passes, with the memory operations `os` and the cost `W`. -/
inductive LoopRun (c : Cond l) (p : (Fin l → ℕ) → Memory.Prog (Fin l → ℕ))
    (safe : (Fin l → ℕ) → Memory.State → Prop) (work : (Fin l → ℕ) → Memory.State → ℕ) (w : ℕ) :
    ℕ → (Fin l → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → List Memory.Op → ℕ → Prop
  | stop {v s} (h : ¬ test c v) : LoopRun c p safe work w 0 v s v s [] 0
  | step {n v s v' s' os W} (h : test c v) (hs : safe v s)
      (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p v)))
      (hr : LoopRun c p safe work w n ((Memory.spec w).clientResult s (p v))
        ((Memory.spec w).clientState s (p v)) v' s' os W) :
      LoopRun c p safe work w (n + 1) v s v' s' ((Memory.spec w).clientHistory s (p v) ++ os)
        (memoryCost (p v) s + work v s + 1 + W)

section

variable {c : Cond l} {p : (Fin l → ℕ) → Memory.Prog (Fin l → ℕ)}
  {safe : (Fin l → ℕ) → Memory.State → Prop} {work : (Fin l → ℕ) → Memory.State → ℕ} {w : ℕ}

/-- With enough passes, `iter` does what the loop does. -/
theorem LoopRun.runs_iter {n : ℕ} {v v' : Fin l → ℕ} {s s' : Memory.State} {os : List Memory.Op} {W : ℕ}
    (h : LoopRun c p safe work w n v s v' s' os W) (N : ℕ) (hN : n ≤ N) :
    (Memory.spec w).runClient s (iter c p N v) = (v', s', os) := by
  induction h generalizing N with
  | stop h => cases N <;> simp [iter, h]
  | step h hs hv hr ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h1 := ih N (by omega)
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState] at h1
    rw [iter, ite_eq_left h, StateTransitionSpec.runClient_bind]
    simp only [h1, StateTransitionSpec.clientHistory]

theorem LoopRun.valid {n : ℕ} {v v' : Fin l → ℕ} {s s' : Memory.State} {os : List Memory.Op} {W : ℕ}
    (h : LoopRun c p safe work w n v s v' s' os W) : (Memory.spec w).ValidHistory s os := by
  induction h with
  | stop h => trivial
  | step h hs hv hr ih =>
    rw [StateTransitionSpec.validHistory_append, StateTransitionSpec.run_runClient]
    exact ⟨hv, ih⟩

theorem LoopRun.cost {n : ℕ} {v v' : Fin l → ℕ} {s s' : Memory.State} {os : List Memory.Op} {W : ℕ}
    (h : LoopRun c p safe work w n v s v' s' os W) :
    (Memory.spec 0).totalCost Memory.charge s os ≤ W := by
  induction h with
  | stop h => exact le_rfl
  | @step n v s v' s' os W h hs hv hr ih =>
    rw [show (Memory.spec w).clientHistory s (p v) = (Memory.spec 0).clientHistory s (p v) from
      congrArg (fun r => r.2.2) (runClient_width w (p v) s), StateTransitionSpec.totalCost_append,
      StateTransitionSpec.run_runClient]
    rw [clientState_width] at ih
    have : memoryCost (p v) s =
      (Memory.spec 0).totalCost Memory.charge s ((Memory.spec 0).clientHistory s (p v)) := rfl
    omega

/-- The cost of a loop does not depend on the word size. -/
theorem LoopRun.cost_unique {safe' : (Fin l → ℕ) → Memory.State → Prop} {w' n n' : ℕ}
    {v v₁ v₂ : Fin l → ℕ} {s s₁ s₂ : Memory.State} {os₁ os₂ : List Memory.Op} {W W' : ℕ}
    (h : LoopRun c p safe work w n v s v₁ s₁ os₁ W)
    (h' : LoopRun c p safe' work w' n' v s v₂ s₂ os₂ W') : W = W' := by
  induction h generalizing n' W' os₂ with
  | stop h =>
    cases h' with
    | stop h' => rfl
    | step h' => exact absurd h' h
  | step h hs hv hr ih =>
    cases h' with
    | stop h' => exact absurd h h'
    | step h' hs' hv' hr' =>
      rw [clientResult_width, clientState_width] at hr' ih
      rw [ih hr']

end

/-- The register with the loop state. -/
def stSlot {l n : ℕ} (i : Fin l) : Fin (l + (l + n + 1) + 1) := ⟨i.val, by omega⟩

/-- The registers of the loop body. -/
def bodySlot' {l n : ℕ} (i : Fin (l + n + 1)) : Fin (l + (l + n + 1) + 1) := ⟨l + i.val, by omega⟩

/-- The machine code of a loop, for every tree `q` that does what the loop does. -/
theorem Realizes.whileTree {c : Cond l} {p q : (Fin l → ℕ) → Memory.Prog (Fin l → ℕ)}
    {safe : ℕ → (Fin l → ℕ) → Memory.State → Prop} {work : (Fin l → ℕ) → Memory.State → ℕ}
    (h : Realizes wordOps p (.refl _) (.refl _) safe work)
    {safe' : ℕ → (Fin l → ℕ) → Memory.State → Prop} {work' : (Fin l → ℕ) → Memory.State → ℕ}
    (hq : ∀ w v s, (∀ i, Fits w (v i)) → Memory.WellFormed w s → safe' w v s →
      ∃ n v' s' os W, LoopRun c p (safe w) work w n v s v' s' os W ∧
        (Memory.spec w).clientResult s (q v) = v' ∧ (Memory.spec w).clientState s (q v) = s' ∧
        W ≤ work' v s) :
    Realizes wordOps q (.refl _) (.refl _) safe' work' := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨l + n + 1, C + 2 * l + 4, fun {r} frontier src tmp =>
    .seq (copyBank src (fun i => tmp (stSlot i)) (tmp (Fin.last _)))
      (.loop (c.rename fun i => tmp (stSlot i))
        (.seq (emit frontier (fun i => tmp (stSlot i)) fun i => tmp (bodySlot' i))
          (copyBank (fun i : Fin l => tmp (bodySlot' (Fin.castAdd (n + 1) i)))
            (fun i => tmp (stSlot i)) (tmp (Fin.last _))))), ?_⟩
  intro r frontier src tmp hi hd hf hs
  have hst : Function.Injective fun i : Fin l => tmp (stSlot (n := n) i) := fun a b hab =>
    Fin.ext (Fin.mk.inj (hi hab))
  have hbt : Function.Injective fun i : Fin (l + n + 1) => tmp (bodySlot' i) := fun a b hab => by
    have := Fin.mk.inj (hi hab)
    exact Fin.ext (by omega)
  have hsb : ∀ (i : Fin l) (j : Fin (l + n + 1)), tmp (stSlot i) ≠ tmp (bodySlot' j) :=
    fun i j hij => by
      have := Fin.mk.inj (hi hij)
      omega
  obtain ⟨hnw, hrun⟩ := he frontier (fun i => tmp (stSlot i)) (fun i => tmp (bodySlot' i)) hbt hsb
    (fun _ => hf _) (fun _ => hf _)
  refine ⟨by simpa [Code.ReadsWidth, copyBank_not_readsWidth] using hnw, ?_⟩
  intro w v₀ x hx hin hsafe _
  have hv₀ : ∀ i, Fits w (v₀ i) := fun i => by
    have h1 : x.regs (src i) = v₀ i := congrFun hin i
    exact h1 ▸ hx.1 (src i)
  obtain ⟨N, v', s', os, W, hloop, hres, hstate, hW⟩ :=
    hq w v₀ _ hv₀ (wellFormed_memoryState hx) hsafe
  -- the loop, from any registers `y` that hold the loop state
  have aux : ∀ N v s v' s' os W, LoopRun c p (safe w) work w N v s v' s' os W → ∀ y : Data r,
      y.Bounded w → memoryState frontier y = s → (∀ i, y.regs (tmp (stSlot i)) = v i) →
      ∃ z, ExecWithin w (.loop (c.rename fun i => tmp (stSlot i))
        (.seq (emit frontier (fun i => tmp (stSlot i)) fun i => tmp (bodySlot' i))
          (copyBank (fun i : Fin l => tmp (bodySlot' (Fin.castAdd (n + 1) i)))
            (fun i => tmp (stSlot i)) (tmp (Fin.last _))))) y z ((C + l + 3) * (W + 1)) ∧
        memoryState frontier z = s' ∧ (∀ i, z.regs (tmp (stSlot i)) = v' i) ∧
        ∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → z.regs i = y.regs i := by
    intro N v s v' s' os W hl
    induction hl with
    | @stop v s h =>
      intro y hy hm hv
      refine ⟨y, (ExecWithin.loop_exit ?_).mono (by omega), hm, hv, fun _ _ _ => rfl⟩
      exact (test_rename c _ y v (funext hv)).not.mpr h
    | @step N v s v' s' os W h hs hvalid hr ih =>
      intro y hy hm hv
      subst hm
      obtain ⟨u, hu, hum, huo, huf⟩ := hrun w v y hy (funext hv) hs hvalid
      obtain ⟨z, hz, hzm, hzs, hzf⟩ := copyBank_exec (B := wordOps)
        (fun i : Fin l => tmp (bodySlot' (Fin.castAdd (n + 1) i))) (fun i => tmp (stSlot i))
        (tmp (Fin.last _)) hst (fun i j => (hsb j _).symm) w u
      have hbody := hu.seq hz
      have hzmem : memoryState frontier z = memoryState frontier u :=
        Memory.State.ext hzm (hzf frontier fun _ => hf _)
      obtain ⟨z', hz', hm', hv', hf'⟩ := ih z (hbody.bounded hy) (hzmem.trans hum)
        fun i => (hzs i).trans (huo i)
      refine ⟨z', (ExecWithin.loop_iter ((test_rename c _ y v (funext hv)).mpr h) hbody hz').mono ?_,
        hm', hv', fun i h1 h2 => ?_⟩
      · generalize memoryCost (p v) (memoryState frontier y) + work v (memoryState frontier y) = a
        have h1 : (C + l + 3) * (a + 1 + W + 1) =
          C * (a + 1) + (C + l + 3) * (W + 1) + (l + 3) * a + (l + 3) := by ring
        omega
      · rw [hf' i h1 h2, hzf i fun _ => h2 _, huf i h1 fun _ => h2 _]
  obtain ⟨a, ha, ham, has, haf⟩ := copyBank_exec (B := wordOps) src (fun i => tmp (stSlot i))
    (tmp (Fin.last _)) hst (fun i j => hd i _) w x
  have hamem : memoryState frontier a = memoryState frontier x :=
    Memory.State.ext ham (haf frontier fun _ => hf _)
  obtain ⟨y, hy, hym, hyv, hyf⟩ := aux N _ _ _ _ _ _ hloop a (ha.bounded hx) hamem
    fun i => (has i).trans (congrFun hin i)
  refine ⟨y, (ha.seq hy).mono ?_, hym.trans hstate.symm, fun i => ?_, fun i h1 h2 => ?_⟩
  · have h1 : (C + l + 3) * (W + 1) ≤ (C + l + 3) * (memoryCost (q v₀) (memoryState frontier x) +
        work' v₀ (memoryState frontier x) + 1) := Nat.mul_le_mul_left _ (by omega)
    generalize memoryCost (q v₀) (memoryState frontier x) + work' v₀ (memoryState frontier x) = a at *
    have h2 : (C + 2 * l + 4) * (a + 1) = (C + l + 3) * (a + 1) + (l + 1) * a + (l + 1) := by ring
    omega
  · rw [hres]
    exact hyv i
  · rw [hyf i h1 h2, haf i fun _ => h2 _]

/-- A loop. The relation `R` holds before every pass, `nx` is the effect of a pass on the object, and
`last` is the effect of the whole loop. The relation can only depend on the cells below the frontier.
The bound `T` pays for every pass. -/
theorem Comp.loop {R : X → (Fin l → ℕ) → Memory.State → Prop} (c : Cond l) (nx last : X → X)
    {size time T : X → ℕ}
    (hR : ∀ x v s s', R x v s → s'.frontier = s.frontier → (∀ a < s.frontier, s'.mem a = s.mem a) →
      R x v s')
    (hbody : Comp (fun x v s => R x v s ∧ test c v) (fun x _ _ v' s' => R (nx x) v' s') size time)
    (hstep : ∀ x v s, R x v s → test c v →
      last x = last (nx x) ∧ size (nx x) ≤ size x ∧ time x + 1 + T (nx x) ≤ T x)
    (hstop : ∀ x v s, R x v s → ¬ test c v → last x = x) :
    Comp R (fun x _ _ v' s' => R (last x) v' s') size T := by
  obtain ⟨p, C, work, hp, hrun⟩ := hbody
  let safe : ℕ → (Fin l → ℕ) → Memory.State → Prop := fun w v s =>
    ∃ x, (R x v s ∧ test c v) ∧ Room C (size x) (time x) w s
  -- the loop runs and ends
  have hloop : ∀ N x v s w, T x ≤ N → R x v s → Room C (size x) (T x) w s → (∀ i, Fits w (v i)) →
      Memory.WellFormed w s → ∃ n v' s' os W, LoopRun c p (safe w) work w n v s v' s' os W ∧
        n ≤ T x ∧ R (last x) v' s' ∧ s'.frontier ≤ s.frontier + C * T x ∧ W ≤ (C + 1) * T x := by
    intro N
    induction N with
    | zero =>
      intro x v s w hN hx hr hv hw
      by_cases ht : test c v
      · have := (hstep x v s hx ht).2.2
        omega
      · exact ⟨0, v, s, [], 0, .stop ht, Nat.zero_le _, by rwa [hstop x v s hx ht],
          Nat.le_add_right _ _, Nat.zero_le _⟩
    | succ N ih =>
      intro x v s w hN hx hr hv hw
      by_cases ht : test c v
      · obtain ⟨h1, h2, h3⟩ := hstep x v s hx ht
        have e1 : C * (time x + 1) + C * T (nx x) ≤ C * T x := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left C h3
        have e2 : (C + 1) * (time x + 1) + (C + 1) * T (nx x) ≤ (C + 1) * T x := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ h3
        have e3 : (C + 1) * (time x + 1) = C * (time x + 1) + time x + 1 := by ring
        have e4 : ∀ t, C * (t + 1) = C * t + C := fun t => Nat.mul_succ C t
        have e5 := Nat.mul_le_mul_left C (Nat.add_le_add_right h2 1)
        have hr1 := hr.1
        have hr2 := hr.2
        rw [e4 (T x)] at hr2
        have hroom : Room C (size x) (time x) w s := ⟨hr1, by omega⟩
        obtain ⟨g1, g2, g3, g4⟩ := hrun x v s w ⟨hx, ht⟩ hroom hv hw
        have hs : safe w v s := ⟨x, ⟨hx, ht⟩, hroom⟩
        have hw' : Memory.WellFormed w ((Memory.spec w).clientState s (p v)) := by
          have := hw.run g1
          rwa [StateTransitionSpec.run_runClient] at this
        obtain ⟨n, v', s', os, W, k1, k2, k3, k4, k5⟩ := ih (nx x) _ _ w (by omega) g2
          ⟨by omega, by rw [e4 (T (nx x))]; omega⟩
          (fun i => fits_result hp hv hw hs g1 i) hw'
        refine ⟨n + 1, v', s', _, _, .step ht hs g1 k1, by omega, by rwa [h1], by omega, by omega⟩
      · exact ⟨0, v, s, [], 0, .stop ht, Nat.zero_le _, by rwa [hstop x v s hx ht],
          Nat.le_add_right _ _, Nat.zero_le _⟩
  -- the tree for given registers `v` and a given frontier `φ`
  let 𝒦 : (Fin l → ℕ) → ℕ → Set (ℕ → ℕ) := fun v φ =>
    {k | ∃ x s, R x v s ∧ s.frontier = φ ∧ ∀ a < φ, s.mem a = k a}
  let 𝓜 : Set (ℕ → ℕ) := {m | ∃ W, ∀ a, m a < 2 ^ W}
  have hmix : ∀ v φ k m x s, R x v s → s.frontier = φ → (∀ a < φ, s.mem a = k a) →
      R x v (mix (Finset.range φ) k m φ) := by
    rintro v φ k m x s hx rfl hk
    refine hR x v s _ hx rfl fun a ha => ?_
    rw [mix_apply, ite_eq_left (Finset.mem_range.mpr ha), hk a ha]
  classical
  have htree : ∀ v φ, ∃ N : (ℕ → ℕ) → ℕ, 
      Stable (Finset.range φ) (𝒦 v φ) 𝓜 φ N (fun n => iter c p n v) ∧
      HasTree (Finset.range φ) (𝒦 v φ) 𝓜 φ N (fun n => iter c p n v) := by
    intro v φ
    have hN : ∀ k, ∃ n, k ∈ 𝒦 v φ →
        ∃ x s, (R x v s ∧ s.frontier = φ ∧ ∀ a < φ, s.mem a = k a) ∧ T x = n := by
      intro k
      by_cases hk : k ∈ 𝒦 v φ
      · obtain ⟨x, s, h⟩ := hk
        exact ⟨T x, fun _ => ⟨x, s, h, rfl⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose N hN using hN
    suffices hst : Stable (Finset.range φ) (𝒦 v φ) 𝓜 φ N (fun n => iter c p n v) by
      exact ⟨N, hst, hasTree _ _ le_rfl _ _ _ _ _ (fun a ha => Finset.mem_range.mp ha) hst⟩
    rintro k hk m ⟨W, hW⟩ n hn
    obtain ⟨x, s, ⟨h1, h2, h3⟩, hx'⟩ := hN k hk
    have hx := hmix v φ k m _ _ h1 h2 h3
    rw [← hx'] at hn ⊢
    let w := W + C * (size x + 1) + φ + C * (T x + 1) + (∑ i, v i) +
      ∑ a ∈ Finset.range φ, k a
    have hpow : ∀ a, a ≤ w → a < 2 ^ w := fun a ha => ha.trans_lt Nat.lt_two_pow_self
    obtain ⟨n₀, v', s', os, W', hr, hn₀, -⟩ := hloop _ x v (mix (Finset.range φ) k m φ) w le_rfl hx
      ⟨by omega, hpow _ (by change φ + _ ≤ _; omega)⟩
      (fun i => hpow _ (by
        have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega))
      ⟨hpow φ (by omega), fun a => by
        rw [mix_apply]
        split_ifs with ha
        · have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) ha
          exact hpow _ (by omega)
        · exact (hW a).trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩
    change (Memory.spec 0).runClient _ _ = (Memory.spec 0).runClient _ _
    rw [← runClient_width w, ← runClient_width w, hr.runs_iter n (hn₀.trans hn),
      hr.runs_iter _ hn₀]
  choose N hN q hq using htree
  let P : (Fin l → ℕ) → Memory.Prog (Fin l → ℕ) := fun v =>
    .liftBind (.allocDirty 0) fun φ => q v φ
  -- what the program does
  have hP : ∀ x v s w, R x v s → Room C (size x) (T x) w s → (∀ i, Fits w (v i)) →
      Memory.WellFormed w s → ∃ n v' s' os W, LoopRun c p (safe w) work w n v s v' s' os W ∧
        (Memory.spec w).runClient s (P v) = (v', s', .allocDirty 0 :: os) ∧
        R (last x) v' s' ∧ s'.frontier ≤ s.frontier + C * T x ∧ W ≤ (C + 1) * T x := by
    intro x v s w hx hr hv hw
    obtain ⟨n, v', s', os, W, h1, h2, h3, h4, h5⟩ := hloop _ x v s w le_rfl hx hr hv hw
    refine ⟨n, v', s', os, W, h1, ?_, h3, h4, h5⟩
    have hself : mix (Finset.range s.frontier) s.mem s.mem s.frontier = s := by simp [mix]
    have hk : s.mem ∈ 𝒦 v s.frontier := ⟨x, s, hx, rfl, fun _ _ => rfl⟩
    have g1 := hq v s.frontier s.mem hk s.mem ⟨w, hw.mem_fits⟩
    have g2 : runs s (iter c p (N v s.frontier s.mem) v) = (v', s', os) := by
      have g3 := hN v s.frontier s.mem hk s.mem ⟨w, hw.mem_fits⟩ _ (le_max_left _ n)
      rw [hself] at g3
      exact g3.symm.trans ((runClient_width w _ s).symm.trans (h1.runs_iter _ (le_max_right _ _)))
    rw [hself, g2] at g1
    have g3 : (Memory.spec w).runClient s (q v s.frontier) = (v', s', os) :=
      (runClient_width w _ s).trans g1
    change (((Memory.spec w).runClient s (q v s.frontier)).1,
      ((Memory.spec w).runClient s (q v s.frontier)).2.1,
      Memory.Op.allocDirty 0 :: ((Memory.spec w).runClient s (q v s.frontier)).2.2) = _
    rw [g3]
  let work' : (Fin l → ℕ) → Memory.State → ℕ := fun v s =>
    Classical.epsilon fun W => ∃ w n v' s' os, LoopRun c p (safe w) work w n v s v' s' os W
  have hwork : ∀ {w n v s v' s' os W}, LoopRun c p (safe w) work w n v s v' s' os W →
      work' v s = W := by
    intro w n v s v' s' os W h
    obtain ⟨_, _, _, _, _, h'⟩ := Classical.epsilon_spec
      (p := fun W => ∃ w n v' s' os, LoopRun c p (safe w) work w n v s v' s' os W)
      ⟨W, w, n, v', s', os, h⟩
    exact h'.cost_unique h
  have hroom : ∀ x w s, Room (2 * C + 3) (size x) (T x) w s → Room C (size x) (T x) w s := by
    intro x w s hr
    have e : ∀ t, (2 * C + 3) * (t + 1) = C * (t + 1) + (C + 3) * (t + 1) := fun t => by ring
    have h1 := hr.1
    have h2 := hr.2
    rw [e] at h1 h2
    exact ⟨by omega, by omega⟩
  refine ⟨P, 2 * C + 3, work', Realizes.whileTree (c := c) hp ?_, ?_⟩
  · rintro w v s hv hw ⟨x, hx, hr⟩
    obtain ⟨n, v', s', os, W, h1, h2, -⟩ := hP x v s w hx (hroom x w s hr) hv hw
    exact ⟨n, v', s', os, W, h1, congrArg Prod.fst h2, congrArg (fun r => r.2.1) h2, (hwork h1).ge⟩
  · intro x v s w hx hr hv hw
    obtain ⟨n, v', s', os, W, h1, h2, h3, h4, h5⟩ := hP x v s w hx (hroom x w s hr) hv hw
    have e1 : (2 * C + 3) * (T x + 1) = C * T x + (C + 3) * T x + (2 * C + 3) := by ring
    have e2 : (2 * C + 3) * (T x + 1) = 2 * ((C + 1) * T x) + T x + (2 * C + 3) := by ring
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.clientHistory, h2]
    refine ⟨⟨hw.frontier_fits, h1.valid⟩, h3, by omega, ?_⟩
    have hc : memoryCost (P v) s = 1 + (Memory.spec 0).totalCost Memory.charge s os := by
      change (Memory.spec 0).totalCost Memory.charge s ((Memory.spec 0).runClient s (P v)).2.2 = _
      rw [← runClient_width w, h2]
      rfl
    rw [hc, hwork h1]
    have := h1.cost
    omega

end MinCostFlowRandomizedNearLinear
