module

public import MinCostFlowRandomizedNearLinear.Program.Arrays.Loop

/-!
# Allocating arrays of zeros, and writing a table

Helpers for `Updates.run`: programs that take new cells, fill them with zeros, and write registers to
consecutive cells.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.ArrayRuns

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y : Type*} {k l m : ℕ}

/-- `Computes` in the form of `Runs`. -/
theorem computes_iff {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → Prop} {size time : X → ℕ} :
    Computes A B F dom size time ↔ ∃ C, Runs
      (fun w v s => ∃ x, dom x ∧ A.Holds x v s ∧ Room C (size x) (time x) w s)
      (fun w v s r s' c => ∀ x, dom x → A.Holds x v s → Room C (size x) (time x) w s →
        B.Holds (F x) r s' ∧ Extends s s' ∧ s'.frontier ≤ s.frontier + C * (time x + 1) ∧
        c ≤ C * (time x + 1)) := by
  constructor
  · rintro ⟨p, C, work, hp, hrun⟩
    refine ⟨C, p, work, hp, ?_⟩
    rintro w v s ⟨x, hx, hA, hr⟩ hv hs
    refine ⟨(hrun x v s w hx hA hr hv hs).1, fun x hx hA hr => ?_⟩
    have := (hrun x v s w hx hA hr hv hs).2
    rwa [clientResult_width, clientState_width] at this
  · rintro ⟨C, p, work, hp, hrun⟩
    refine ⟨p, C, work, hp, ?_⟩
    intro x v s w hx hA hr hv hs
    obtain ⟨h1, h2⟩ := hrun w v s ⟨x, hx, hA, hr⟩ hv hs
    rw [clientResult_width, clientState_width]
    exact ⟨h1, h2 x hx hA hr⟩

theorem mul_room {C T T' : ℕ} (h : T ≤ T') : C * (T + 1) ≤ C * (T' + 1) :=
  Nat.mul_le_mul_left C (by omega)

/-! ## Results of several programs -/

/-- Change the order of the result registers, and add constants. -/
theorem Runs.out {P : Pre k} {Q : Post k l} {Q' : Post k m} (h : Runs P Q) (g : Fin m → Fin l ⊕ ℕ)
    (hQ : ∀ w v s, P w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s → ∀ r s' c,
      Q w v s r s' c → (∀ i, Fits w (r i)) → Memory.WellFormed w s' →
      (∀ i z, g i = .inr z → Fits w z) ∧
      ∀ c' ≤ c + 2 * m + 1, Q' w v s (fun i => (g i).elim r id) s' c') : Runs P Q' := by
  refine Runs.bind h (Runs.words fun i => (g i).map (Fin.natAdd k) id) ?_
  intro w v s hP hv hs
  refine ⟨hP, fun r s₁ c h1 hr hs₁ => ?_⟩
  obtain ⟨a1, a2⟩ := hQ w v s hP hv hs r s₁ c h1 hr hs₁
  refine ⟨fun i z hz => ?_, ?_⟩
  · cases hg : g i with
    | inl j => simp [hg] at hz
    | inr z' =>
      simp only [hg, Sum.map_inr, id, Sum.inr.injEq] at hz
      exact hz ▸ a1 i z' hg
  · rintro r' s₂ c' ⟨rfl, rfl, hc⟩
    have := a2 (c + c' + 1) (by omega)
    convert this using 2 with i
    cases g i <;> simp

/-- One program after another. The result has the registers of both results. -/
theorem Runs.keep {P P' : Pre k} {Q : Post k l} {P₂ : Pre (k + l)} {Q₂ : Post (k + l) m}
    {Q' : Post k (l + m)} (h₁ : Runs P Q) (h₂ : Runs P₂ Q₂)
    (h : ∀ w v s, P' w v s → (∀ i, Fits w (v i)) → Memory.WellFormed w s → P w v s ∧
      ∀ r s₁ c, Q w v s r s₁ c → (∀ i, Fits w (r i)) → Memory.WellFormed w s₁ →
        P₂ w (Fin.append v r) s₁ ∧
        ∀ r' s₂ c', Q₂ w (Fin.append v r) s₁ r' s₂ c' →
          ∀ c'' ≤ c + c' + 2 * (l + m) + 2, Q' w v s (Fin.append r r') s₂ c'') :
    Runs P' Q' := by
  have h₂' : Runs (l := l + m) P₂ (fun w u s r s' c => ∃ r' c',
      r = Fin.append (fun i => u (Fin.natAdd k i)) r' ∧ Q₂ w u s r' s' c' ∧
        c ≤ c' + 2 * (l + m) + 1) := by
    refine Runs.bind h₂ (Runs.words (Fin.append (fun i => .inl (Fin.castAdd m (Fin.natAdd k i)))
      fun i => .inl (Fin.natAdd (k + l) i))) ?_
    intro w u s hP hu hs
    refine ⟨hP, fun r s₁ c h1 hr hs₁ => ⟨fun i z hz => ?_, ?_⟩⟩
    · revert hz
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    · rintro r' s₂ c' ⟨rfl, rfl, hc⟩
      refine ⟨r, c, ?_, h1, by omega⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  refine Runs.bind h₁ h₂' ?_
  intro w v s hP hv hs
  obtain ⟨a1, a2⟩ := h w v s hP hv hs
  refine ⟨a1, fun r s₁ c h1 hr hs₁ => ?_⟩
  obtain ⟨b1, b2⟩ := a2 r s₁ c h1 hr hs₁
  refine ⟨b1, ?_⟩
  rintro r' s₂ c' ⟨r'', c'', rfl, h2, hc⟩
  have := b2 r'' s₂ c'' h2 (c + c' + 1) (by omega)
  simpa using this

/-! ## Single cells of an array -/

/-- Read the cell whose address is the sum of two registers. -/
theorem readSum (i j : Fin k) : Runs (k := k) (l := 1) (fun _ v s => v i + v j < s.frontier)
    (fun _ v s r s' c => r 0 = s.mem (v i + v j) ∧ s' = s ∧ c ≤ 7) := by
  refine Runs.bind (Runs.add i j) (Runs.read (Fin.natAdd k 0)) ?_
  intro w v s h hv hs
  refine ⟨hs.fits_of_lt_frontier h, ?_⟩
  rintro r s₁ c ⟨r0, rfl, hc⟩ - -
  simp only [Fin.append_right, r0]
  refine ⟨h, ?_⟩
  rintro r' s₂ c' ⟨r1, rfl, hc'⟩
  exact ⟨r1, rfl, by omega⟩

/-- Write register `t` to the cell whose address is the sum of two registers. -/
theorem writeSum (i j t : Fin k) : Runs (k := k) (l := 0) (fun _ v s => v i + v j < s.frontier)
    (fun _ v s _ s' c => s' = ⟨Function.update s.mem (v i + v j) (v t), s.frontier⟩ ∧ c ≤ 7) := by
  refine Runs.bind (Runs.add i j) (Runs.write (Fin.natAdd k 0) (Fin.castAdd 1 t)) ?_
  intro w v s h hv hs
  refine ⟨hs.fits_of_lt_frontier h, ?_⟩
  rintro r s₁ c ⟨r0, rfl, hc⟩ - -
  simp only [Fin.append_right, Fin.append_left, r0]
  refine ⟨h, ?_⟩
  rintro r' s₂ c' ⟨rfl, hc'⟩
  exact ⟨rfl, by omega⟩

/-- The positions of `v`, `r` and `b` in the registers `v`, `b`, `r`. -/
def swapIx (k l m : ℕ) : Fin (k + l + m) → Fin (k + m + l) :=
  Fin.append (Fin.append (fun i => Fin.castAdd l (Fin.castAdd m i)) (Fin.natAdd (k + m)))
    (fun i => Fin.castAdd l (Fin.natAdd k i))

theorem append_swapIx (v : Fin k → ℕ) (b : Fin m → ℕ) (r : Fin l → ℕ) :
    Fin.append (Fin.append v b) r ∘ swapIx k l m = Fin.append (Fin.append v r) b := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [swapIx]
  · simp [swapIx]

/-- In the registers `v`, `r`, `b`, the part `r` is the state of a loop. -/
def selIx (k l m : ℕ) : Fin (k + l + m) → Option (Fin l) :=
  Fin.append (Fin.append (fun _ => none) some) fun _ => none

/-- The positions of the state of a loop. -/
def stIx (k l m : ℕ) (j : Fin l) : Fin (k + l + m) := Fin.castAdd m (Fin.natAdd k j)

theorem selIx_stIx (j : Fin l) : selIx k l m (stIx k l m j) = some j := by
  simp [selIx, stIx]

theorem stIx_of_selIx (i : Fin (k + l + m)) (j : Fin l) (h : selIx k l m i = some j) :
    stIx k l m j = i := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [selIx]
    · intro h
      simp only [selIx, Fin.append_left, Fin.append_right, Option.some.injEq] at h
      rw [h, stIx]
  · simp [selIx]

theorem upd_selIx (v : Fin k → ℕ) (r r' : Fin l → ℕ) (b : Fin m → ℕ) :
    upd (selIx k l m) (Fin.append (Fin.append v r) b) r' = Fin.append (Fin.append v r') b := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [selIx, upd]
  · simp [selIx, upd]

theorem append_stIx (v : Fin k → ℕ) (r : Fin l → ℕ) (b : Fin m → ℕ) :
    Fin.append (Fin.append v r) b ∘ stIx k l m = r := by
  funext i
  simp [stIx]

/-! ## Zeros -/

/-- Write a zero to the cell in register `0`, and return the next address. Register `2` is zero and
register `3` is one. -/
theorem zeroBody : Runs (k := 4) (l := 1)
    (fun _ v s => v 0 < v 1 ∧ v 1 ≤ s.frontier ∧ v 3 = 1)
    (fun _ v s r s' c => r 0 = v 0 + v 3 ∧ s' = ⟨Function.update s.mem (v 0) (v 2), s.frontier⟩ ∧
      c ≤ 7) := by
  refine Runs.bind (Runs.write (k := 4) 0 2) ((Runs.add (k := 4) 0 3).reindex (Fin.castAdd 0)) ?_
  rintro w v s ⟨h0, h1, h3⟩ hv hs
  refine ⟨by omega, ?_⟩
  rintro r s₁ c ⟨rfl, hc⟩ hr hs₁
  have e : ∀ i, Fin.append v r (Fin.castAdd 0 i) = v i := fun i => Fin.append_left _ _ _
  simp only [Function.comp_apply, e]
  refine ⟨(hs.frontier_fits).of_le (by omega), ?_⟩
  rintro r' s₂ c' ⟨h1, rfl, h3⟩
  exact ⟨h1, rfl, by omega⟩

/-- Fill the cells from the address in register `0` to the one in register `1` with zeros. -/
theorem zeroFill : Runs (k := 4) (l := 1)
    (fun _ v s => v 0 ≤ v 1 ∧ v 1 ≤ s.frontier ∧ v 2 = 0 ∧ v 3 = 1)
    (fun _ v s _ s' c => s'.frontier = s.frontier ∧ (∀ a, v 0 ≤ a → a < v 1 → s'.mem a = 0) ∧
      (∀ a, a < v 0 ∨ v 1 ≤ a → s'.mem a = s.mem a) ∧ c ≤ 40 * (v 1 - v 0) + 2) := by
  let sel : Fin 4 → Option (Fin 1) := fun i => if i = 0 then some 0 else none
  have e0 : ∀ (v : Fin 4 → ℕ) r, upd sel v r 0 = r 0 := fun v r => rfl
  have e1 : ∀ (v : Fin 4 → ℕ) r, upd sel v r 1 = v 1 := fun v r => rfl
  have e2 : ∀ (v : Fin 4 → ℕ) r, upd sel v r 2 = v 2 := fun v r => rfl
  have e3 : ∀ (v : Fin 4 → ℕ) r, upd sel v r 3 = v 3 := fun v r => rfl
  have h := Runs.loop (G := ℕ) (.lt 0 1) (sel := sel) (st := fun _ => 0) (by decide) (by decide)
    zeroBody
    (fun d _ v s => v 0 + d = v 1 ∧ v 1 ≤ s.frontier ∧ v 2 = 0 ∧ v 3 = 1) (fun d => 8 * d)
    (fun _ v s _ s' => s'.frontier = s.frontier ∧ (∀ a, v 0 ≤ a → a < v 1 → s'.mem a = 0) ∧
      (∀ a, a < v 0 ∨ v 1 ≤ a → s'.mem a = s.mem a)) ?_ ?_ ?_ ?_
  · refine h.conseq (fun w v s ⟨h0, h1, h2, h3⟩ _ _ => ⟨v 1 - v 0, by omega, h1, h2, h3⟩) ?_
    rintro w v s ⟨h0, h1, h2, h3⟩ - - r s' c ⟨⟨a1, a2, a3⟩, a4⟩ - -
    exact ⟨a1, a2, a3, by have := a4 (v 1 - v 0) ⟨by omega, h1, h2, h3⟩; omega⟩
  · rintro d w v s ⟨h0, h1, h2, h3⟩ hv hs hc
    have hc : v 0 < v 1 := hc
    refine ⟨⟨hc, h1, h3⟩, ?_⟩
    rintro r s' c ⟨r0, rfl, hc'⟩ - -
    refine ⟨d - 1, ⟨?_, h1, h2, h3⟩, by omega, ?_⟩
    · rw [e0, e1]
      omega
    · change s.frontier + _ ≤ _
      omega
  · rintro d w w' v s s' ⟨h0, h1, h2, h3⟩ - hf -
    exact ⟨h0, by omega, h2, h3⟩
  · rintro d w v s ⟨h0, h1, h2, h3⟩ hc
    have hc : ¬v 0 < v 1 := hc
    exact ⟨rfl, fun a _ _ => by omega, fun _ _ => rfl⟩
  · rintro d w v s ⟨h0, h1, h2, h3⟩ hc r s' c ⟨r0, rfl, -⟩ r₂ s₂ ⟨a1, a2, a3⟩
    have hc : v 0 < v 1 := hc
    rw [e0, e1] at a2 a3
    refine ⟨a1, fun a ha ha' => ?_, fun a ha => ?_⟩
    · by_cases hav : a = v 0
      · subst hav
        rw [a3 _ (by omega)]
        simp [h2]
      · exact a2 a (by omega) ha'
    · rw [a3 a (by omega)]
      exact Function.update_of_ne (by omega) _ _

/-- Take as many new cells as register `i` says, and fill them with zeros. -/
theorem allocZero (i : Fin k) : Runs (k := k) (l := 1)
    (fun w v s => s.frontier + v i < 2 ^ w ∧ 1 ≤ w)
    (fun _ v s r s' c => r 0 = s.frontier ∧ s'.frontier = s.frontier + v i ∧
      (∀ a, s.frontier ≤ a → a < s.frontier + v i → s'.mem a = 0) ∧
      (∀ a, a < s.frontier → s'.mem a = s.mem a) ∧ c ≤ 40 * v i + 30) := by
  -- the address
  refine Runs.bind (Runs.alloc i) (Q₂ := fun _ u s r s' c => r 0 = u (Fin.natAdd k 0) ∧
    s'.frontier = s.frontier ∧
    (∀ a, u (Fin.natAdd k 0) ≤ a → a < u (Fin.natAdd k 0) + u (Fin.castAdd 1 i) → s'.mem a = 0) ∧
    (∀ a, a < u (Fin.natAdd k 0) → s'.mem a = s.mem a) ∧ c ≤ 40 * u (Fin.castAdd 1 i) + 26)
    (P₂ := fun w u s => u (Fin.natAdd k 0) + u (Fin.castAdd 1 i) = s.frontier ∧ 1 ≤ w) ?_ ?_
  · -- the end
    refine Runs.bind (Runs.add (Fin.natAdd k 0) (Fin.castAdd 1 i))
      (P₂ := fun w u s => u (Fin.castAdd 1 (Fin.natAdd k 0)) ≤ u (Fin.natAdd (k + 1) 0) ∧
        u (Fin.natAdd (k + 1) 0) ≤ s.frontier ∧ 1 ≤ w)
      (Q₂ := fun _ u s r s' c => r 0 = u (Fin.castAdd 1 (Fin.natAdd k 0)) ∧
        s'.frontier = s.frontier ∧
        (∀ a, u (Fin.castAdd 1 (Fin.natAdd k 0)) ≤ a → a < u (Fin.natAdd (k + 1) 0) →
          s'.mem a = 0) ∧
        (∀ a, a < u (Fin.castAdd 1 (Fin.natAdd k 0)) → s'.mem a = s.mem a) ∧
        c ≤ 40 * (u (Fin.natAdd (k + 1) 0) - u (Fin.castAdd 1 (Fin.natAdd k 0))) + 20) ?_ ?_
    · -- the four registers of the loop, the loop, and the result
      refine Runs.bind (l := 4) (Runs.words ![.inl (Fin.castAdd 1 (Fin.natAdd k 0)),
          .inl (Fin.natAdd (k + 1) 0), .inr 0, .inr 1])
        (P₂ := fun _ u s => u (Fin.natAdd (k + 1 + 1) 0) ≤ u (Fin.natAdd (k + 1 + 1) 1) ∧
          u (Fin.natAdd (k + 1 + 1) 1) ≤ s.frontier ∧ u (Fin.natAdd (k + 1 + 1) 2) = 0 ∧
          u (Fin.natAdd (k + 1 + 1) 3) = 1)
        (Q₂ := fun _ u s r s' c => r 0 = u (Fin.natAdd (k + 1 + 1) 0) ∧
          s'.frontier = s.frontier ∧
          (∀ a, u (Fin.natAdd (k + 1 + 1) 0) ≤ a → a < u (Fin.natAdd (k + 1 + 1) 1) →
            s'.mem a = 0) ∧
          (∀ a, a < u (Fin.natAdd (k + 1 + 1) 0) → s'.mem a = s.mem a) ∧
          c ≤ 40 * (u (Fin.natAdd (k + 1 + 1) 1) - u (Fin.natAdd (k + 1 + 1) 0)) + 6) ?_ ?_
      · refine Runs.bind (zeroFill.reindex (Fin.natAdd (k + 1 + 1)))
          (Runs.words (k := k + 1 + 1 + 4 + 1) (l := 1)
            fun _ => .inl (Fin.castAdd 1 (Fin.natAdd (k + 1 + 1) (0 : Fin 4)))) ?_
        intro w u s hP _ _
        refine ⟨hP, ?_⟩
        rintro r s₁ c ⟨a1, a2, a3, a4⟩ - -
        refine ⟨fun _ z hz => by simp at hz, ?_⟩
        rintro r' s₂ c' ⟨rfl, rfl, hc'⟩
        refine ⟨by simp, a1, a2, fun a ha => a3 a (Or.inl ha), ?_⟩
        simp only [Function.comp_apply] at a4
        omega
      · rintro w u s ⟨h0, h1, h2⟩ hu hs
        refine ⟨?_, ?_⟩
        · intro j z hz
          have h1w : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by norm_num) h2)
          fin_cases j <;> simp at hz
          · subst hz; exact fits_zero w
          · subst hz; exact h1w
        · rintro r s₁ c ⟨rfl, rfl, hc⟩ - -
          simp only [Fin.append_right]
          refine ⟨⟨h0, h1, rfl, rfl⟩, ?_⟩
          rintro r' s₂ c' ⟨a0, a1, a2, a3, a4⟩
          refine ⟨a0, a1, a2, a3, ?_⟩
          have a4 : c' ≤ 40 * (u (Fin.natAdd (k + 1) 0) - u (Fin.castAdd 1 (Fin.natAdd k 0))) + 6 :=
            a4
          omega
    · rintro w u s ⟨h0, h1⟩ hu hs
      refine ⟨by rw [h0]; exact hs.frontier_fits, ?_⟩
      rintro r s₁ c ⟨r0, rfl, hc⟩ - -
      simp only [Fin.append_right, Fin.append_left, r0]
      refine ⟨⟨by omega, by omega, h1⟩, ?_⟩
      rintro r' s₂ c' ⟨a0, a1, a2, a3, a4⟩
      exact ⟨a0, a1, a2, a3, by omega⟩
  · rintro w v s ⟨h0, h1⟩ hv hs
    refine ⟨h0, ?_⟩
    rintro r s₁ c ⟨r0, rfl, hc⟩ - -
    simp only [Fin.append_right, Fin.append_left, r0]
    refine ⟨⟨trivial, h1⟩, ?_⟩
    rintro r' s₂ c' ⟨a0, a1, a2, a3, a4⟩
    exact ⟨a0, a1, a2, a3, by omega⟩

/-! ## A table -/

/-- Write the registers `src 0, …, src (t - 1)` to the cells from the address in register `p` on. -/
theorem writeTable (p : Fin k) (t : ℕ) (src : ℕ → Fin k) : Runs (k := k) (l := 0)
    (fun _ v s => v p + t ≤ s.frontier)
    (fun _ v s _ s' c => s'.frontier = s.frontier ∧ (∀ j < t, s'.mem (v p + j) = v (src j)) ∧
      (∀ a, a < v p ∨ v p + t ≤ a → s'.mem a = s.mem a) ∧ c ≤ 20 * t) := by
  induction t with
  | zero =>
    refine (Runs.words (l := 0) Fin.elim0).conseq (fun _ _ _ _ _ _ i => i.elim0) ?_
    rintro w v s - - - r s' c ⟨-, rfl, hc⟩ - -
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => rfl, by omega⟩
  | succ t ih =>
    -- write the first cells, then compute the address `v p + t` and write the last cell
    have hlast : Runs (k := k) (l := 0) (fun _ v s => v p + t < s.frontier)
        (fun _ v s _ s' c => s' = ⟨Function.update s.mem (v p + t) (v (src t)), s.frontier⟩ ∧
          c ≤ 12) := by
      refine Runs.bind (l := 1) (Runs.words fun _ => .inr t)
        (P₂ := fun _ u s => u (Fin.castAdd 1 p) + u (Fin.natAdd k 0) < s.frontier)
        (Q₂ := fun _ u s _ s' c => s' = ⟨Function.update s.mem
          (u (Fin.castAdd 1 p) + u (Fin.natAdd k 0)) (u (Fin.castAdd 1 (src t))), s.frontier⟩ ∧
          c ≤ 8) ?_ ?_
      · refine Runs.bind (Runs.add (Fin.castAdd 1 p) (Fin.natAdd k 0))
          (Runs.write (Fin.natAdd (k + 1) 0) (Fin.castAdd 1 (Fin.castAdd 1 (src t)))) ?_
        intro w u s h hu hs
        refine ⟨hs.fits_of_lt_frontier h, ?_⟩
        rintro r s₁ c ⟨r0, rfl, hc⟩ - -
        simp only [Fin.append_right, Fin.append_left, r0]
        refine ⟨h, ?_⟩
        rintro r' s₂ c' ⟨rfl, hc'⟩
        exact ⟨rfl, by omega⟩
      · intro w v s h hv hs
        refine ⟨fun _ z hz => ?_, ?_⟩
        · obtain rfl : t = z := by simpa using hz
          exact hs.fits_of_lt_frontier (by omega)
        · rintro r s₁ c ⟨rfl, rfl, hc⟩ - -
          simp only [Fin.append_right, Fin.append_left, Sum.elim_inr, id]
          refine ⟨h, ?_⟩
          rintro r' s₂ c' ⟨rfl, hc'⟩
          exact ⟨rfl, by omega⟩
    refine Runs.bind ih (hlast.reindex (Fin.castAdd 0)) ?_
    intro w v s h hv hs
    refine ⟨by omega, ?_⟩
    rintro r s₁ c ⟨a1, a2, a3, a4⟩ - -
    have e : ∀ i, Fin.append v r (Fin.castAdd 0 i) = v i := fun i => Fin.append_left _ _ _
    simp only [Function.comp_apply, e]
    refine ⟨by omega, ?_⟩
    rintro r' s₂ c' ⟨rfl, hc'⟩
    refine ⟨a1, fun j hj => ?_, fun a ha => ?_, by omega⟩
    · by_cases hjt : j = t
      · subst hjt
        simp
      · rw [← a2 j (by omega)]
        exact Function.update_of_ne (by omega) _ _
    · rw [← a3 a (by omega)]
      exact Function.update_of_ne (by omega) _ _

/-- Take `t` new cells and write the registers `src 0, …, src (t - 1)` to them. The result is the address
of the first one. -/
theorem makeTable (t : ℕ) (src : ℕ → Fin k) : Runs (k := k) (l := 1)
    (fun w _ s => Fits w (s.frontier + t))
    (fun _ v s r s' c => r 0 = s.frontier ∧ s'.frontier = s.frontier + t ∧
      (∀ j < t, s'.mem (s.frontier + j) = v (src j)) ∧
      (∀ a < s.frontier, s'.mem a = s.mem a) ∧ c ≤ 20 * t + 12) := by
  have h1 : Runs (k := k + 1) (l := 1 + 0) (fun w u s => Fits w (s.frontier + u (Fin.natAdd k 0)) ∧
      u (Fin.natAdd k 0) = t)
      (fun _ u s r s' c => r 0 = s.frontier ∧ s'.frontier = s.frontier + t ∧
        (∀ j < t, s'.mem (s.frontier + j) = u (Fin.castAdd 1 (src j))) ∧
        (∀ a < s.frontier, s'.mem a = s.mem a) ∧ c ≤ 20 * t + 8) := by
    refine Runs.keep (Runs.alloc (Fin.natAdd k 0))
      (writeTable (Fin.natAdd (k + 1) 0) t fun j => Fin.castAdd 1 (Fin.castAdd 1 (src j))) ?_
    rintro w u s ⟨h1, h2⟩ hu hs
    refine ⟨h1, ?_⟩
    rintro r s₁ c ⟨r0, rfl, hc⟩ - -
    simp only [Fin.append_right, Fin.append_left, r0, h2]
    refine ⟨le_rfl, ?_⟩
    rintro r' s₂ c' ⟨a1, a2, a3, a4⟩ c'' hc''
    exact ⟨r0, a1, a2, fun a ha => a3 a (.inl ha), by omega⟩
  refine Runs.bind (l := 1) (Runs.words fun _ => .inr t) h1 ?_
  intro w v s h hv hs
  refine ⟨fun _ z hz => ?_, ?_⟩
  · obtain rfl : t = z := by simpa using hz
    exact h.of_le (by omega)
  · rintro r s₁ c ⟨rfl, rfl, hc⟩ - -
    simp only [Fin.append_right, Fin.append_left, Sum.elim_inr, id]
    refine ⟨⟨h, trivial⟩, ?_⟩
    rintro r' s₂ c' ⟨a1, a2, a3, a4, a5⟩
    exact ⟨a1, a2, a3, a4, by omega⟩

/-- Compute a number `n x`, and allocate that many zeros. The result is the number and the address. -/
theorem allocOne {A : Layout X} {n : X → ℕ} {dom : X → Prop} {size time : X → ℕ}
    (hn : Computes A .nat n dom size time) : ∃ K, Runs (k := A.words) (l := 1 + 1)
      (fun w v s => ∃ x, dom x ∧ A.Holds x v s ∧ Room K (size x) (time x + n x) w s)
      (fun w v s r s' c => ∀ x, dom x → A.Holds x v s → Room K (size x) (time x + n x) w s →
        r (Fin.castAdd 1 0) = n x ∧ s.frontier ≤ r (Fin.natAdd 1 0) ∧
        s'.frontier = r (Fin.natAdd 1 0) + n x ∧
        (∀ a, r (Fin.natAdd 1 0) ≤ a → a < r (Fin.natAdd 1 0) + n x → s'.mem a = 0) ∧
        Extends s s' ∧ s'.frontier ≤ s.frontier + K * (time x + n x + 1) ∧
        c ≤ K * (time x + n x + 1)) := by
  obtain ⟨C, h⟩ := computes_iff.mp hn
  have hK : ∀ t m : ℕ, C * (t + 1) + 40 * m + 40 ≤ (C + 40) * (t + m + 1) := fun t m => by
    have e : (C + 40) * (t + m + 1) = C * (t + 1) + 40 * m + 40 + C * m + 40 * t := by ring
    omega
  have hroom : ∀ {w x s}, Room (C + 40) (size x) (time x + n x) w s →
      Room C (size x) (time x) w s := fun {w x s} hr =>
    ⟨(Nat.mul_le_mul_right _ (by omega)).trans hr.1, by
      have := hr.2; have := hK (time x) (n x); omega⟩
  refine ⟨C + 40, Runs.keep h (allocZero (Fin.natAdd A.words 0)) ?_⟩
  rintro w v s ⟨x, hx, hA, hr⟩ hv hs
  refine ⟨⟨x, hx, hA, hroom hr⟩, ?_⟩
  rintro r s₁ c hQ - -
  obtain ⟨h1, h2, h3, h4⟩ := hQ x hx hA (hroom hr)
  have h1 : r 0 = n x := h1
  have e0 : Fin.append v r (Fin.natAdd A.words 0) = r 0 := Fin.append_right _ _ _
  rw [e0]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := hr.2; have := hK (time x) (n x); omega
  · have h5 := hr.1
    have : 1 * 1 ≤ (C + 40) * (size x + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · rintro r' s₂ c' ⟨a1, a2, a3, a4, a5⟩ c'' hc x hx hA hr
    obtain ⟨h1, h2, h3, h4⟩ := hQ x hx hA (hroom hr)
    have h1 : r 0 = n x := h1
    have := hK (time x) (n x)
    have hf := h2.frontier_le
    simp only [Fin.append_left, Fin.append_right, a1]
    rw [h1] at a2 a3 a5
    exact ⟨h1, hf, a2, a3, ⟨by omega, fun a ha => (a4 a (by omega)).trans (h2.mem_eq a ha)⟩,
      by omega, by omega⟩

end MinCostFlowRandomizedNearLinear.ArrayRuns
