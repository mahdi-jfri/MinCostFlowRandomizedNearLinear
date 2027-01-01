module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Closed

/-!
# The change along a closed walk

"On each closed walk we may add `2^-j` to the arcs that are traversed forward and subtract `2^-j` from the
arcs that are traversed backward, or do the opposite. We take a choice that does not increase the total
amount on the temporary arcs."
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

open Lemma4_15

variable {x : Inst} {h : ℕ} {e nx : List ℕ}

/-- The temporary arcs. -/
def temps (m n : ℕ) : Finset (Fin (m + n)) := Finset.univ.filter fun a => m ≤ (a : ℕ)

theorem take_succ' {α : Type*} {w : List α} {k : ℕ} (hk : k < w.length) :
    w.take (k + 1) = w.take k ++ [w[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

theorem sum_step {K : ℕ} (T : Finset (Fin K)) (w : List (Fin K × Bool)) (d : Fin K × Bool) :
    ∑ a ∈ T, change (w ++ [d]) a =
      ∑ a ∈ T, change w a + if d.1 ∈ T then (if d.2 then 1 else -1) else 0 := by
  simp only [change_append, Finset.sum_add_distrib, Finset.sum_ite_eq]

/-- The state after the walk, for the two loops that follow. Only registers `2`, `6`, `7`, `8` and
array `4` change. -/
structure After (s s' : ST) : Prop where
  same : Same s s'
  r5 : s'.1 5 = s.1 5
  a3 : s'.2 3 = s.2 3
  a5 : s'.2 5 = s.2 5
  a6 : s'.2 6 = s.2 6

theorem After.trans {s s' s'' : ST} (h : After s s') (h' : After s' s'') : After s s'' :=
  ⟨h.same.trans h'.same, h'.r5.trans h.r5, h'.a3.trans h.a3, h'.a5.trans h.a5, h'.a6.trans h.a6⟩

theorem after_setReg (s : ST) (v : ℕ) : After s (setReg s 2 v) := by
  simp only [setReg]
  exact ⟨⟨by upd, by upd, rfl, rfl, rfl⟩, by upd, rfl, rfl, rfl⟩

/-- The two counters give the change of the total on the temporary arcs. -/
theorem count_ok (hS : Stat x h e nx) {s : ST} {w : List (Fin (x.m + x.n) × Bool)}
    (hl : s.1 5 = w.length) (hw : Steps (s.2 6) w) (hwK : w.length ≤ x.m + x.n) {Q : ST → ℕ → Prop}
    (hQ : ∀ s', After s s' → s'.2 4 = s.2 4 →
      (s'.1 6 : ℤ) - s'.1 7 = ∑ a ∈ temps x.m x.n, change w a → Q s' (w.length + 1)) :
    Ok h x.env countC s Q := by
  have hf := hS.fits
  exec [countC]
  refine ok_for w.length (fun k τ s' => After s s' ∧ s'.2 4 = s.2 4 ∧ s'.1 2 = k ∧ τ = k ∧
    s'.1 6 + s'.1 7 ≤ k ∧
    (s'.1 6 : ℤ) - s'.1 7 = ∑ a ∈ temps x.m x.n, change (w.take k) a) (by omega) ?_ ?_ ?_ ?_
  · rintro k τ s' ⟨h1, -, h2, -⟩
    exact ⟨h2, trivial, h1.r5.trans hl⟩
  · rintro k τ s' hk ⟨h1, h2, h3, rfl, h4, h5⟩
    have h6 := hw.entry τ hk
    have hd := code_lt w[τ]
    have hh := code_half w[τ]
    have hb := code_back w[τ]
    have hm : w[τ].1 ∈ temps x.m x.n ↔ ¬ (w[τ].1 : ℕ) < x.m := by simp [temps]
    have hdlt := w[τ].1.isLt
    -- What one pass does.
    refine Ok.mono (Q := fun s'' t => t = 0 ∧ After s' s'' ∧ s''.2 4 = s'.2 4 ∧ s''.1 2 = τ ∧
      s''.1 6 + s''.1 7 ≤ τ + 1 ∧ (s''.1 6 : ℤ) - s''.1 7 = (s'.1 6 : ℤ) - s'.1 7 +
        (if w[τ].1 ∈ temps x.m x.n then (if w[τ].2 then 1 else -1) else 0)) ?_ ?_
    · have key : ∀ Q' : ST → ℕ → Prop, (∀ s'' t, t = 0 ∧ After s' s'' ∧ s''.2 4 = s'.2 4 ∧
          s''.1 2 = τ ∧ s''.1 6 + s''.1 7 ≤ τ + 1 ∧ (s''.1 6 : ℤ) - s''.1 7 = (s'.1 6 : ℤ) - s'.1 7 +
            (if w[τ].1 ∈ temps x.m x.n then (if w[τ].2 then 1 else -1) else 0) → Q' s'' t) →
          Ok h x.env (.seq (.set 8 (.get 6 (.reg 2))) <| .ite (.half (.reg 8)) mE .skip <|
            .ite (dbl (.half (.reg 8))) (.reg 8) (.set 7 (.add (.reg 7) (.num 1)))
              (.set 6 (.add (.reg 6) (.num 1)))) s' Q' := by
        intro Q' g
        exec [h3, h1.a6, hw.length, h6, hh]
        refine ⟨by omega, fun h7 => g _ _ ⟨rfl, ⟨⟨by upd, by upd, rfl, rfl, rfl⟩, by upd, rfl, rfl, rfl⟩,
          rfl, by upd; exact h3, by upd; omega, ?_⟩, fun h7 => ⟨by omega, fun h8 => ⟨by omega,
          g _ _ ⟨rfl, ⟨⟨by upd, by upd, rfl, rfl, rfl⟩, by upd, rfl, rfl, rfl⟩, rfl, by upd; exact h3,
            by upd; omega, ?_⟩⟩, fun h8 => ⟨by omega, g _ _ ⟨rfl, ⟨⟨by upd, by upd, rfl, rfl, rfl⟩,
            by upd, rfl, rfl, rfl⟩, rfl, by upd; exact h3, by upd; omega, ?_⟩⟩⟩⟩
        · upd
          rw [ite_eq_right fun g => hm.1 g h7, add_zero]
        · upd
          rw [ite_eq_left (hm.2 h7), hb.1 (by rw [hh]; exact h8)]
          push_cast
          ring
        · upd
          have h9 : w[τ].2 = true :=
            Bool.eq_true_of_not_eq_false fun g => h8 (by rw [← hh]; exact hb.2 g)
          rw [ite_eq_left (hm.2 h7), h9]
          push_cast
          simp only [ite_true]
          ring
      exact key _ fun _ _ g => g
    · rintro s'' t ⟨rfl, g1, g2, g3, g4, g5⟩
      refine ⟨g3, (h1.trans g1).trans (after_setReg _ _), g2.trans h2, setReg_self _ _ _, rfl, g4, ?_⟩
      rw [take_succ' hk, sum_step, ← h5]
      exact g5
  · refine ⟨⟨⟨by simp only [setReg]; upd, by simp only [setReg]; upd, rfl, rfl, rfl⟩,
      by simp only [setReg]; upd, rfl, rfl, rfl⟩, rfl, by simp only [setReg]; upd, rfl,
      by simp only [setReg]; upd; omega, ?_⟩
    simp only [setReg]
    upd
    simp [change]
  · rintro τ s' ⟨h1, h2, -, rfl, -, h5⟩
    rw [List.take_length] at h5
    exact hQ s' h1 h2 h5

/-- The amounts change by `σ` on the steps forward and by `-σ` on the steps backward. -/
theorem push_ok (hS : Stat x h e nx) {s : ST} {w : List (Fin (x.m + x.n) × Bool)}
    (hl : s.1 5 = w.length) (hw : Steps (s.2 6) w) (hnd : (arcs w).Nodup)
    (h4 : (s.2 4).length = x.m + x.n) (hpos : ∀ a ∈ arcs w, 0 < (s.2 4).getD a 0)
    (hbd : ∀ a : Fin (x.m + x.n), (s.2 4).getD a 0 + 1 < 2 ^ h) {c c' : CM} {σ : ℤ}
    (hc : (c = incC ∧ c' = decC ∧ σ = 1) ∨ (c = decC ∧ c' = incC ∧ σ = -1)) {Q : ST → ℕ → Prop}
    (hQ : ∀ s', After s s' → (s'.2 4).length = x.m + x.n →
      (∀ a : Fin (x.m + x.n), ((s'.2 4).getD a 0 : ℤ) = (s.2 4).getD a 0 + σ * change w a) →
      Q s' (w.length + 1)) :
    Ok h x.env (pushC c c') s Q := by
  have hf := hS.fits
  have hwK := length_le_of_nodup hnd
  have hstep : ∀ (b : Bool) {s' : ST} {v : ℕ} {a : Fin (x.m + x.n)} {Q' : ST → ℕ → Prop},
      s'.1 8 / 2 = a → (s'.2 4).length = x.m + x.n → (s'.2 4).getD a 0 = v → 0 < v → v + 1 < 2 ^ h →
      (∀ v' : ℕ, (v' : ℤ) = v + (if b then 1 else -1) → Q' (setArr s' 4 a v') 0) →
      Ok h x.env (if b then incC else decC) s' Q' := by
    intro b s' v a Q' g1 g2 g3 g4 g5 g6
    have := a.isLt
    cases b
    · simp only [Bool.false_eq_true, ite_false] at g6 ⊢
      have g7 := g6 (v - 1) (by omega)
      simp only [setArr] at g7
      exec [decC, g1, g2, g3]
      exact ⟨this, this, g7⟩
    · simp only [ite_true] at g6 ⊢
      have g7 := g6 (v + 1) (by push_cast; ring)
      simp only [setArr] at g7
      exec [incC, g1, g2, g3]
      exact ⟨⟨this, by omega⟩, this, g7⟩
  refine ok_for w.length (fun k τ s' => After s s' ∧ s'.1 2 = k ∧ τ = k ∧
    (s'.2 4).length = x.m + x.n ∧
    ∀ a : Fin (x.m + x.n), ((s'.2 4).getD a 0 : ℤ) = (s.2 4).getD a 0 + σ * change (w.take k) a)
    (by omega) ?_ ?_ ?_ ?_
  · rintro k τ s' ⟨h1, h2, -⟩
    exact ⟨h2, trivial, h1.r5.trans hl⟩
  · rintro k τ s' hk ⟨h1, h3, rfl, h5, h6⟩
    have h7 := hw.entry τ hk
    have hh := code_half w[τ]
    have hb := code_back w[τ]
    have hd := code_lt w[τ]
    have hdlt := w[τ].1.isLt
    -- The arc of this step has not changed so far.
    have hmem : w[τ].1 ∈ arcs w := List.mem_map_of_mem (List.getElem_mem hk)
    have hnew : w[τ].1 ∉ arcs (w.take τ) := by
      have h8 : (arcs (w.take (τ + 1))).Nodup := by
        rw [arcs, List.map_take]
        exact hnd.sublist (List.take_sublist _ _)
      rw [take_succ' hk, arcs_append, List.nodup_append'] at h8
      exact fun h9 => h8.2.2 h9 (List.mem_singleton_self _)
    have hv : (s'.2 4).getD (w[τ].1 : ℕ) 0 = (s.2 4).getD (w[τ].1 : ℕ) 0 := by
      have := h6 w[τ].1
      rw [change_eq_zero _ hnew, mul_zero, add_zero] at this
      exact_mod_cast this
    refine Ok.mono (Q := fun s'' t => t = 0 ∧ After s' s'' ∧ s''.1 2 = τ ∧
      (s''.2 4).length = x.m + x.n ∧ ∀ a : Fin (x.m + x.n), ((s''.2 4).getD a 0 : ℤ) =
        (s.2 4).getD a 0 + σ * change (w.take (τ + 1)) a) ?_ ?_
    · -- What one step does.
      have key : ∀ b : Bool, (if b then (1 : ℤ) else -1) = σ * (if w[τ].2 then 1 else -1) →
          ∀ Q' : ST → ℕ → Prop, (∀ s'' t, t = 0 ∧ After s' s'' ∧ s''.1 2 = τ ∧
            (s''.2 4).length = x.m + x.n ∧ (∀ a : Fin (x.m + x.n), ((s''.2 4).getD a 0 : ℤ) =
              (s.2 4).getD a 0 + σ * change (w.take (τ + 1)) a) → Q' s'' t) →
          Ok h x.env (if b then incC else decC) (Function.update s'.1 8 (code w[τ]), s'.2) Q' := by
        intro b hσb Q' g
        refine hstep b (by upd; exact hh) h5 hv (hpos _ hmem) (hbd _) fun v' hv' => g _ _ ⟨rfl, ?_⟩
        simp only [setArr]
        refine ⟨⟨⟨by upd, by upd, by upd, by upd, by upd⟩, by upd, by upd, by upd, by upd⟩,
          by upd; exact h3, by upd; rw [List.length_set, h5], fun a => ?_⟩
        upd
        rw [getD_set (by rw [h5]; exact hdlt), take_succ' hk, change_append]
        by_cases ha : a = w[τ].1
        · subst ha
          rw [ite_eq_left rfl, ite_eq_left rfl, hv', change_eq_zero _ hnew, hσb]
          ring
        · rw [ite_eq_right (Fin.val_ne_of_ne ha), ite_eq_right (Ne.symm ha), add_zero]
          exact h6 a
      have all : ∀ Q' : ST → ℕ → Prop, (∀ s'' t, t = 0 ∧ After s' s'' ∧ s''.1 2 = τ ∧
            (s''.2 4).length = x.m + x.n ∧ (∀ a : Fin (x.m + x.n), ((s''.2 4).getD a 0 : ℤ) =
              (s.2 4).getD a 0 + σ * change (w.take (τ + 1)) a) → Q' s'' t) →
          Ok h x.env (.seq (.set 8 (.get 6 (.reg 2))) <|
            .ite (dbl (.half (.reg 8))) (.reg 8) c' c) s' Q' := by
        intro Q' g
        exec [h3, h1.a6, hw.length, h7, hh]
        refine ⟨by omega, by omega, fun g0 => ?_, fun g0 => ?_⟩
        · have g1 := hb.1 (by rw [hh]; exact g0)
          rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact key false (by simp [g1]) Q' g
          · exact key true (by simp [g1]) Q' g
        · have g1 := Bool.eq_true_of_not_eq_false fun g' => g0 (by rw [← hh]; exact hb.2 g')
          rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact key true (by simp [g1]) Q' g
          · exact key false (by simp [g1]) Q' g
      exact all _ fun _ _ g => g
    · rintro s'' t ⟨rfl, g1, g2, g3, g4⟩
      exact ⟨g2, (h1.trans g1).trans (after_setReg _ _), setReg_self _ _ _, rfl, g3, g4⟩
  · refine ⟨⟨⟨by simp only [setReg]; upd, by simp only [setReg]; upd, rfl, rfl, rfl⟩,
      by simp only [setReg]; upd, rfl, rfl, rfl⟩, by simp only [setReg]; upd, rfl, h4, fun a => ?_⟩
    simp [setReg, change]
  · rintro τ s' ⟨h1, -, rfl, h5, h6⟩
    rw [List.take_length] at h6
    exact hQ s' h1 h5 h6

end EulerProgram

end MinCostFlowRandomizedNearLinear
