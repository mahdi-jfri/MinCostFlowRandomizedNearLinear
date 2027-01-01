module

public import Mathlib.Data.List.GetD
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Lang

/-!
# How to check programs of the small language

`Ok h E c s Q` says that the program `c` ends when it starts in the state `s`, and that its result `s'`
and its number of steps `t` satisfy `Q s' t`. There is one rule for each construct.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

variable {r q p : ℕ} {h : ℕ} {E : Env p} {s : St r q} {Q : St r q → ℕ → Prop}

/-- The program ends, and its result and its number of steps satisfy `Q`. -/
def Ok (h : ℕ) (E : Env p) (c : Cmd r q p) (s : St r q) (Q : St r q → ℕ → Prop) : Prop :=
  ∃ s' t, Ev h E c s s' t ∧ Q s' t

theorem Ok.mono {c : Cmd r q p} {Q' : St r q → ℕ → Prop} (hc : Ok h E c s Q)
    (hQ : ∀ s' t, Q s' t → Q' s' t) : Ok h E c s Q' :=
  let ⟨s', t, h1, h2⟩ := hc
  ⟨s', t, h1, hQ _ _ h2⟩

/-- Give the final state of a program without loops. -/
theorem Ok.of {c : Cmd r q p} (S : St r q) (h1 : ∀ Q' : St r q → ℕ → Prop, Q' S 0 → Ok h E c s Q')
    (h2 : Q S 0) : Ok h E c s Q := h1 Q h2

theorem ok_skip : Ok h E .skip s Q ↔ Q s 0 := by
  constructor
  · rintro ⟨s', t, h1, h2⟩
    cases h1
    exact h2
  · exact fun h1 => ⟨_, _, .skip, h1⟩

theorem ok_set {d : Fin r} {e : Ex r q p} :
    Ok h E (.set d e) s Q ↔ e.Ok h E s ∧ Q (setReg s d (e.eval E s)) 0 := by
  constructor
  · rintro ⟨s', t, h1, h2⟩
    cases h1 with
    | set he => exact ⟨he, h2⟩
  · exact fun h1 => ⟨_, _, .set h1.1, h1.2⟩

theorem ok_put {i : Fin q} {e e' : Ex r q p} :
    Ok h E (.put i e e') s Q ↔ e.Ok h E s ∧ e'.Ok h E s ∧ e.eval E s < (s.2 i).length ∧
      Q (setArr s i (e.eval E s) (e'.eval E s)) 0 := by
  constructor
  · rintro ⟨s', t, h1, h2⟩
    cases h1 with
    | put he he' hi => exact ⟨he, he', hi, h2⟩
  · exact fun h1 => ⟨_, _, .put h1.1 h1.2.1 h1.2.2.1, h1.2.2.2⟩

theorem ok_seq {c c' : Cmd r q p} :
    Ok h E (.seq c c') s Q ↔ Ok h E c s fun s₁ t₁ => Ok h E c' s₁ fun s₂ t₂ => Q s₂ (t₁ + t₂) := by
  constructor
  · rintro ⟨s', t, h1, h2⟩
    cases h1 with
    | seq h3 h4 => exact ⟨_, _, h3, _, _, h4, h2⟩
  · rintro ⟨_, _, h3, _, _, h4, h2⟩
    exact ⟨_, _, .seq h3 h4, h2⟩

theorem ok_ite {e e' : Ex r q p} {c c' : Cmd r q p} :
    Ok h E (.ite e e' c c') s Q ↔ e.Ok h E s ∧ e'.Ok h E s ∧
      (e.eval E s < e'.eval E s → Ok h E c s Q) ∧ (¬ e.eval E s < e'.eval E s → Ok h E c' s Q) := by
  constructor
  · rintro ⟨s', t, h1, h2⟩
    cases h1 with
    | iteT he he' hc h3 => exact ⟨he, he', fun _ => ⟨_, _, h3, h2⟩, fun hn => absurd hc hn⟩
    | iteF he he' hc h3 => exact ⟨he, he', fun hn => absurd hn hc, fun _ => ⟨_, _, h3, h2⟩⟩
  · rintro ⟨he, he', h1, h2⟩
    by_cases hc : e.eval E s < e'.eval E s
    · obtain ⟨s', t, h3, h4⟩ := h1 hc
      exact ⟨s', t, .iteT he he' hc h3, h4⟩
    · obtain ⟨s', t, h3, h4⟩ := h2 hc
      exact ⟨s', t, .iteF he he' hc h3, h4⟩

/-- A loop with an invariant `I τ s`. The number `τ` is the time that the loop has used so far. The
invariant bounds it by `B`, so the loop ends. -/
theorem ok_while {e e' : Ex r q p} {c : Cmd r q p} (I : ℕ → St r q → Prop) (B : ℕ)
    (hB : ∀ τ s, I τ s → τ ≤ B) (he : ∀ τ s, I τ s → e.Ok h E s ∧ e'.Ok h E s)
    (hc : ∀ τ s, I τ s → e.eval E s < e'.eval E s → Ok h E c s fun s' t => I (τ + t + 1) s')
    (h0 : I 0 s) (hQ : ∀ τ s', I τ s' → ¬ e.eval E s' < e'.eval E s' → Q s' (τ + 1)) :
    Ok h E (.while e e' c) s Q := by
  have key : ∀ k τ s, B - τ = k → I τ s → ∃ s' t, Ev h E (.while e e' c) s s' t ∧ Q s' (τ + t) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro τ s hk hI
    by_cases hlt : e.eval E s < e'.eval E s
    · obtain ⟨s₁, t, h1, h2⟩ := hc τ s hI hlt
      have := hB _ _ h2
      obtain ⟨s₂, t', h3, h4⟩ := ih (B - (τ + t + 1)) (by omega) _ s₁ rfl h2
      refine ⟨s₂, _, .whileT (he _ _ hI).1 (he _ _ hI).2 hlt h1 h3, ?_⟩
      rwa [← Nat.add_assoc, ← Nat.add_assoc]
    · exact ⟨s, 1, .whileF (he _ _ hI).1 (he _ _ hI).2 hlt, hQ _ _ hI hlt⟩
  obtain ⟨s', t, h1, h2⟩ := key _ 0 s rfl h0
  exact ⟨s', t, h1, by rwa [Nat.zero_add] at h2⟩

/-- `for i < e do c`. -/
def forC (i : Fin r) (e : Ex r q p) (c : Cmd r q p) : Cmd r q p :=
  .seq (.set i (.num 0)) (.while (.reg i) e (.seq c (.set i (.add (.reg i) (.num 1)))))

/-- A loop with a counter `i < N`. The invariant `I k τ s` holds before pass `k`, after `τ` steps. -/
theorem ok_for {i : Fin r} {e : Ex r q p} {c : Cmd r q p} (N : ℕ) (I : ℕ → ℕ → St r q → Prop)
    (hN : N < 2 ^ h) (he : ∀ k τ s, I k τ s → s.1 i = k ∧ e.Ok h E s ∧ e.eval E s = N)
    (hc : ∀ k τ s, k < N → I k τ s →
      Ok h E c s fun s' t => s'.1 i = k ∧ I (k + 1) (τ + t + 1) (setReg s' i (k + 1)))
    (h0 : I 0 0 (setReg s i 0)) (hQ : ∀ τ s', I N τ s' → Q s' (τ + 1)) :
    Ok h E (forC i e c) s Q := by
  have key : ∀ j k τ s, k + j = N → I k τ s → ∃ s' t, Ev h E (.while (.reg i) e
      (.seq c (.set i (.add (.reg i) (.num 1))))) s s' t ∧ Q s' (τ + t) := by
    intro j
    induction j with
    | zero =>
      intro k τ s hk hI
      obtain rfl : k = N := by omega
      obtain ⟨h1, h2, h3⟩ := he _ _ _ hI
      refine ⟨s, 1, .whileF trivial h2 ?_, hQ _ _ hI⟩
      rw [h3, Ex.eval, h1]
      exact lt_irrefl _
    | succ j ih =>
      intro k τ s hk hI
      obtain ⟨h1, h2, h3⟩ := he _ _ _ hI
      obtain ⟨s₁, t, h4, h5, h6⟩ := hc k τ s (by omega) hI
      obtain ⟨s₂, t', h7, h8⟩ := ih (k + 1) _ _ (by omega) h6
      have h9 : (Ex.add (.reg i) (.num 1) : Ex r q p).eval E s₁ = k + 1 := by
        simp only [Ex.eval, h5]
      have h10 : Ev h E (.set i (.add (.reg i) (.num 1))) s₁ (setReg s₁ i (k + 1)) 0 := by
        rw [← h9]
        refine .set ⟨trivial, trivial, ?_⟩
        simp only [Ex.eval, h5]
        omega
      refine ⟨s₂, _, .whileT trivial h2 ?_ (.seq h4 h10) h7, ?_⟩
      · rw [h3, Ex.eval, h1]
        omega
      · have : τ + (t + 0 + 1 + t') = τ + t + 1 + t' := by omega
        rwa [this]
  obtain ⟨s', t, h1, h2⟩ := key N 0 0 _ (by omega) h0
  refine ⟨s', _, .seq (.set trivial) h1, ?_⟩
  exact h2

/-! ### Lists -/

/-- Two lists with the same entries. -/
theorem ext_getD {l l' : List ℕ} (h : l.length = l'.length)
    (h' : ∀ i < l.length, l.getD i 0 = l'.getD i 0) : l = l' := by
  refine List.ext_getElem h fun i h1 h2 => ?_
  have := h' i h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem getD_set {l : List ℕ} {j : ℕ} (hj : j < l.length) (i v : ℕ) :
    (l.set j v).getD i 0 = if i = j then v else l.getD i 0 := by
  by_cases hi : i = j
  · subst hi
    simp [List.getD, hj]
  · simp [List.getD, hi, Ne.symm hi]

end EulerProgram

end MinCostFlowRandomizedNearLinear
