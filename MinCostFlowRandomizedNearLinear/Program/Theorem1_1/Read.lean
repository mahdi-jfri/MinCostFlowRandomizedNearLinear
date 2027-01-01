module

public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Attempt

/-!
# Reading the prepared data

The programs that read the data of Algorithm 2, and the test whether the root arcs carry flow.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Theorem1_1

open Cslib.WordRAM

/-- The time of one attempt, up to a constant factor. -/
def attemptTime (P : Prepared) : ℕ :=
  P.A.k * P.A.h ^ 10 + P.arcs.length + P.A.k + P.A.h

/-! ## Reading the stored data -/

theorem readN (dom : StoredInstance → Prop) (size : StoredInstance → ℕ) :
    Computes StoredInstance.layout .nat (fun A => A.n) dom size (fun _ => 0) :=
  .rewire _ (fun _ => (0 : Fin 6)) fun _ _ _ _ h => h.1

theorem readK (dom : StoredInstance → Prop) (size : StoredInstance → ℕ) :
    Computes StoredInstance.layout .nat (fun A => A.k) dom size (fun _ => 0) :=
  .rewire _ (fun _ => (3 : Fin 6)) fun _ _ _ _ h => h.2.2.1.1

theorem readA (dom : Prepared → Prop) (size : Prepared → ℕ) :
    Computes Prepared.layout StoredInstance.layout (fun P => P.A) dom size (fun _ => 0) :=
  .rewire _ (fun i : Fin 6 => (Fin.natAdd 1 (Fin.castAdd 4 i) : Fin (1 + (6 + 4))))
    fun _ _ _ _ h => h.2.1

theorem readBalanced (dom : Prepared → Prop) (size : Prepared → ℕ) :
    Computes Prepared.layout .bool (fun P => P.balanced) dom size (fun _ => 0) :=
  .rewire _ (fun _ => (0 : Fin 11)) fun _ _ _ _ h => h.1

theorem readH (dom : Prepared → Prop) (size : Prepared → ℕ) :
    Computes Prepared.layout .nat (fun P => P.A.h) dom size (fun _ => 0) :=
  .rewire _ (fun _ => (2 : Fin 11)) fun _ _ _ _ h => h.2.1.2.1

/-! ## The number of random bits -/

theorem attemptBits_program (dom : Prepared → Prop) :
    Computes Prepared.layout .nat attemptBits dom Prepared.size attemptTime := by
  have h₁ : Computes Prepared.layout .nat (fun P => loopBits P.A.h)
      (fun P => dom P ∧ P.balanced = true) Prepared.size attemptTime :=
    comp' loopBits_program (readH _ _) 1 (fun _ _ => trivial)
      (fun P _ => by dsimp only [id, Prepared.size]; omega)
      fun P _ => by dsimp only [id, attemptTime]; omega
  refine le_ ((readBalanced dom Prepared.size).ite h₁
    (le_ (num Prepared.layout 0 _ _) fun _ _ => Nat.zero_le _)) fun _ _ => by omega

/-! ## After the check -/

theorem rootFree_program : Computes (StoredInstance.layout.prod Layout.nat.list) .bool rootFree
    (fun x => x.1.IsStored ∧ x.2.length = x.1.k) (fun x => x.1.h) (fun x => x.1.k) := by
  let dom : StoredInstance × List ℕ → Prop := fun x => x.1.IsStored ∧ x.2.length = x.1.k
  let sz : StoredInstance × List ℕ → ℕ := fun x => x.1.h
  have hA := fst StoredInstance.layout Layout.nat.list dom sz
  have hk : Computes (StoredInstance.layout.prod Layout.nat.list) .nat (fun x => x.1.k) dom sz
      (fun _ => 0) :=
    (readK (fun _ => True) (fun _ => 0)).comp hA (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have hn : Computes (StoredInstance.layout.prod Layout.nat.list) .nat (fun x => x.1.n) dom sz
      (fun _ => 0) :=
    (readN (fun _ => True) (fun _ => 0)).comp hA (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have hsz : ∀ x, dom x → Nat.size x.1.k ≤ x.1.h + 1 ∧ Nat.size x.1.n ≤ x.1.h + 1 ∧
      Nat.size (x.1.n + x.1.n) ≤ x.1.h + 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := stored_bounds hx.1
    exact ⟨h2, (Nat.size_le_size (by omega)).trans h2, (Nat.size_le_size h1).trans h2⟩
  have h2n : Computes (StoredInstance.layout.prod Layout.nat.list) .nat (fun x => x.1.n + x.1.n) dom sz
      (fun _ => 0) :=
    comp' computes_add (hn.pair hn) 2 (fun _ _ => trivial)
      (fun x hx => by have := hsz x hx; dsimp only [bits₂, sz]; omega) fun _ _ => by omega
  have hsub : Computes (StoredInstance.layout.prod Layout.nat.list) .nat
      (fun x => x.1.k - (x.1.n + x.1.n)) dom sz (fun _ => 0) :=
    comp' computes_sub (hk.pair h2n) 2 (fun _ _ => trivial)
      (fun x hx => by have := hsz x hx; dsimp only [bits₂, sz]; omega) fun _ _ => by omega
  have hdrop : Computes (StoredInstance.layout.prod Layout.nat.list) Layout.nat.list
      (fun x => x.2.drop (x.1.k - (x.1.n + x.1.n))) dom sz (fun _ => 0) :=
    comp' (Computes.drop .nat (fun _ => 0)) ((snd StoredInstance.layout Layout.nat.list dom sz).pair hsub)
      1 (fun x hx => by have := hx.2; dsimp only; omega) (fun _ _ => Nat.zero_le _) fun _ _ => by omega
  have h := comp' (t := fun x => x.1.k) (allZero (fun _ => 0)) hdrop 1 (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun x hx => by
      have := hx.2
      rw [List.length_drop]
      omega
  exact h

/-- The flow and the prices, stored with the prepared data. -/
abbrev pairLayout : Layout (Prepared × List ℕ × List ℤ) :=
  Prepared.layout.prod (Layout.nat.list.prod Layout.int.list)

/-- A flow and prices that passed the check. -/
def Checked (x : Prepared × List ℕ × List ℤ) : Prop :=
  (x.1.IsStored ∧ x.1.A.IsPair x.2.1 x.2.2) ∧ checkF (x.1.A, x.2) = true

theorem h_le_size (P : Prepared) : P.A.h ≤ P.size := Nat.le_add_right _ _

theorem readPairA (dom : Prepared × List ℕ × List ℤ → Prop) :
    Computes pairLayout StoredInstance.layout (fun x => x.1.A) dom (fun x => x.1.size) (fun _ => 0) :=
  (readA (fun _ => True) (fun _ => 0)).comp (fst Prepared.layout _ dom _) (fun _ _ => trivial)
    fun _ _ => Nat.zero_le _

theorem readFlow (dom : Prepared × List ℕ × List ℤ → Prop) :
    Computes pairLayout Layout.nat.list (fun x => x.2.1) dom (fun x => x.1.size) (fun _ => 0) :=
  (fst Layout.nat.list Layout.int.list (fun _ => True) (fun _ => 0)).comp (snd Prepared.layout _ dom _)
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _

theorem readPrices (dom : Prepared × List ℕ × List ℤ → Prop) :
    Computes pairLayout Layout.int.list (fun x => x.2.2) dom (fun x => x.1.size) (fun _ => 0) :=
  (snd Layout.nat.list Layout.int.list (fun _ => True) (fun _ => 0)).comp (snd Prepared.layout _ dom _)
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _

end Theorem1_1

end MinCostFlowRandomizedNearLinear
