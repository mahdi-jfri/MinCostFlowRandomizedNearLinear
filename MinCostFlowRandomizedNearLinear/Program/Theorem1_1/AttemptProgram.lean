module

public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.FlowAnswer
public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.SetAnswer

/-!
# The program of one attempt

The paragraph "Time of one attempt" in the proof of Theorem 1.1, for the part after the preparation.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Theorem1_1

open Cslib.WordRAM

theorem answer_program : Computes pairLayout (Layout.output id) answer Checked (fun x => x.1.size)
    (fun x => attemptTime x.1) := by
  have h₁ : Computes pairLayout .bool (fun x => rootFree (x.1.A, x.2.1)) Checked
      (fun x => x.1.size) (fun x => attemptTime x.1) :=
    comp' rootFree_program ((readPairA Checked).pair (readFlow Checked)) 1
      (fun x hx => ⟨isStored_A hx.1.1, hx.1.2.f_length⟩)
      (fun x _ => by have := h_le_size x.1; dsimp only; omega)
      fun _ _ => by dsimp only [attemptTime]; omega
  exact (h₁.ite flowAnswer_program setAnswer_program).weaken 2 (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => by omega) fun _ _ => by omega

theorem finish_program : Computes pairLayout (Layout.output (id : List ℕ → List ℕ)).option finish
    (fun x => x.1.IsStored ∧ x.1.A.IsPair x.2.1 x.2.2) (fun x => x.1.size)
    (fun x => attemptTime x.1) := by
  let dom : Prepared × List ℕ × List ℤ → Prop := fun x =>
    x.1.IsStored ∧ x.1.A.IsPair x.2.1 x.2.2
  have h₁ : Computes pairLayout .bool (fun x => checkF (x.1.A, x.2)) dom (fun x => x.1.size)
      (fun x => attemptTime x.1) :=
    comp' check_program.choose_spec.2 ((readPairA dom).pair (snd Prepared.layout _ dom _)) 1
      (fun x hx => ⟨isStored_A hx.1, hx.2⟩)
      (fun x _ => by have := h_le_size x.1; dsimp only; omega)
      fun _ _ => by dsimp only [attemptTime]; omega
  exact (h₁.ite (some_ answer_program) (le_ (none_ _ _ _ _) fun _ _ => Nat.zero_le _)).weaken 2
    (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

/-- The steps after Algorithm 1. -/
theorem round_program : Computes (Prepared.layout.prod Layout.int.list)
    (Layout.output (id : List ℕ → List ℕ)).option
    (fun x => (roundF (x.1.A, x.2)).bind fun y => finish (x.1, y))
    (fun x => x.1.IsStored ∧ x.1.A.IsPrices x.2) (fun x => x.1.size) (fun x => attemptTime x.1) := by
  let dom : Prepared × List ℤ → Prop := fun x => x.1.IsStored ∧ x.1.A.IsPrices x.2
  have hA : Computes (Prepared.layout.prod Layout.int.list) StoredInstance.layout (fun x => x.1.A) dom
      (fun x => x.1.size) (fun _ => 0) :=
    (readA (fun _ => True) (fun _ => 0)).comp (fst Prepared.layout _ dom _) (fun _ _ => trivial)
      fun _ _ => Nat.zero_le _
  have h₁ : Computes (Prepared.layout.prod Layout.int.list)
      (Layout.nat.list.prod Layout.int.list).option (fun x => roundF (x.1.A, x.2)) dom
      (fun x => x.1.size) (fun x => attemptTime x.1) :=
    comp' prop_4_19.choose_spec.2 (hA.pair (snd Prepared.layout _ dom _)) 1
      (fun x hx => ⟨isStored_A hx.1, hx.2.toIsPriceList⟩)
      (fun x _ => by have := h_le_size x.1; dsimp only; omega)
      fun x _ => by
        have : x.1.A.k * x.1.A.h ≤ x.1.A.k * x.1.A.h ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
        dsimp only [attemptTime]
        omega
  let dom' : (Prepared × List ℤ) × List ℕ × List ℤ → Prop := fun x =>
    x.1.1.IsStored ∧ x.1.1.A.IsPair x.2.1 x.2.2
  have h₂ : Computes ((Prepared.layout.prod Layout.int.list).prod (Layout.nat.list.prod Layout.int.list))
      Prepared.layout (fun x => x.1.1) dom' (fun x => x.1.1.size) (fun _ => 0) :=
    (fst Prepared.layout Layout.int.list (fun _ => True) (fun _ => 0)).comp (fst _ _ dom' _)
      (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have h₃ : Computes ((Prepared.layout.prod Layout.int.list).prod (Layout.nat.list.prod Layout.int.list))
      (Layout.output (id : List ℕ → List ℕ)).option (fun x => finish (x.1.1, x.2)) dom'
      (fun x => x.1.1.size) (fun x => attemptTime x.1.1) :=
    comp' finish_program (h₂.pair (snd _ _ dom' _)) 1 (fun _ hx => hx)
      (fun _ _ => by dsimp only; omega) fun _ _ => by dsimp only; omega
  refine (bindOption (t := fun x : Prepared × List ℤ => attemptTime x.1) h₁ h₃ ?_).weaken 2
    (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega
  rintro ⟨P, p⟩ ⟨⟨n, m, J, num, hn, hJ, hP⟩, hp⟩ ⟨f, q⟩ h
  exact ⟨⟨n, m, J, num, hn, hJ, hP⟩, ((round_spec hn hJ hP hp).1 f q h).1⟩

/-- One attempt, when the net inflows sum to zero. -/
theorem loop_program : Computes (Prepared.layout.prod .bits)
    (Layout.output (id : List ℕ → List ℕ)).option
    (fun x => (loopF (x.1.A, x.2)).bind fun p => (roundF (x.1.A, p)).bind fun y => finish (x.1, y))
    (fun x => x.1.IsStored ∧ x.2.length = loopBits x.1.A.h) (fun x => x.1.size)
    (fun x => attemptTime x.1) := by
  let dom : Prepared × List Bool → Prop := fun x => x.1.IsStored ∧ x.2.length = loopBits x.1.A.h
  have hA : Computes (Prepared.layout.prod .bits) StoredInstance.layout (fun x => x.1.A) dom
      (fun x => x.1.size) (fun _ => 0) :=
    (readA (fun _ => True) (fun _ => 0)).comp (fst Prepared.layout _ dom _) (fun _ _ => trivial)
      fun _ _ => Nat.zero_le _
  have h₁ : Computes (Prepared.layout.prod .bits) Layout.int.list.option
      (fun x => loopF (x.1.A, x.2)) dom (fun x => x.1.size) (fun x => attemptTime x.1) :=
    comp' lemma_4_14.choose_spec.2.2 (hA.pair (snd Prepared.layout _ dom _)) 1
      (fun x hx => ⟨isStored_A hx.1, hx.2⟩)
      (fun x _ => by have := h_le_size x.1; dsimp only; omega)
      fun _ _ => by dsimp only [attemptTime]; omega
  let dom' : (Prepared × List Bool) × List ℤ → Prop := fun x =>
    x.1.1.IsStored ∧ x.1.1.A.IsPrices x.2
  have h₂ : Computes ((Prepared.layout.prod .bits).prod Layout.int.list)
      Prepared.layout (fun x => x.1.1) dom' (fun x => x.1.1.size) (fun _ => 0) :=
    (fst Prepared.layout .bits (fun _ => True) (fun _ => 0)).comp (fst _ _ dom' _)
      (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have h₃ : Computes ((Prepared.layout.prod .bits).prod Layout.int.list)
      (Layout.output (id : List ℕ → List ℕ)).option
      (fun x => (roundF (x.1.1.A, x.2)).bind fun y => finish (x.1.1, y)) dom'
      (fun x => x.1.1.size) (fun x => attemptTime x.1.1) :=
    comp' round_program (h₂.pair (snd _ _ dom' _)) 1 (fun _ hx => hx)
      (fun _ _ => by dsimp only; omega) fun _ _ => by dsimp only; omega
  refine (bindOption (t := fun x : Prepared × List Bool => attemptTime x.1) h₁ h₃ ?_).weaken 2
    (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega
  rintro ⟨P, β⟩ ⟨hP, hβ⟩ p h
  exact ⟨hP, lemma_4_14.choose_spec.1 P.A β (isStored_A hP) hβ p h⟩

/-- **One attempt of Algorithm 2.** One program makes an attempt with random bits that are given. -/
theorem attempt_program : Computes (Prepared.layout.prod .bits)
    (Layout.output (id : List ℕ → List ℕ)).option attempt
    (fun x => (x.1.balanced = true → x.1.IsStored) ∧ x.2.length = attemptBits x.1)
    (fun x => x.1.size) (fun x => attemptTime x.1) := by
  let dom : Prepared × List Bool → Prop := fun x =>
    (x.1.balanced = true → x.1.IsStored) ∧ x.2.length = attemptBits x.1
  have hb : Computes (Prepared.layout.prod .bits) .bool (fun x => x.1.balanced) dom
      (fun x => x.1.size) (fun _ => 0) :=
    (readBalanced (fun _ => True) (fun _ => 0)).comp (fst Prepared.layout _ dom _)
      (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have h₁ : Computes (Prepared.layout.prod .bits) (Layout.output (id : List ℕ → List ℕ)).option
      (fun x => (loopF (x.1.A, x.2)).bind fun p => (roundF (x.1.A, p)).bind fun y => finish (x.1, y))
      (fun x => dom x ∧ x.1.balanced = true) (fun x => x.1.size) (fun x => attemptTime x.1) :=
    loop_program.weaken 1 (fun x hx => ⟨hx.1.1 hx.2, hx.1.2.trans (ite_eq_left hx.2)⟩)
      (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega
  have h₂ : Computes (Prepared.layout.prod .bits) (Layout.output (id : List ℕ → List ℕ)).option
      (fun _ => some [0]) (fun x => dom x ∧ x.1.balanced = false) (fun x => x.1.size)
      (fun x => attemptTime x.1) :=
    le_ (some_ (output_ (single (num _ 0 _ _)) fun _ _ => le_rfl)) fun _ _ => Nat.zero_le _
  exact le_ (hb.ite h₁ h₂) fun _ _ => by omega

end Theorem1_1

end MinCostFlowRandomizedNearLinear
