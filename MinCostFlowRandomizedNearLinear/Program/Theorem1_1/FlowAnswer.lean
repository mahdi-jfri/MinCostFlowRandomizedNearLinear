module

public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Read

/-!
# The answer that is a flow
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Theorem1_1

open Cslib.WordRAM

/-- The answer that is a flow. -/
theorem flowAnswer_program : Computes pairLayout (Layout.output id)
    (fun x => [1] ++ (expandF (x.1, x.2.1) ++ (x.2.2.take x.1.A.n).map Signed.encode))
    (fun x => Checked x ∧ rootFree (x.1.A, x.2.1) = true) (fun x => x.1.size)
    (fun x => attemptTime x.1) := by
  let dom : Prepared × List ℕ × List ℤ → Prop := fun x =>
    Checked x ∧ rootFree (x.1.A, x.2.1) = true
  have hlen : ∀ x, dom x → (expandF (x.1, x.2.1)).length = x.1.arcs.length ∧
      x.1.A.n + x.1.A.n ≤ x.1.A.k ∧ x.1.A.n ≤ x.2.2.length := by
    rintro ⟨P, f, q⟩ ⟨⟨⟨hP, hfq⟩, hc⟩, hr⟩
    refine ⟨?_, (stored_bounds (isStored_A hP)).1, ?_⟩
    · obtain ⟨n, m, J, num, hn, hJ, hP⟩ := hP
      exact (expand_spec hn hJ hP hfq hc hr).1.trans (arcs_length hP).symm
    · have := hfq.q_length
      dsimp only at this ⊢
      omega
  have h₁ : Computes pairLayout Layout.nat.list (fun x => expandF (x.1, x.2.1)) dom
      (fun x => x.1.size) (fun x => attemptTime x.1) :=
    comp' lemma_4_21_program.choose_spec.2 ((fst Prepared.layout _ dom _).pair (readFlow dom)) 1
      (fun x hx => ⟨hx.1.1.1, hx.1.1.2.f_length, hx.1.1.2.f_le⟩)
      (fun _ _ => by dsimp only; omega) fun _ _ => by dsimp only [attemptTime]; omega
  have hn : Computes pairLayout .nat (fun x => x.1.A.n) dom (fun x => x.1.size) (fun _ => 0) :=
    (readN (fun _ => True) (fun _ => 0)).comp (readPairA dom) (fun _ _ => trivial)
      fun _ _ => Nat.zero_le _
  have h₂ : Computes pairLayout Layout.int.list (fun x => x.2.2.take x.1.A.n) dom
      (fun x => x.1.size) (fun _ => 0) :=
    comp' (Computes.take .int (fun _ => 0)) ((readPrices dom).pair hn) 1
      (fun x hx => (hlen x hx).2.2) (fun _ _ => Nat.zero_le _) fun _ _ => by omega
  have h₃ : Computes pairLayout Layout.nat.list (fun x => (x.2.2.take x.1.A.n).map Signed.encode) dom
      (fun x => x.1.size) (fun x => attemptTime x.1) :=
    comp' (intWords (fun _ => True) (fun _ => 0)) h₂ 1 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
      fun _ _ => by omega
  have hl : ∀ x, dom x → (expandF (x.1, x.2.1)).length +
      ((x.2.2.take x.1.A.n).map Signed.encode).length ≤ attemptTime x.1 := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hlen x hx
    rw [h1, List.length_map, List.length_take]
    dsimp only [attemptTime]
    omega
  have h₄ := append_ h₁ h₃ fun x hx => (hl x hx).trans (Nat.le_add_right _ _)
  have h₅ := append_ (le_ (t := fun x : Prepared × List ℕ × List ℤ => attemptTime x.1)
    (single (num pairLayout 1 dom _))
    fun _ _ => Nat.zero_le _) h₄ fun x hx => by
      have := hl x hx
      rw [List.length_append, List.length_singleton]
      omega
  exact output_ h₅ fun x hx => by
    have := hl x hx
    rw [List.length_append, List.length_append, List.length_singleton]
    omega

end Theorem1_1

end MinCostFlowRandomizedNearLinear
