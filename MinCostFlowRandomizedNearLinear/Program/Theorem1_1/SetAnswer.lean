module

public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Read

/-!
# The answer that is a vertex set
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Theorem1_1

open Cslib.WordRAM

/-- The answer that is a vertex set. -/
theorem setAnswer_program : Computes pairLayout (Layout.output id)
    (fun x => [2] ++ (reachedF (x.1.A, x.2.1)).map Bool.toNat)
    (fun x => Checked x ∧ rootFree (x.1.A, x.2.1) = false) (fun x => x.1.size)
    (fun x => attemptTime x.1) := by
  let dom : Prepared × List ℕ × List ℤ → Prop := fun x =>
    Checked x ∧ rootFree (x.1.A, x.2.1) = false
  have hlen : ∀ x, dom x → ((reachedF (x.1.A, x.2.1)).map Bool.toNat).length ≤ attemptTime x.1 := by
    rintro ⟨P, f, q⟩ ⟨⟨⟨hP, hfq⟩, hc⟩, hr⟩
    have h1 := (stored_bounds (isStored_A hP)).1
    obtain ⟨n, m, J, num, hn, hJ, hP⟩ := hP
    have h2 := (reached_spec hn hJ hP hfq.f_length).1
    have h3 := hP.stored.n_eq
    rw [List.length_map]
    dsimp only [attemptTime] at *
    omega
  have h₁ : Computes pairLayout Layout.bool.list (fun x => reachedF (x.1.A, x.2.1)) dom
      (fun x => x.1.size) (fun x => attemptTime x.1) :=
    comp' reachedSet_program.choose_spec.2 ((readPairA dom).pair (readFlow dom)) 1
      (fun x hx => ⟨isStored_A hx.1.1.1, hx.1.1.2.f_length, hx.1.1.2.f_le⟩)
      (fun x _ => by have := h_le_size x.1; dsimp only; omega)
      fun _ _ => by dsimp only [attemptTime]; omega
  have h₂ : Computes pairLayout Layout.nat.list (fun x => (reachedF (x.1.A, x.2.1)).map Bool.toNat)
      dom (fun x => x.1.size) (fun x => attemptTime x.1) :=
    comp' (boolWords (fun _ => True) (fun _ => 0)) h₁ 1 (fun _ _ => trivial)
      (fun _ _ => Nat.zero_le _) fun _ _ => by omega
  have h₃ := append_ (le_ (t := fun x : Prepared × List ℕ × List ℤ => attemptTime x.1)
    (single (num pairLayout 2 dom _))
    fun _ _ => Nat.zero_le _) h₂ fun x hx => by
      have := hlen x hx
      rw [List.length_singleton]
      omega
  exact output_ h₃ fun x hx => by
    have := hlen x hx
    rw [List.length_append, List.length_singleton]
    omega

end Theorem1_1

end MinCostFlowRandomizedNearLinear
