module

public import MinCostFlowRandomizedNearLinear.Program.Compose

/-!
# The code of a `Computes` contract

`Computes.exists_code` turns a contract into code of the machine: started in registers and memory that store
an input, the code stores the output, keeps what was stored, and changes only its own registers.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y : Type*}

theorem Computes.exists_code {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → Prop}
    {size time : X → ℕ} (h : Computes A B F dom size time) :
    ∃ (n C : ℕ) (emit : ∀ {r : ℕ}, Fin r → (Fin A.words → Fin r) →
        (Fin (B.words + n + 1) → Fin r) → Code wordOps r),
      ∀ {r : ℕ} (fr : Fin r) (src : Fin A.words → Fin r) (tmp : Fin (B.words + n + 1) → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) → (∀ j, tmp j ≠ fr) → (∀ i, src i ≠ fr) →
        ∀ (x : X) (w : ℕ) (z : Data r), dom x → A.Holds x (z.regs ∘ src) (memoryState fr z) →
          Room C (size x) (time x) w (memoryState fr z) → z.Bounded w →
          ∃ y, ExecWithin w (emit fr src tmp) z y (C * (time x + 1)) ∧ y.Bounded w ∧
            B.Holds (F x) (fun i => y.regs (tmp (Fin.castAdd (n + 1) i))) (memoryState fr y) ∧
            Extends (memoryState fr z) (memoryState fr y) ∧
            y.regs fr ≤ z.regs fr + C * (time x + 1) ∧
            ∀ i, i ≠ fr → (∀ j, tmp j ≠ i) → y.regs i = z.regs i := by
  obtain ⟨p, C₀, work, ⟨n, C₁, emit, he⟩, hrun⟩ := h
  refine ⟨n, C₀ + C₁ * (C₀ + 1), emit, ?_⟩
  intro r fr src tmp hi hd hf hs x w z hx hA hroom hz
  have hle : C₀ ≤ C₀ + C₁ * (C₀ + 1) := Nat.le_add_right _ _
  have hroom' : Room C₀ (size x) (time x) w (memoryState fr z) :=
    ⟨(Nat.mul_le_mul_right _ hle).trans hroom.1,
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _).trans_lt hroom.2⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hrun x (z.regs ∘ src) (memoryState fr z) w hx hA hroom'
    (fun i => hz.1 (src i)) (wellFormed_memoryState hz)
  obtain ⟨y, hy, hm, hout, hframe⟩ := (he fr src tmp hi hd hf hs).2 w (z.regs ∘ src) z hz rfl
    ⟨x, hx, hA, hroom'⟩ h1
  rw [← hm] at h2 h3 h4
  have hout' : (fun i => y.regs (tmp (Fin.castAdd (n + 1) i))) =
      (Memory.spec w).clientResult (memoryState fr z) (p (z.regs ∘ src)) := funext hout
  refine ⟨y, hy.mono ?_, ExecWithin.bounded hy hz, hout' ▸ h2, h3,
    h4.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _), hframe⟩
  calc C₁ * (memoryCost (p (z.regs ∘ src)) (memoryState fr z) + work (z.regs ∘ src) (memoryState fr z) + 1)
      ≤ C₁ * ((C₀ + 1) * (time x + 1)) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [Nat.add_mul]
        omega
    _ = C₁ * (C₀ + 1) * (time x + 1) := by rw [Nat.mul_assoc]
    _ ≤ (C₀ + C₁ * (C₀ + 1)) * (time x + 1) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end MinCostFlowRandomizedNearLinear
