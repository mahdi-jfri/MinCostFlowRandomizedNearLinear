module

public import MinCostFlowRandomizedNearLinear.Program.Rules.Comp

/-!
# Reading and storing blocks of cells

The number of cells of a block is fixed, so a block is read or stored in constant time.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y : Type*} {k l m : ℕ}

/-- One program after another. The second one gets only the result of the first one. -/
theorem Comp.seq {R : X → (Fin k → ℕ) → Memory.State → Prop}
    {M : X → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop}
    {R' : Y → (Fin l → ℕ) → Memory.State → Prop}
    {N : Y → (Fin l → ℕ) → Memory.State → (Fin m → ℕ) → Memory.State → Prop}
    {Q : X → (Fin k → ℕ) → Memory.State → (Fin m → ℕ) → Memory.State → Prop}
    {size time time₂ : X → ℕ} {size' time' : Y → ℕ}
    (hp : Comp R M size time) (hq : Comp R' N size' time')
    (h : ∀ x v s a s', R x v s → M x v s a s' → ∃ y, R' y a s' ∧
      size' y ≤ size x ∧ time' y ≤ time₂ x ∧ ∀ b s'', N y a s' b s'' → Q x v s b s'') :
    Comp R Q size (fun x => time x + time₂ x) := by
  refine Comp.bind hp (hq.reindex (Fin.natAdd k)) fun x v s a s' hx hM => ?_
  obtain ⟨y, h1, h2, h3, h4⟩ := h x v s a s' hx hM
  have : Fin.append v a ∘ Fin.natAdd k = a := funext fun i => Fin.append_right v a i
  exact ⟨y, by rwa [this], h2, h3, fun b s'' hb => h4 b s'' (by rwa [this] at hb)⟩

/-- Forget sums of constant times. -/
theorem Comp.const_time {R : X → (Fin k → ℕ) → Memory.State → Prop}
    {Q : X → (Fin k → ℕ) → Memory.State → (Fin l → ℕ) → Memory.State → Prop} {size time : X → ℕ}
    (h : Comp R Q size time) (K : ℕ) (ht : ∀ x, time x ≤ K) : Comp R Q size (fun _ => 0) :=
  h.conseq (K + 1) fun x v s hx => ⟨x, hx, fun _ _ h => h, by nlinarith [Nat.zero_le (K * size x)],
    (ht x).trans (by omega)⟩

/-- Compute several numbers one after another. -/
theorem Comp.vector {R : X → (Fin k → ℕ) → Memory.State → Prop} {size : X → ℕ} {n : ℕ}
    {h : Fin n → (Fin k → ℕ) → Memory.State → ℕ}
    (H : ∀ j, Comp R (fun _ v s (v' : Fin 1 → ℕ) s' => v' 0 = h j v s ∧ s' = s) size (fun _ => 0)) :
    Comp R (fun _ v s v' s' => (∀ j, v' j = h j v s) ∧ s' = s) size (fun _ => 0) := by
  induction n with
  | zero =>
    exact (Comp.glue size _ (fun i _ => i.elim0) (fun i _ => i.elim0) (P := fun _ => True) 0
      (fun i => i.elim0) (fun _ _ _ _ => trivial) fun _ _ _ _ i => i.elim0).post (fun _ _ _ h => h)
        fun _ _ _ _ _ _ h => ⟨fun j => j.elim0, h.2⟩
  | succ n ih =>
    have h₁ := ih fun j => H j.castSucc
    have h₂ := (H (Fin.last n)).reindex (Fin.castAdd n)
    have h₃ : Comp (X := X) (fun _ _ _ => True) (fun _ v s v' s' =>
        v' = (fun i => v (Fin.lastCases (Fin.natAdd (k + n) (0 : Fin 1))
          (fun j : Fin n => Fin.castAdd 1 (Fin.natAdd k j)) i)) ∧ s' = s) size (fun _ => 0) :=
      Comp.glue size _ (fun i v => v _) (fun i v => v _) (P := fun _ => True) 0
        (fun i => .proj _ fun _ _ => le_rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ hv _ _ => hv _
    have h₄ : Comp (fun x v s => R x (v ∘ Fin.castAdd n) s) (fun x v s v' s' =>
        (∀ i : Fin n, v' i.castSucc = v (Fin.natAdd k i)) ∧
          v' (Fin.last n) = h (Fin.last n) (v ∘ Fin.castAdd n) s ∧ s' = s) size (fun _ => 0) := by
      refine (Comp.bind (time₂ := fun _ => 0) h₂ h₃ ?_).const_time 0 fun _ => le_rfl
      rintro x v s a s' hx ⟨ha, rfl⟩
      refine ⟨x, trivial, le_rfl, le_rfl, ?_⟩
      rintro b s'' ⟨rfl, rfl⟩
      refine ⟨fun i => ?_, ?_, rfl⟩
      · dsimp only
        rw [Fin.lastCases_castSucc, Fin.append_left]
      · dsimp only
        rw [Fin.lastCases_last, Fin.append_right, ha]
    refine (Comp.bind (time₂ := fun _ => 0) h₁ h₄ ?_).const_time 0 fun _ => le_rfl
    rintro x v s a s' hx ⟨ha, rfl⟩
    have : Fin.append v a ∘ Fin.castAdd n = v := funext fun i => Fin.append_left v a i
    refine ⟨x, by rwa [this], le_rfl, le_rfl, ?_⟩
    rintro b s'' ⟨h1, h2, rfl⟩
    refine ⟨fun j => ?_, rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [h2, this]
    · rw [h1, Fin.append_right, ha]

/-- Read the `n` cells from the address `addr v` on. -/
theorem Comp.readBlock {R : X → (Fin k → ℕ) → Memory.State → Prop} {size : X → ℕ} (n : ℕ)
    (addr : (Fin k → ℕ) → ℕ) {P : (Fin k → ℕ) → Prop}
    (haddr : ∀ bound : (Fin k → ℕ) → ℕ, (∀ v, P v → addr v ≤ bound v) →
      GlueComputable wordOps addr P bound)
    (hP : ∀ x v s, R x v s → P v) (h : ∀ x v s, R x v s → addr v + n ≤ s.frontier) :
    Comp R (fun _ v s v' s' => (∀ j : Fin n, v' j = s.mem (addr v + j)) ∧ s' = s) size
      (fun _ => 0) := by
  refine Comp.vector (h := fun j v s => s.mem (addr v + j)) fun j => ?_
  have h₁ : Comp R (fun _ v s (v' : Fin 1 → ℕ) s' => v' = (fun _ => addr v + j) ∧ s' = s) size
      (fun _ => 0) := by
    refine Comp.glue size _ (fun _ v => addr v + j) (fun _ v => addr v + j) 0
      (fun _ => glue_add (haddr _ fun _ _ => Nat.le_add_right _ _)
        (.const _ fun _ _ => Nat.le_add_left _ _) fun _ _ => le_rfl) hP ?_
    intro x v s w _ hx _ hw _
    have := h x v s hx
    exact hw.frontier_fits.of_le (by omega)
  have h₂ := Comp.read (X := X) (R := fun x v s => v 0 < s.frontier) size (fun _ => 0) (0 : Fin 1)
    fun _ _ _ h => h
  refine (Comp.seq (time₂ := fun _ => 0) h₁ h₂ ?_).const_time 0 fun _ => le_rfl
  rintro x v s a s' hx ⟨rfl, rfl⟩
  refine ⟨x, ?_, le_rfl, le_rfl, ?_⟩
  · have := h x v s' hx
    dsimp only
    omega
  · rintro b s'' ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Write the first `n` registers to the cells from the address in the last register on. -/
theorem Comp.writeBlock {size : X → ℕ} (n : ℕ) (hn : n ≤ k) :
    Comp (X := X) (fun _ v s => v (Fin.last k) + n ≤ s.frontier)
      (fun _ v s (_ : Fin 0 → ℕ) s' => s'.frontier = s.frontier ∧
        (∀ (j : ℕ) (hj : j < n), s'.mem (v (Fin.last k) + j) = v ⟨j, by omega⟩) ∧
        ∀ a, a < v (Fin.last k) → s'.mem a = s.mem a) size (fun _ => 0) := by
  induction n with
  | zero =>
    refine (Comp.glue size _ (fun i _ => i.elim0) (fun i _ => i.elim0) (P := fun _ => True) 0
      (fun i => i.elim0) (fun _ _ _ _ => trivial) fun _ _ _ _ i => i.elim0).post (fun _ _ _ h => h) ?_
    rintro _ _ _ _ _ _ ⟨-, rfl⟩
    exact ⟨rfl, fun j hj => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    have h₁ : Comp (X := X) (fun _ v s => v (Fin.last k) + (n + 1) ≤ s.frontier)
        (fun _ v s (v' : Fin 1 → ℕ) s' => v' = (fun _ => v (Fin.last k) + n) ∧ s' = s) size
        (fun _ => 0) := by
      refine Comp.glue size _ (fun _ v => v (Fin.last k) + n) (fun _ v => v (Fin.last k) + n)
        (P := fun _ => True) 0
        (fun _ => glue_add (.proj _ fun _ _ => Nat.le_add_right _ _)
          (.const _ fun _ _ => Nat.le_add_left _ _) fun _ _ => le_rfl) (fun _ _ _ _ => trivial) ?_
      intro x v s w _ hx _ hw _
      exact hw.frontier_fits.of_le (by omega)
    have h₂ := Comp.write (X := X) (k := k + 1 + 1)
      (R := fun x v s => v (Fin.natAdd (k + 1) 0) < s.frontier) size (fun _ => 0)
      (Fin.natAdd (k + 1) 0) (Fin.castAdd 1 (⟨n, by omega⟩ : Fin (k + 1))) fun _ _ _ h => h
    have h₃ : Comp (X := X) (fun _ v s => v (Fin.last k) + (n + 1) ≤ s.frontier)
        (fun _ v s (_ : Fin 0 → ℕ) s' =>
          s' = ⟨Function.update s.mem (v (Fin.last k) + n) (v ⟨n, by omega⟩), s.frontier⟩) size
        (fun _ => 0) := by
      refine (Comp.bind (time₂ := fun _ => 0) h₁ h₂ ?_).const_time 0 fun _ => le_rfl
      rintro x v s a s' hx ⟨rfl, rfl⟩
      refine ⟨x, ?_, le_rfl, le_rfl, ?_⟩
      · rw [Fin.append_right]
        omega
      · rintro b s'' h
        rwa [Fin.append_right, Fin.append_left] at h
    refine (Comp.bind (time₂ := fun _ => 0) ((ih (by omega)).post (R' := fun _ v s =>
      v (Fin.last k) + (n + 1) ≤ s.frontier) (fun _ _ _ h => by omega) fun _ _ _ _ _ _ h => h)
      (h₃.reindex (Fin.castAdd 0)) ?_).const_time 0 fun _ => le_rfl
    rintro x v s a s' hx ⟨g1, g2, g3⟩
    have : Fin.append v a ∘ Fin.castAdd 0 = v := funext fun i => Fin.append_left v a i
    rw [this]
    refine ⟨x, by omega, le_rfl, le_rfl, ?_⟩
    rintro b s'' rfl
    refine ⟨g1, fun j hj => ?_, fun a ha => ?_⟩
    · by_cases h : j = n
      · subst h
        exact Function.update_self _ _ _
      · refine (Function.update_of_ne (by omega) _ _).trans (g2 j (by omega))
    · exact (Function.update_of_ne (by omega) _ _).trans (g3 a ha)

/-- Store all registers in new cells and return the address of the first one. -/
theorem Comp.store {size : X → ℕ} :
    Comp (X := X) (k := k) (fun _ _ _ => True)
      (fun _ v s (v' : Fin 1 → ℕ) s' => v' 0 = s.frontier ∧ s'.frontier = s.frontier + k ∧
        (∀ j : Fin k, s'.mem (s.frontier + j) = v j) ∧ ∀ a < s.frontier, s'.mem a = s.mem a) size
      (fun _ => 0) := by
  have h₁ : Comp (X := X) (k := k) (fun _ _ _ => True)
      (fun _ _ s (v' : Fin 1 → ℕ) s' => v' = (fun _ => k) ∧ s' = s) size (fun _ => 0) :=
    Comp.glue size _ (fun _ _ => k) (fun _ _ => k) (P := fun _ => True) k
      (fun _ => .const _ fun _ _ => le_rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ h => h
  have h₂ := Comp.alloc (X := X) (R := fun _ v _ => v 0 = k) size (fun _ => 0) (0 : Fin 1) k
    fun _ _ _ h => h.le
  have h₃ : Comp (X := X) (k := k) (fun _ _ _ => True)
      (fun _ _ s (v' : Fin 1 → ℕ) s' => v' = (fun _ => s.frontier) ∧ s' = ⟨s.mem, s.frontier + k⟩) size
      (fun _ => 0) := by
    refine (Comp.seq (time₂ := fun _ => 0) h₁ h₂ ?_).const_time 0 fun _ => le_rfl
    rintro x v s a s' hx ⟨rfl, rfl⟩
    exact ⟨x, rfl, le_rfl, le_rfl, fun b s'' h => h⟩
  have h₄ := (Comp.writeBlock (X := X) (k := k) (size := size) k le_rfl)
  have h₅ : Comp (X := X) (k := k + 1) (fun _ v s => v (Fin.last k) + k ≤ s.frontier)
      (fun _ v s (v' : Fin 1 → ℕ) s' => v' 0 = v (Fin.last k) ∧ s'.frontier = s.frontier ∧
        (∀ j : Fin k, s'.mem (v (Fin.last k) + j) = v j.castSucc) ∧
        ∀ a < v (Fin.last k), s'.mem a = s.mem a) size (fun _ => 0) := by
    have h₆ : Comp (X := X) (k := k + 1 + 0) (fun _ _ _ => True)
        (fun _ v s (v' : Fin 1 → ℕ) s' => v' = (fun _ => v (Fin.castAdd 0 (Fin.last k))) ∧ s' = s) size
        (fun _ => 0) :=
      Comp.glue size _ (fun _ v => v _) (fun _ v => v _) (P := fun _ => True) 0
        (fun i => .proj _ fun _ _ => le_rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ hv _ _ => hv _
    refine (Comp.bind (time₂ := fun _ => 0) h₄ h₆ ?_).const_time 0 fun _ => le_rfl
    rintro x v s a s' hx ⟨g1, g2, g3⟩
    refine ⟨x, trivial, le_rfl, le_rfl, ?_⟩
    rintro b s'' ⟨rfl, rfl⟩
    exact ⟨Fin.append_left v a _, g1, fun j => g2 j j.2, g3⟩
  refine (Comp.bind (time₂ := fun _ => 0) h₃ h₅ ?_).const_time 0 fun _ => le_rfl
  rintro x v s a s' hx ⟨rfl, rfl⟩
  have e1 : Fin.append v (fun _ : Fin 1 => s.frontier) (Fin.last k) = s.frontier :=
    Fin.append_right v _ (0 : Fin 1)
  rw [e1]
  refine ⟨x, le_rfl, le_rfl, le_rfl, ?_⟩
  rintro b s'' ⟨g0, g1, g2, g3⟩
  exact ⟨g0, g1, fun j => (g2 j).trans (Fin.append_left v _ j), g3⟩

end MinCostFlowRandomizedNearLinear
