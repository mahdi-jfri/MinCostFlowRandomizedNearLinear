module

public import MinCostFlowRandomizedNearLinear.Program.Rules.Block
public import MinCostFlowRandomizedNearLinear.Program.Rules.While

/-!
# Linked lists

The rules never overwrite a cell, so a program cannot fill an array in several passes of a loop. It builds
a linked list instead, by adding entries at the front (`push`), and copies the linked list into an array at
the end (`freeze`).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y : Type*}

/-- The memory `s` stores the linked list `l` with first address `p`, below the address `b`. An entry is
stored with the address of the next entry after it. Every entry lies below the entry before it. -/
def ChainAt (B : Layout Y) (s : Memory.State) : List Y → ℕ → ℕ → Prop
  | [], _, _ => True
  | y :: l, p, b => p + (B.words + 1) ≤ b ∧ B.Holds y (fun j => s.mem (p + j)) s ∧
      ChainAt B s l (s.mem (p + B.words)) p

theorem ChainAt.mono {B : Layout Y} {s s' : Memory.State} (he : Extends s s') :
    ∀ {l : List Y} {p b : ℕ}, b ≤ s.frontier → ChainAt B s l p b → ChainAt B s' l p b
  | [], _, _, _, _ => trivial
  | y :: l, p, b, hb, h => by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, (B.mono h2 he).cast fun j => he.mem_eq _ (by have := j.isLt; omega), ?_⟩
    rw [he.mem_eq _ (by omega)]
    exact ChainAt.mono he (by omega) h3

theorem ChainAt.mono_bound {B : Layout Y} {s : Memory.State} {l : List Y} {p b b' : ℕ} (hb : b ≤ b')
    (h : ChainAt B s l p b) : ChainAt B s l p b' := by
  cases l with
  | nil => trivial
  | cons y l => exact ⟨h.1.trans hb, h.2⟩

theorem ChainAt.length_le {B : Layout Y} {s : Memory.State} :
    ∀ {l : List Y} {p b : ℕ}, ChainAt B s l p b → l.length ≤ b
  | [], _, _, _ => Nat.zero_le _
  | y :: l, p, b, h => by
    have := ChainAt.length_le h.2.2
    have := h.1
    rw [List.length_cons]
    omega

/-- A list stored as a linked list: its first address and its length. -/
def Layout.chain (B : Layout Y) : Layout (List Y) where
  words := 2
  Holds l v s := v 1 = l.length ∧ ChainAt B s l (v 0) s.frontier
  mono h hs := ⟨h.1, (h.2.mono hs le_rfl).mono_bound hs.frontier_le⟩

/-- Add an entry at the front of a linked list. -/
theorem Computes.push (B : Layout Y) (size : Y × List Y → ℕ) :
    Computes (B.prod B.chain) B.chain (fun x => x.1 :: x.2) (fun _ => True) size (fun _ => 0) := by
  suffices h : Comp (k := B.words + 2) (l := 2) (fun x v s => True ∧ (B.prod B.chain).Holds x v s)
      (fun x _ s v' s' => B.chain.Holds (x.1 :: x.2) v' s' ∧ Extends s s') size (fun _ => 0) from
    Comp.toComputes h
  let ptr : Fin (B.words + 2) := Fin.natAdd B.words (0 : Fin 2)
  let len : Fin (B.words + 2) := Fin.natAdd B.words (1 : Fin 2)
  have h₁ := (Comp.store (X := Y × List Y) (k := B.words + 1) (size := size)).reindex
    (Fin.lastCases ptr (fun j => Fin.castAdd 2 j) : Fin (B.words + 1) → Fin (B.words + 2))
  have h₂ : Comp (X := Y × List Y) (k := B.words + 2 + 1)
      (fun _ v s => v (Fin.castAdd 1 len) + 1 ≤ s.frontier)
      (fun _ v s (v' : Fin 2 → ℕ) s' =>
        v' = (fun i => ![v (Fin.natAdd (B.words + 2) (0 : Fin 1)), v (Fin.castAdd 1 len) + 1] i) ∧
          s' = s) size (fun _ => 0) := by
    refine Comp.glue size _
      (fun i v => ![v (Fin.natAdd (B.words + 2) (0 : Fin 1)), v (Fin.castAdd 1 len) + 1] i)
      (fun i v => ![v (Fin.natAdd (B.words + 2) (0 : Fin 1)), v (Fin.castAdd 1 len) + 1] i)
      (P := fun _ => True) 0 ?_ (fun _ _ _ _ => trivial) ?_
    · refine Fin.forall_fin_two.mpr ⟨.proj _ fun _ _ => le_rfl, ?_⟩
      exact glue_add (.proj _ fun _ _ => Nat.le_add_right _ _) (.const _ fun _ _ => Nat.le_add_left _ _)
        fun _ _ => le_rfl
    · intro x v s w i hx hv hw _
      revert i
      exact Fin.forall_fin_two.mpr ⟨hv _, hw.frontier_fits.of_le hx⟩
  refine (Comp.bind (time₂ := fun _ => 0) (h₁.post (R' := fun x v s => True ∧
    (B.prod B.chain).Holds x v s) (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ h => h) h₂
    ?_).const_time 0 fun _ => le_rfl
  rintro ⟨y, l⟩ v s a s' ⟨-, hB, hl, hc⟩ ⟨g1, g2, g3, g4⟩
  have hl : v len = l.length := hl
  have hc : ChainAt B s l (v ptr) s.frontier := hc
  have hlen := hc.length_le
  have he : Extends s s' := ⟨by omega, g4⟩
  have e1 : Fin.append v a (Fin.castAdd 1 len) = l.length := (Fin.append_left v a _).trans hl
  have e2 : Fin.append v a (Fin.natAdd (B.words + 2) (0 : Fin 1)) = s.frontier :=
    (Fin.append_right v a _).trans g1
  refine ⟨(y, l), (congrArg (· + 1) e1).le.trans (by omega), le_rfl, le_rfl, ?_⟩
  rintro b s'' ⟨rfl, rfl⟩
  refine ⟨⟨congrArg (· + 1) e1, ?_⟩, he⟩
  refine (congrArg (fun p => ChainAt B s'' (y :: l) p s''.frontier) e2).mpr ?_
  have g5 : ∀ j : Fin B.words, s''.mem (s.frontier + j) = v (Fin.castAdd 2 j) := fun j =>
    (g3 j.castSucc).trans (congrArg v (Fin.lastCases_castSucc (motive := fun _ => Fin (B.words + 2)) j))
  have g6 : s''.mem (s.frontier + B.words) = v ptr :=
    (g3 (Fin.last B.words)).trans
      (congrArg v (Fin.lastCases_last (motive := fun _ => Fin (B.words + 2))))
  refine ⟨by simpa using g2.ge, (B.mono hB he).cast g5, ?_⟩
  rw [g6]
  exact hc.mono he le_rfl

/-- The state of `freeze`: the array starts at the old frontier and holds the entries `x.2.1`, and the
entries `x.2.2` are still to be copied. The registers are the first address of the array, the address in
the linked list, the number of copied entries, and the number of all entries. -/
def FreezeInv (B : Layout Y) (x : Memory.State × List Y × List Y) (v : Fin 4 → ℕ) (s : Memory.State) :
    Prop :=
  v 0 = x.1.frontier ∧ ChainAt B s x.2.2 (v 1) x.1.frontier ∧ v 2 = x.2.1.length ∧
    v 3 = x.2.1.length + x.2.2.length ∧ Extends x.1 s ∧
    s.frontier = x.1.frontier + x.2.1.length * B.words ∧
    ∀ (i : ℕ) (hi : i < x.2.1.length),
      B.Holds x.2.1[i] (fun j => s.mem (x.1.frontier + i * B.words + j)) s

theorem FreezeInv.cells {B : Layout Y} {d : List Y} {φ : ℕ} {s s' : Memory.State} (he : Extends s s')
    (hs : φ + d.length * B.words ≤ s.frontier)
    (h : ∀ (i : ℕ) (hi : i < d.length), B.Holds d[i] (fun j => s.mem (φ + i * B.words + j)) s)
    (i : ℕ) (hi : i < d.length) : B.Holds d[i] (fun j => s'.mem (φ + i * B.words + j)) s' := by
  refine (B.mono (h i hi) he).cast fun j => he.mem_eq _ ?_
  have h1 : (i + 1) * B.words ≤ d.length * B.words := Nat.mul_le_mul_right _ hi
  have h2 := j.isLt
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- One pass of `freeze`: copy one entry. -/
theorem freeze_step (B : Layout Y) :
    Comp (fun x v s => FreezeInv B x v s ∧ test (.lt 2 3) v)
      (fun x _ _ v' s' => FreezeInv B (x.1, x.2.1 ++ x.2.2.take 1, x.2.2.drop 1) v' s')
      (fun _ => 0) (fun _ => 0) := by
  have hne : ∀ x v s, FreezeInv B x v s ∧ test (.lt 2 3) v → ∃ y r, x.2.2 = y :: r := by
    rintro ⟨s₀, d, r⟩ v s ⟨h, ht⟩
    have ht : v 2 < v 3 := ht
    cases r with
    | nil => have h2 := h.2.2.1; have h3 := h.2.2.2.1; simp at h2 h3; omega
    | cons y r => exact ⟨y, r, rfl⟩
  have h₁ := Comp.readBlock (size := fun _ => 0) (R := fun x v s => FreezeInv B x v s ∧ test (.lt 2 3) v)
    (B.words + 1) (fun v => v 1) (P := fun _ => True) (fun _ hb => .proj 1 hb)
    (fun _ _ _ _ => trivial) (by
      intro x v s h
      obtain ⟨y, r, hr⟩ := hne x v s h
      have h1 := h.1.2.1
      rw [hr] at h1
      exact h1.1.trans h.1.2.2.2.2.1.frontier_le)
  have h₂ := (Comp.store (X := Memory.State × List Y × List Y) (k := B.words) (size := fun _ => 0)).reindex
    (fun j => Fin.natAdd 4 j.castSucc : Fin B.words → Fin (4 + (B.words + 1)))
  let old : Fin 4 → Fin (4 + (B.words + 1) + 1) := fun i => Fin.castAdd 1 (Fin.castAdd _ i)
  let next : Fin (4 + (B.words + 1) + 1) := Fin.castAdd 1 (Fin.natAdd 4 (Fin.last B.words))
  have h₃ : Comp (X := Memory.State × List Y × List Y) (k := 4 + (B.words + 1) + 1)
      (fun _ v _ => v (old 2) < v (old 3))
      (fun _ v s (v' : Fin 4 → ℕ) s' =>
        v' = (fun i => ![v (old 0), v next, v (old 2) + 1, v (old 3)] i) ∧ s' = s)
      (fun _ => 0) (fun _ => 0) := by
    refine Comp.glue _ _ (fun i v => ![v (old 0), v next, v (old 2) + 1, v (old 3)] i)
      (fun i v => ![v (old 0), v next, v (old 2) + 1, v (old 3)] i)
      (P := fun _ => True) 0 ?_ (fun _ _ _ _ => trivial) ?_
    · intro i
      fin_cases i
      · exact .proj _ fun _ _ => le_rfl
      · exact .proj _ fun _ _ => le_rfl
      · exact glue_add (.proj _ fun _ _ => Nat.le_add_right _ _)
          (.const _ fun _ _ => Nat.le_add_left _ _) fun _ _ => le_rfl
      · exact .proj _ fun _ _ => le_rfl
    · intro x v s w i hx hv hw _
      fin_cases i
      · exact hv _
      · exact hv _
      · exact (hv (old 3)).of_le hx
      · exact hv _
  -- store the entry and return the new registers
  have h₄ : Comp (X := Memory.State × List Y × List Y) (k := 4 + (B.words + 1))
      (fun _ v _ => v (Fin.castAdd (B.words + 1) (2 : Fin 4)) < v (Fin.castAdd (B.words + 1) (3 : Fin 4)))
      (fun _ v s (v' : Fin 4 → ℕ) s' => v' 0 = v (Fin.castAdd (B.words + 1) (0 : Fin 4)) ∧
        v' 1 = v (Fin.natAdd 4 (Fin.last B.words)) ∧
        v' 2 = v (Fin.castAdd (B.words + 1) (2 : Fin 4)) + 1 ∧
        v' 3 = v (Fin.castAdd (B.words + 1) (3 : Fin 4)) ∧
        s'.frontier = s.frontier + B.words ∧
        (∀ j : Fin B.words, s'.mem (s.frontier + j) = v (Fin.natAdd 4 j.castSucc)) ∧
        ∀ a < s.frontier, s'.mem a = s.mem a) (fun _ => 0) (fun _ => 0) := by
    refine (Comp.bind (time₂ := fun _ => 0) (h₂.post (fun _ _ _ _ => trivial)
      fun _ _ _ _ _ _ h => h) h₃ ?_).const_time 0 fun _ => le_rfl
    rintro x v s a s' hx ⟨g1, g2, g3, g4⟩
    have eo : ∀ i, Fin.append v a (old i) = v (Fin.castAdd (B.words + 1) i) := fun i => Fin.append_left v a _
    have en : Fin.append v a next = v (Fin.natAdd 4 (Fin.last B.words)) := Fin.append_left v a _
    refine ⟨x, by rw [eo, eo]; exact hx, le_rfl, le_rfl, ?_⟩
    rintro b s'' ⟨rfl, rfl⟩
    rw [eo, eo, eo, en]
    exact ⟨rfl, rfl, rfl, rfl, g2, g3, g4⟩
  refine (Comp.bind (time₂ := fun _ => 0) h₁ h₄ ?_).const_time 0 fun _ => le_rfl
  rintro ⟨s₀, d, r⟩ v s a s' h ⟨ha, rfl⟩
  obtain ⟨y, r, rfl⟩ : ∃ y r', r = y :: r' := hne _ v s' h
  obtain ⟨⟨h0, ⟨c1, c2, c3⟩, h2, h3, he, hf, hd⟩, ht⟩ := h
  dsimp only at h0 c1 c2 c3 h2 h3 he hf hd
  have eo : ∀ i, Fin.append v a (Fin.castAdd (B.words + 1) i) = v i := fun i => Fin.append_left v a i
  have en : ∀ i, Fin.append v a (Fin.natAdd 4 i) = s'.mem (v 1 + i) := fun i =>
    (Fin.append_right v a i).trans (ha i)
  refine ⟨(s₀, d, y :: r), by rw [eo, eo]; exact ht, le_rfl, le_rfl, ?_⟩
  rintro b t ⟨k0, k1, k2, k3, k4, k5, k6⟩
  rw [eo] at k0 k2 k3
  rw [en] at k1
  have het : Extends s' t := ⟨by omega, k6⟩
  have hlen : (d ++ List.take 1 (y :: r)).length = d.length + 1 := by simp
  refine ⟨k0.trans h0, ?_, k2.trans (by rw [h2, hlen]), k3.trans (by rw [h3, hlen]; simp; omega),
    he.trans het, by dsimp only; rw [k4, hf, hlen, Nat.succ_mul]; omega, ?_⟩
  · change ChainAt B t r (b 1) s₀.frontier
    rw [k1]
    exact ChainAt.mono het he.frontier_le (c3.mono_bound (b' := s₀.frontier) (by omega))
  · intro i hi
    dsimp only at hi ⊢
    by_cases hid : i < d.length
    · have := FreezeInv.cells het hf.ge hd i hid
      simpa only [List.getElem_append_left hid] using this
    · obtain rfl : i = d.length := by omega
      have hy : (d ++ List.take 1 (y :: r))[d.length] = y := by simp
      rw [hy, ← hf]
      exact (B.mono c2 het).cast fun j => by rw [k5, en]; rfl

/-- Copy a linked list into an array. -/
theorem Computes.freeze (B : Layout Y) (size : List Y → ℕ) :
    Computes B.chain B.list id (fun _ => True) size List.length := by
  refine Comp.toComputes ?_
  have hloop := Comp.loop (R := FreezeInv B) (.lt 2 3)
    (fun x => (x.1, x.2.1 ++ x.2.2.take 1, x.2.2.drop 1)) (fun x => (x.1, x.2.1 ++ x.2.2, []))
    (T := fun x => x.2.2.length) (by
      rintro ⟨s₀, d, r⟩ v s s' ⟨h0, h1, h2, h3, he, hf, hd⟩ g1 g2
      have hs : Extends s s' := ⟨g1.ge, g2⟩
      exact ⟨h0, h1.mono hs he.frontier_le, h2, h3, he.trans hs, g1.trans hf,
        FreezeInv.cells hs hf.ge hd⟩) (freeze_step B) (by
      rintro ⟨s₀, d, r⟩ v s h ht
      have ht : v 2 < v 3 := ht
      have h2 := h.2.2.1
      have h3 := h.2.2.2.1
      dsimp only at h2 h3
      refine ⟨by dsimp only; rw [List.append_assoc, List.take_append_drop], le_rfl, ?_⟩
      simp only [List.length_drop]
      omega) (by
      rintro ⟨s₀, d, r⟩ v s h ht
      have ht : ¬ v 2 < v 3 := ht
      have h2 := h.2.2.1
      have h3 := h.2.2.2.1
      dsimp only at h2 h3
      obtain rfl : r = [] := List.length_eq_zero_iff.mp (by omega)
      simp)
  -- the first registers
  have h₁ : Comp (X := List Y) (k := 2) (fun _ _ _ => True)
      (fun _ _ s (v' : Fin 1 → ℕ) s' => v' = (fun _ => 0) ∧ s' = s) (fun _ => 0) (fun _ => 0) :=
    Comp.glue _ _ (fun _ _ => 0) (fun _ _ => 0) (P := fun _ => True) 0
      (fun _ => .const _ fun _ _ => le_rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ h => h
  have h₂ := Comp.alloc (X := List Y) (k := 3) (R := fun _ v _ => v 2 = 0) (fun _ => 0) (fun _ => 0) 2 0
    fun _ _ _ h => h.le
  have h₃ : Comp (X := List Y) (k := 3 + 1) (fun _ _ _ => True)
      (fun _ v s (v' : Fin 4 → ℕ) s' => v' = (fun i => v (![3, 0, 2, 1] i)) ∧ s' = s)
      (fun _ => 0) (fun _ => 0) :=
    Comp.glue _ _ (fun i v => v (![3, 0, 2, 1] i)) (fun i v => v (![3, 0, 2, 1] i))
      (P := fun _ => True) 0 (fun _ => .proj _ fun _ _ => le_rfl) (fun _ _ _ _ => trivial)
      fun _ _ _ _ _ _ hv _ _ => hv _
  have h₄ : Comp (X := List Y) (k := 3) (fun _ v _ => v 2 = 0)
      (fun _ v s (v' : Fin 4 → ℕ) s' => v' = ![s.frontier, v 0, 0, v 1] ∧ s' = s)
      (fun _ => 0) (fun _ => 0) := by
    refine (Comp.bind (time₂ := fun _ => 0) h₂ h₃ ?_).const_time 0 fun _ => le_rfl
    rintro l v s a s' hx ⟨rfl, rfl⟩
    refine ⟨l, trivial, le_rfl, le_rfl, ?_⟩
    rintro b s'' ⟨rfl, rfl⟩
    refine ⟨funext fun i => ?_, by rw [hx]; rfl⟩
    fin_cases i
    · exact Fin.append_right v _ (0 : Fin 1)
    · exact Fin.append_left v _ (0 : Fin 3)
    · exact (Fin.append_left v _ (2 : Fin 3)).trans hx
    · exact Fin.append_left v _ (1 : Fin 3)
  have h₅ : Comp (X := List Y) (k := 2) (fun _ _ _ => True)
      (fun _ v s (v' : Fin 4 → ℕ) s' => v' = ![s.frontier, v 0, 0, v 1] ∧ s' = s)
      (fun _ => 0) (fun _ => 0) := by
    refine (Comp.bind (time₂ := fun _ => 0) h₁ h₄ ?_).const_time 0 fun _ => le_rfl
    rintro l v s a s' hx ⟨rfl, rfl⟩
    refine ⟨l, Fin.append_right v _ (0 : Fin 1), le_rfl, le_rfl, ?_⟩
    rintro b s'' ⟨rfl, rfl⟩
    have e0 : Fin.append v (fun _ : Fin 1 => 0) 0 = v 0 := Fin.append_left v _ (0 : Fin 2)
    have e1 : Fin.append v (fun _ : Fin 1 => 0) 1 = v 1 := Fin.append_left v _ (1 : Fin 2)
    rw [e0, e1]
    exact ⟨rfl, rfl⟩
  -- the result
  have h₆ : Comp (X := List Y) (k := 4) (fun _ _ _ => True)
      (fun _ v s (v' : Fin 2 → ℕ) s' => v' = (fun i => v (![0, 3] i)) ∧ s' = s)
      (fun _ => 0) (fun _ => 0) :=
    Comp.glue _ _ (fun i v => v (![0, 3] i)) (fun i v => v (![0, 3] i)) (P := fun _ => True) 0
      (fun _ => .proj _ fun _ _ => le_rfl) (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ hv _ _ => hv _
  have h₇ : Comp (X := Memory.State × List Y) (k := 4) (fun x v s => FreezeInv B (x.1, [], x.2) v s)
      (fun x _ _ (v' : Fin 2 → ℕ) s' => B.list.Holds x.2 v' s' ∧ Extends x.1 s') (fun _ => 0)
      (fun x => x.2.length + 0) := by
    refine Comp.seq (time := fun x => x.2.length) (time₂ := fun _ => 0) (hloop.conseq 1
      (R' := fun (x : Memory.State × List Y) v s => FreezeInv B (x.1, [], x.2) v s)
      (Q' := fun x _ _ v' s' => FreezeInv B (x.1, x.2, []) v' s') (size' := fun _ => 0)
      fun x v s h => ⟨_, h, fun _ _ h => h, by omega, by dsimp only; omega⟩) h₆ ?_
    rintro ⟨s₀, l⟩ v s a s' hx ⟨g0, -, -, g3, ge, gf, gd⟩
    refine ⟨l, trivial, le_rfl, le_rfl, ?_⟩
    rintro b s'' ⟨rfl, rfl⟩
    dsimp only at g0 g3 gf gd
    refine ⟨⟨g3, ?_, ?_⟩, ge⟩
    · change a 0 + l.length * B.words ≤ s''.frontier
      rw [g0]
      exact gf.ge
    · intro i hi
      change B.Holds l[i] (fun j => s''.mem (a 0 + i * B.words + j)) s''
      rw [g0]
      exact gd i hi
  refine (Comp.seq (X := List Y) (size := fun _ => 0) (time₂ := List.length)
    (R := fun l v s => True ∧ B.chain.Holds l v s)
    (h₅.post (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ h => h) h₇ ?_).conseq 1 fun l v s h =>
      ⟨l, h, fun _ _ h => h, Nat.zero_le _, by omega⟩
  rintro l v s a s' ⟨-, hl, hc⟩ ⟨rfl, rfl⟩
  refine ⟨(s', l), ⟨rfl, hc, rfl, ?_, ⟨le_rfl, fun _ _ => rfl⟩, by simp, fun i hi => ?_⟩, le_rfl,
    le_rfl, fun b s'' h => h⟩
  · simpa using hl
  · simp at hi

end MinCostFlowRandomizedNearLinear
