module

public import Mathlib.Data.Fintype.BigOperators
public import MinCostFlowRandomizedNearLinear.Program.Attempts.Code
public import MinCostFlowRandomizedNearLinear.Program.Attempts.Setup
public import MinCostFlowRandomizedNearLinear.Program.Rules
public import MinCostFlowRandomizedNearLinear.Statement.Main

/-!
# The outermost loop

Algorithm 2 prepares some data and then makes attempts until one of them gives an answer. This file
states what such an algorithm needs, and what the final program on the randomized word RAM then does. Only
this loop draws random bits. Each attempt draws all its bits first, one after the other, into the same
cells, and then runs a deterministic program.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.DataStructure

variable {X Y S : Type*}

/-- The objects are lists of words in memory at the start of the run, in the convention of the word RAM:
their length is in cell `0` and the words follow. -/
def Layout.input (encode : X → List ℕ) : Layout X where
  words := 0
  Holds x _ s := (encode x).length + 1 ≤ s.frontier ∧
    ∀ a < (encode x).length + 1, s.mem a = (Memory.State.init (encode x)).mem a
  mono h hs := ⟨h.1.trans hs.frontier_le, fun a ha =>
    (hs.mem_eq a (ha.trans_le h.1)).trans (h.2 a ha)⟩

/-- An answer is stored as Theorem 1.1 asks: a register holds the address of the length of the list, and
the words of the list follow. -/
def Layout.output (encode : Y → List ℕ) : Layout Y where
  words := 1
  Holds y v s := v 0 + (encode y).length + 1 ≤ s.frontier ∧ outputList s.mem (v 0) = encode y
  mono {y v s s'} h hs := by
    refine ⟨h.1.trans hs.frontier_le, ?_⟩
    have hlen : s.mem (v 0) = (encode y).length := by
      rw [← h.2]; simp [outputList]
    have hcell : ∀ a ≤ (encode y).length, s'.mem (v 0 + a) = s.mem (v 0 + a) := fun a ha =>
      hs.mem_eq _ (by have := h.1; omega)
    have h0 : s'.mem (v 0) = s.mem (v 0) := by simpa using hcell 0 (Nat.zero_le _)
    rw [← h.2]
    unfold outputList
    rw [h0, hlen]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcell (1 + i) (by omega)

/-- The fraction of the lists of `R` bits for which `p` holds: the probability of `p` for uniform random
bits. -/
noncomputable def bitProb (R : ℕ) (p : List Bool → Prop) : ℝ :=
  open scoped Classical in
  ((Finset.univ.filter fun β : Fin R → Bool => p (List.ofFn β)).card : ℝ) / 2 ^ R

/-- **The outermost loop.** Suppose that one program prepares data `prepare x`, that one program computes
the number `R` of bits of an attempt from the data, and that one program makes an attempt with the data and
`R` bits. Suppose that every answer of an attempt is correct, and that an attempt gives an answer with
probability at least `3/4`. Then one program on the randomized word RAM makes attempts until it gets an
answer. It never faults, draws only single bits, reports only correct answers, and has the expected time of
`O(1)` attempts and an expected number of at most `4/3 R` random bits. -/
theorem exists_lasVegas_program {encode : X → List ℕ} {encodeAnswer : Y → List ℕ} {D : Layout S}
    {dom : X → Prop} {prepare : X → S} {R : S → ℕ} {attempt : S × List Bool → Option Y}
    {correct : X → Y → Prop} {size time : X → ℕ} {size' time' : S → ℕ}
    (hprepare : Computes (.input encode) D prepare dom size time)
    (hbits : Computes D .nat R (fun s => ∃ x, dom x ∧ s = prepare x) size' time')
    (hattempt : Computes (D.prod .bits) (Layout.output encodeAnswer).option attempt
      (fun a => (∃ x, dom x ∧ a.1 = prepare x) ∧ a.2.length = R a.1) (fun a => size' a.1)
      (fun a => time' a.1))
    (hsize : ∀ x, dom x → size' (prepare x) ≤ size x)
    (hcorrect : ∀ x, dom x → ∀ β, β.length = R (prepare x) → ∀ y, attempt (prepare x, β) = some y →
      correct x y)
    (hprob : ∀ x, dom x → 3 / 4 ≤ bitProb (R (prepare x)) fun β => (attempt (prepare x, β)).isSome) :
    ∃ (r : ℕ) (P : Program wordOps r) (C : ℕ), ∀ x, dom x → ∀ w,
      let T := time x + time' (prepare x) + R (prepare x) + (encode x).length + 1
      C * (size x + 1) ≤ w → C * T < 2 ^ w → (∀ a ∈ encode x, Fits w a) →
      RandFaultFree w P (.init (encode x)) ∧
      DrawsOnlyBits w P (.init (encode x)) ∧
      (∀ t v d, .halted v d ∈ (evalRand w P t (.init (encode x))).support →
        ∃ y, correct x y ∧ HaltedWith w (encodeAnswer y) (.halted v d : RandCfg r)) ∧
      expectedTime w P (.init (encode x)) ≤ ENNReal.ofReal (C * T) ∧
      expectedBits w P (.init (encode x)) ≤ ENNReal.ofReal (4 / 3 * R (prepare x)) := by
  classical
  obtain ⟨n₁, C₁, e₁, h₁⟩ := hprepare.exists_code
  obtain ⟨n₂, C₂, e₂, h₂⟩ := hbits.exists_code
  obtain ⟨n₃, C₃, e₃, h₃⟩ := hattempt.exists_code
  -- the registers
  obtain ⟨r, t₁, t₂, t₃, q, i₁, i₂, i₃, iq, n12, n13, n1q, n23, n2q, n3q⟩ :=
    Attempts.exists_registers (D.words + n₁ + 1) (1 + n₂ + 1) (2 + n₃ + 1) 6
  have nq : ∀ {i j}, i ≠ j → q i ≠ q j := fun h => iq.ne h
  let srcD : Fin D.words → Fin r := fun i => t₁ (Fin.castAdd (n₁ + 1) i)
  let nb : Fin r := t₂ (Fin.castAdd (n₂ + 1) (0 : Fin 1))
  let out : Fin r := t₃ (Fin.castAdd (n₃ + 1) (0 : Fin 2))
  let flag : Fin r := t₃ (Fin.castAdd (n₃ + 1) (1 : Fin 2))
  -- the registers `fr one base lim ptr v` are `q 0, …, q 5`
  let src₃ : Fin (D.words + 2) → Fin r := Fin.append srcD ![q 2, nb]
  let cp : Code wordOps r := e₁ (q 0) (fun i => Fin.elim0 (show Fin 0 from i)) t₁
  let cb : Code wordOps r := e₂ (q 0) srcD t₂
  let ca : Code wordOps r := e₃ (q 0) src₃ t₃
  let setup := Attempts.setupCode (q 0) (q 1) (q 4) (q 2) (q 3) nb cp cb
  let loop := Attempts.loopCode flag (q 0) (q 2) (q 1) (q 3) (q 4) (q 5) ca
  refine ⟨r, (Code.seq setup loop).program out, 4 * (C₁ + C₂ + C₃) + 40, ?_⟩
  intro x hx w T hw hT hfit
  set s₀ := prepare x with hs₀
  set R₀ := R s₀ with hR₀
  set len := (encode x).length with hlen
  -- the constants
  have hT1 : 1 ≤ T := Nat.le_add_left _ _
  have hTdef : T = time x + time' s₀ + R₀ + len + 1 := rfl
  have k₁ : C₁ * (time x + 1) ≤ C₁ * T := Nat.mul_le_mul_left _ (by omega)
  have k₂ : C₂ * (time' s₀ + 1) ≤ C₂ * T := Nat.mul_le_mul_left _ (by omega)
  have k₃ : C₃ * (time' s₀ + 1) ≤ C₃ * T := Nat.mul_le_mul_left _ (by omega)
  have hCT : (4 * (C₁ + C₂ + C₃) + 40) * T =
      4 * (C₁ * T) + 4 * (C₂ * T) + 4 * (C₃ * T) + 40 * T := by ring
  have hsz : ∀ C' ≤ 4 * (C₁ + C₂ + C₃) + 40, ∀ m ≤ size x, C' * (m + 1) ≤ w := fun C' h m hm =>
    (Nat.mul_le_mul h (Nat.succ_le_succ hm)).trans hw
  have hroom : 40 * T + (C₁ * T + C₂ * T + C₃ * T) < 2 ^ w := by rw [hCT] at hT; omega
  clear_value T
  have hw1 : Fits w 1 := by rw [fits_iff]; omega
  have hsize₀ : size' s₀ ≤ size x := hsize x hx
  have hdom₀ : ∃ x', dom x' ∧ s₀ = prepare x' := ⟨x, hx, rfl⟩
  -- the setup
  obtain ⟨c, z₀, hc, hsetup, hz₀⟩ : ∃ (c : ℕ) (z₀ : Data r),
      c ≤ len + 1 + C₁ * (time x + 1) + C₂ * (time' s₀ + 1) ∧
      ExecWithin w setup (.init (encode x)) z₀ (5 + C₁ * (time x + 1) + C₂ * (time' s₀ + 1)) ∧
      Attempts.Ready D s₀ R₀ c w flag (q 1) (q 2) (q 3) nb srcD z₀ := by
    have hb₀ : (Data.init (encode x) : Data r).Bounded w := Data.Bounded.init
      ⟨by rw [fits_iff]; omega, hfit⟩
    let z₁ : Data r := (Data.init (encode x)).set (q 1) 1
    let z₂ : Data r := z₁.set (q 0) len
    let z₃ : Data r := z₂.set (q 0) (len + 1)
    have hx₁ : ExecWithin (B := wordOps) w (.op (.const (q 1) 1)) (.init (encode x)) z₁ 1 :=
      ExecWithin.const hw1
    have hx₂ : ExecWithin (B := wordOps) w (.op (.load (q 0) (q 4))) z₁ z₂ 1 := by
      have := ExecWithin.load (B := wordOps) (w := w) (d := q 0) (a := q 4) (x := z₁)
      simpa [z₁, z₂, Function.update_of_ne (nq (show (4 : Fin 6) ≠ 1 by decide))] using this
    have hx₃ : ExecWithin w (.op (Attempts.addOp (q 0) (q 0) (q 1))) z₂ z₃ 1 := by
      have h0 : z₂.regs (q 0) = len := by simp [z₂]
      have h1 : z₂.regs (q 1) = 1 := by
        simp [z₁, z₂, Function.update_of_ne (nq (show (1 : Fin 6) ≠ 0 by decide))]
      have := Attempts.exec_add (w := w) (d := q 0) (i := q 0) (j := q 1) (x := z₂)
        (by rw [h0, h1, fits_iff]; omega)
      rwa [h0, h1] at this
    have hb₃ : z₃.Bounded w := hx₃.bounded (hx₂.bounded (hx₁.bounded hb₀))
    have hf₃ : z₃.regs (q 0) = len + 1 := by simp [z₃]
    have hr₃ : ∀ i, i ≠ q 0 → i ≠ q 1 → z₃.regs i = 0 := fun i h h' => by
      simp [z₁, z₂, z₃, Function.update_of_ne h, Function.update_of_ne h']
    have ho₃ : z₃.regs (q 1) = 1 := by
      simp [z₁, z₂, z₃, Function.update_of_ne (nq (show (1 : Fin 6) ≠ 0 by decide))]
    obtain ⟨y₁, hy₁, hyb₁, hyo₁, hye₁, hyf₁, hyr₁⟩ := h₁ (q 0)
      (fun i => Fin.elim0 (show Fin 0 from i)) t₁ i₁
      (fun i => Fin.elim0 (show Fin 0 from i)) (fun j => n1q j 0)
      (fun i => Fin.elim0 (show Fin 0 from i)) x w z₃ hx
      ⟨hf₃.ge, fun _ _ => rfl⟩
      ⟨hsz C₁ (by omega) _ le_rfl, by
        change z₃.regs (q 0) + _ < _
        rw [hf₃]
        omega⟩ hb₃
    rw [hf₃] at hyf₁
    obtain ⟨y₂, hy₂, hyb₂, hyo₂, hye₂, hyf₂, hyr₂⟩ := h₂ (q 0) srcD t₂ i₂
      (fun i j => n12 _ j) (fun j => n2q j 0) (fun i => n1q _ 0) s₀ w y₁ hdom₀ hyo₁
      ⟨hsz C₂ (by omega) _ hsize₀, by
        change y₁.regs (q 0) + _ < _
        omega⟩ hyb₁
    have hnb₂ : y₂.regs nb = R₀ := hyo₂
    have hkeep : ∀ i, i ≠ q 0 → (∀ j, t₁ j ≠ i) → (∀ j, t₂ j ≠ i) → y₂.regs i = z₃.regs i :=
      fun i h h' h'' => (hyr₂ i h h'').trans (hyr₁ i h h')
    have hone₂ : y₂.regs (q 1) = 1 :=
      (hkeep _ (nq (by decide)) (fun j => n1q j 1) (fun j => n2q j 1)).trans ho₃
    have hflag₂ : y₂.regs flag = 0 :=
      (hkeep _ (n3q _ 0) (fun j => n13 j _) (fun j => n23 j _)).trans (hr₃ _ (n3q _ 0) (n3q _ 1))
    have hD₂ : D.Holds s₀ (y₂.regs ∘ srcD) (Realization.memoryState (q 0) y₂) := by
      have h := D.mono hyo₁ hye₂
      have heq : y₂.regs ∘ srcD = fun i => y₁.regs (t₁ (Fin.castAdd (n₁ + 1) i)) :=
        funext fun i => hyr₂ _ (n1q _ 0) fun j => (n12 _ j).symm
      rw [heq]
      exact h
    set c := y₂.regs (q 0) with hcdef
    let y₃ : Data r := y₂.set (q 2) c
    have hx₆ : ExecWithin (B := wordOps) w (.op (.copy (q 2) (q 0))) y₂ y₃ 1 := ExecWithin.copy
    have hfitc : Fits w (c + R₀) := by rw [fits_iff]; omega
    have hx₇ : ExecWithin w (.op (Attempts.addOp (q 3) (q 2) nb)) y₃ (y₃.set (q 3) (c + R₀)) 1 := by
      have h0 : y₃.regs (q 2) = c := by simp [y₃]
      have h1 : y₃.regs nb = R₀ := by simp [y₃, nb, Function.update_of_ne (n2q _ 2)]; exact hnb₂
      have := Attempts.exec_add (w := w) (d := q 3) (i := q 2) (j := nb) (x := y₃) (by rwa [h0, h1])
      rwa [h0, h1] at this
    have hkeep' : ∀ i, i ≠ q 2 → i ≠ q 3 → (y₃.set (q 3) (c + R₀)).regs i = y₂.regs i :=
      fun i h h' => by simp [y₃, Function.update_of_ne h, Function.update_of_ne h']
    refine ⟨c, y₃.set (q 3) (c + R₀), by omega,
      (hx₁.seq (hx₂.seq (hx₃.seq (hy₁.seq (hy₂.seq (hx₆.seq hx₇)))))).mono (by omega),
      hx₇.bounded (hx₆.bounded hyb₂), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hkeep' _ (nq (by decide)) (nq (by decide)), hone₂]
    · simp [y₃, Function.update_of_ne (nq (show (2 : Fin 6) ≠ 3 by decide))]
    · simp
    · rw [hkeep' _ (n3q _ 2) (n3q _ 3), hflag₂]
    · rw [hkeep' _ (n2q _ 2) (n2q _ 3), hnb₂]
    · have heq : (y₃.set (q 3) (c + R₀)).regs ∘ srcD = y₂.regs ∘ srcD :=
        funext fun i => hkeep' _ (n1q _ 2) (n1q _ 3)
      rw [heq]
      exact hD₂
  have hfitc : Fits w (c + R₀) := by rw [fits_iff]; omega
  -- one attempt
  let Ok : ℕ → Data r → Prop := fun v d =>
    ∃ y, correct x y ∧ HaltedWith w (encodeAnswer y) (.halted v d : RandCfg r)
  let Done : Data r → Prop := fun z => z.regs flag = 1 ∧ z.regs (q 1) = 1 ∧ Ok (z.regs out) z
  have hatt : ∀ z l y, Attempts.Ready D s₀ R₀ c w flag (q 1) (q 2) (q 3) nb srcD z → l.length = R₀ →
      Attempts.Drawn w c (q 4) (q 5) z l y →
      ∃ y', ExecWithin w ca (y.set (q 0) (c + R₀)) y' (C₃ * (time' s₀ + 1)) ∧
        ((attempt (s₀, l)).isSome → Done y') ∧
        (¬(attempt (s₀, l)).isSome → Attempts.Ready D s₀ R₀ c w flag (q 1) (q 2) (q 3) nb srcD y') := by
    intro z l y hz hl hy
    set u := y.set (q 0) (c + R₀) with hu
    have hur : ∀ i, i ≠ q 0 → i ≠ q 4 → i ≠ q 5 → u.regs i = z.regs i := fun i h h' h'' => by
      rw [← hy.regs i h' h'']
      simp [hu, Function.update_of_ne h]
    have huf : u.regs (q 0) = c + R₀ := by simp [hu]
    have huD : u.regs ∘ srcD = z.regs ∘ srcD := funext fun i => hur _ (n1q _ 0) (n1q _ 4) (n1q _ 5)
    have hubase : u.regs (q 2) = c :=
      (hur _ (nq (by decide)) (nq (by decide)) (nq (by decide))).trans hz.base
    have hunb : u.regs nb = R₀ := (hur _ (n2q _ 0) (n2q _ 4) (n2q _ 5)).trans hz.nb
    have hms : Realization.memoryState (q 0) u = ⟨y.mem, c + R₀⟩ := by simp [Realization.memoryState, hu]
    have hsrcD : (fun i => (u.regs ∘ src₃) (Fin.castAdd 2 i)) = z.regs ∘ srcD := by
      rw [← huD]
      funext i
      simp [src₃]
    have hsrc0 : (u.regs ∘ src₃) (Fin.natAdd D.words 0) = c := by simp [src₃, hubase]
    have hsrc1 : (u.regs ∘ src₃) (Fin.natAdd D.words 1) = R₀ := by simp [src₃, hunb]
    have hholds : (D.prod .bits).Holds (s₀, l) (u.regs ∘ src₃) (Realization.memoryState (q 0) u) := by
      rw [hms]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine hsrcD ▸ D.mono hz.holds ⟨Nat.le_add_right _ _, fun d hd => hy.mem d hd⟩
      · exact hsrc1.trans hl.symm
      · change (u.regs ∘ src₃) (Fin.natAdd D.words 0) + l.length * 1 ≤ c + R₀
        rw [hsrc0, hl, Nat.mul_one]
      · intro i hi
        change y.mem ((u.regs ∘ src₃) (Fin.natAdd D.words 0) + i * 1 + 0) = l[i].toNat
        rw [hsrc0, Nat.mul_one, Nat.add_zero]
        exact hy.bits i hi
    have hsrc₃t : ∀ i j, src₃ i ≠ t₃ j := by
      intro i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [src₃] using n13 _ j
      · fin_cases i
        · simpa [src₃] using (n3q j 2).symm
        · simpa [src₃] using n23 _ j
    have hsrc₃f : ∀ i, src₃ i ≠ q 0 := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [src₃] using n1q _ 0
      · fin_cases i
        · simpa [src₃] using nq (show (2 : Fin 6) ≠ 0 by decide)
        · simpa [src₃] using n2q _ 0
    obtain ⟨y', hy', hyb', hyo', hye', hyf', hyr'⟩ := h₃ (q 0) src₃ t₃ i₃ hsrc₃t
      (fun j => n3q j 0) hsrc₃f (s₀, l) w u ⟨hdom₀, hl⟩ hholds
      ⟨hsz C₃ (by omega) _ hsize₀, by
        change u.regs (q 0) + C₃ * (time' s₀ + 1) < _
        rw [huf]
        omega⟩ (hy.bounded.set hfitc)
    have hkeep : ∀ i, i ≠ q 0 → i ≠ q 4 → i ≠ q 5 → (∀ j, t₃ j ≠ i) → y'.regs i = z.regs i :=
      fun i h h' h'' h3 => (hyr' i h h3).trans (hur i h h' h'')
    have hone' : y'.regs (q 1) = 1 :=
      (hkeep _ (nq (by decide)) (nq (by decide)) (nq (by decide)) fun j => n3q j 1).trans hz.one
    have hflag' : y'.regs flag = if (attempt (s₀, l)).isSome then 1 else 0 := hyo'.1
    refine ⟨y', hy', fun hsome => ⟨by rw [hflag', ite_eq_left hsome], hone', ?_⟩, fun hnone => ?_⟩
    · obtain ⟨ans, hans⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨ho1, ho2⟩ := hyo'.2 ans hans
      have ho1' : y'.regs out + (encodeAnswer ans).length + 1 ≤ y'.regs (q 0) := ho1
      refine ⟨ans, hcorrect x hx l hl ans hans, ho2, ?_⟩
      exact (hyb'.1 (q 0)).of_le (by omega)
    · have hmem : ∀ d < c, y'.mem d = z.mem d := fun d hd => by
        have h := hye'.mem_eq d (by
          change d < u.regs (q 0)
          rw [huf]
          omega)
        exact h.trans (hy.mem d hd)
      refine ⟨hyb', hone', ?_, ?_, by rw [hflag', ite_eq_right hnone], ?_, ?_⟩
      · exact (hkeep _ (nq (by decide)) (nq (by decide)) (nq (by decide)) fun j => n3q j 2).trans
          hz.base
      · exact (hkeep _ (nq (by decide)) (nq (by decide)) (nq (by decide)) fun j => n3q j 3).trans
          hz.lim
      · exact (hkeep _ (n2q _ 0) (n2q _ 4) (n2q _ 5) fun j => (n23 _ j).symm).trans hz.nb
      · have heq : y'.regs ∘ srcD = z.regs ∘ srcD :=
          funext fun i => hkeep _ (n1q _ 0) (n1q _ 4) (n1q _ 5) fun j => (n13 _ j).symm
        rw [heq]
        exact D.mono hz.holds ⟨le_rfl, hmem⟩
  -- the expected charge of the whole run
  set P := (Code.seq setup loop).program out with hP
  have hpc : P.Contains 0 ((Code.seq setup loop).assemble 0) := (Program.Contains.self P).append_left
  have hhalt : P[0 + setup.size + loop.size]? = some (.halt out) := by
    simp [hP, Code.program]
  have hbound : ∀ (a b : ENNReal) (N : ℕ), Attempts.total w P Ok a b N (.running (.init (encode x))) ≤
      a * (5 + C₁ * (time x + 1) + C₂ * (time' s₀ + 1) : ℕ) +
        4 / 3 * (a * (8 + 4 * R₀ + (C₃ * (time' s₀ + 1) : ℕ)) + b * R₀ + a) := by
    intro a b N
    refine (Attempts.total_exec hsetup (Attempts.contains_seq_left hpc) N).trans (add_le_add le_rfl ?_)
    refine Attempts.total_loop (Inv := Attempts.Ready D s₀ R₀ c w flag (q 1) (q 2) (q 3) nb srcD) (Done := Done)
      (p := fun l => (attempt (s₀, l)).isSome) (Attempts.contains_seq_right hpc)
      (nq (by decide)) (nq (by decide)) (nq (by decide)) (nq (by decide)) (nq (by decide))
      hfitc hw1 (fun z hz => ⟨hz.bounded, hz.one, hz.base, hz.lim, hz.flag⟩) hatt ?_ ?_ N z₀ hz₀
    · intro z hz
      exact ⟨hz.1.ge, hz.2.1, fun N => Attempts.total_halt (s := ⟨_, z⟩) hhalt hz.2.2 N⟩
    · have h := hprob x hx
      unfold bitProb at h
      convert h
  have hfin : ∀ N, Attempts.total w P Ok 1 1 N (.running (.init (encode x))) ≤
      (((4 * (C₁ + C₂ + C₃) + 40) * T : ℕ) : ENNReal) := by
    intro N
    refine (hbound 1 1 N).trans ?_
    have h43 : (4 / 3 : ENNReal) ≤ 2 := by
      refine ENNReal.div_le_of_le_mul ?_
      norm_num
    refine (add_le_add le_rfl (mul_le_mul_left h43 _)).trans ?_
    rw [one_mul, one_mul, one_mul]
    norm_cast
    rw [hCT]
    omega
  have htop : (((4 * (C₁ + C₂ + C₃) + 40) * T : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine ⟨Attempts.faultFree_of_total htop hfin, Attempts.drawsOnlyBits_of_total htop hfin,
    fun t v d ht => Attempts.ok_of_total htop hfin ht, ?_, ?_⟩
  · refine (Attempts.expectedTime_le_of_total hfin).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  · refine (Attempts.expectedBits_le_of_total (Ok := Ok) (K := 4 / 3 * R₀) fun N => ?_).trans (le_of_eq ?_)
    · simpa using hbound 0 1 N
    · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
        ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num

end MinCostFlowRandomizedNearLinear
