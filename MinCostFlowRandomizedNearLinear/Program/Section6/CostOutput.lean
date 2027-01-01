module

public import MinCostFlowRandomizedNearLinear.Program.Section6.CostSave

/-!
# Lemma 5.6(b): the running time of the start, the main loop and the output
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ X Y : Type*} {A : Layout X} {B : Layout Y} {DA : Layout (List (ℕ × List (ℕ × ℤ)))}
  {DR : Layout (List (ℕ × Rec))} {DH : Layout (List (ℕ × Unit))} {LS : Layout S} {LR : Layout ρ}
  {good : ℕ → S → ρ → Prop} {τ : S → ℕ} {dom : X → Prop} {E : X → Net S ρ}
  {approx : ℕ × S × ρ × ℤ → ℤ} {s : X → Sim} {y now : X → ℕ}

/-- A balanced remainder is less than the modulus. -/
theorem natAbs_bmod_lt (z : ℤ) (k : ℕ) : (z.bmod (2 ^ (k + 1))).natAbs < 2 ^ (k + 1) := by
  have h := Nat.two_pow_pos (k + 1)
  have h1 := Int.bmod_lt (x := z) h
  have h2 := Int.le_bmod (x := z) h
  generalize z.bmod (2 ^ (k + 1)) = b at *
  generalize 2 ^ (k + 1) = m at *
  omega

theorem natAbs_total_lt (E : Net S ρ) (s : Sim) (y : ℕ) :
    (E.total s y).natAbs < 2 ^ (E.md + 1) :=
  foldl_inv (fun v : ℤ => v.natAbs < 2 ^ (E.md + 1)) _ (fun _ _ _ => natAbs_bmod_lt _ _) _ _
    (natAbs_bmod_lt _ _)

variable (hT : Tools DA DR DH LS LR good τ approx) (hE : NetP A DA LS LR good τ dom E)

include hT hE

omit hE in
theorem empty_comp {sz tm : X → ℕ} :
    Computes A (simL DR DH) (fun _ => ⟨[], [], false⟩) dom sz tm := by
  have hu : Computes A Layout.unit (fun _ => ()) dom sz tm :=
    zero' (Computes.rewire _ Fin.elim0 fun _ _ _ _ _ => trivial)
  have h1 : Computes A DR (fun _ => []) dom sz tm :=
    comp' hT.recs.nil hu 0 fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
  have h2 : Computes A DH (fun _ => []) dom sz tm :=
    comp' hT.heap.nil hu 0 fun _ _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
  exact pair' h1 (pair' h2 (zero' (Computes.const (B := .bool) false (fun _ => 0) (fun _ => rfl) dom sz)))

/-- The state at time zero. -/
theorem start_comp {z : X → List (ℕ × ℤ)}
    (hz : Computes A (Layout.nat.prod .int).list z dom (fun x => (E x).h) fun x => (E x).h) :
    Computes A (simL DR DH) (fun x => (E x).start approx (z x)) dom (fun x => (E x).h)
      fun x => (((z x).map fun a => ((E x).nbrs a.1).length + 1).sum + (z x).length + 1) *
        τ (E x).par := by
  refine foldl' (fun x _ s => SimOk (E x).h s)
    (t := fun x a => (((E x).nbrs a.1).length + 1) * τ (E x).par)
    (slow' hz 1 fun x hx => (le_deg hE x _ hx).1) (empty_comp hT) ?_
    (fun x _ => ⟨keyOk_nil _, keyOk_nil _⟩)
    (fun x _ _ _ _ hx _ h => h.prop (hE.ok x hx).h_pos _ _ _ _) 1 fun x hx => ?_
  · have hl : ∀ p : X × Sim × ℕ × ℤ, (dom p.1 ∧ ∃ l₁ l₂, z p.1 = l₁ ++ p.2.2 :: l₂ ∧
        SimOk (E p.1).h p.2.1) → dom p.1 := fun p h => h.1
    have hE2 := hE.lift (B := (simL DR DH).prod (Layout.nat.prod .int)) hl
    have hs2 : SimP (A.prod ((simL DR DH).prod (Layout.nat.prod .int))) DR DH
        (fun p => dom p.1 ∧ ∃ l₁ l₂, z p.1 = l₁ ++ p.2.2 :: l₂ ∧ SimOk (E p.1).h p.2.1)
        (fun p => E p.1) (fun p => (E p.1).h) fun p : X × Sim × ℕ × ℤ => p.2.1 :=
      ⟨fst' (snd' id'), fun p ⟨_, _, _, _, h⟩ => h⟩
    have hc := hE2.cutI (snd' (snd' (snd' id')))
    exact prop_comp hT hE2 hs2 (fst' (snd' (snd' id'))) (.const 0)
      (hc.shl ((hE2.g.add (hE2.h.cmul 65)).sub hE2.q8)).1
      (hc.shl ((hE2.g.add (hE2.h.cmul 130)).sub hE2.q8)).1
  · refine (sum_le_mul (hE.one_le_τ hx)).trans ?_
    rw [Nat.one_mul, Nat.add_mul _ 1]
    omega

theorem close_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h) :
    PI A (fun x => (E x).close (s x) (y x)) dom fun x => (E x).h := by
  have hr := look_comp hT hE hs hy
  exact hr.acc.add ((PI.beta hE.h hE.g hr.om).mul (PI.ofNat ((PN.pow hE.lT).sub hr.last)))

/-- The integral of `ν + 𝒮 ν` at a position with `d` neighbors takes `O((d + 1) h)` word operations. It is
less than `2^(md + 1)` in magnitude. -/
theorem total_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h) :
    Computes A .int (fun x => (E x).total (s x) (y x)) dom (fun x => (E x).h)
      fun x => (((E x).nbrs (y x)).length + 1) * τ (E x).par := by
  refine foldl' (Lσ := .int) (fun x _ v => v.natAbs < 2 ^ ((E x).md + 1)) (t := fun x _ => (E x).h)
    (slow' (nbrs_comp hT hE hy) 1 fun x hx => (le_deg hE x _ hx).1)
    (slow' (PI.bmod ((close_comp hT hE hs hy).shl (hE.h.cmul 65)) hE.md).1 1
      fun x hx => (le_deg hE x _ hx).1) ?_
    (fun x hx => natAbs_bmod_lt _ _)
    (fun x _ _ _ _ hx _ h => natAbs_bmod_lt _ _) 2 fun x hx => ?_
  · have hl : ∀ p : X × ℤ × ℕ × ℤ, (dom p.1 ∧ ∃ l₁ l₂, (E p.1).nbrs (y p.1) = l₁ ++ p.2.2 :: l₂ ∧
        p.2.1.natAbs < 2 ^ ((E p.1).md + 1)) → dom p.1 := fun p h => h.1
    have hE2 := hE.lift (B := Layout.int.prod (Layout.nat.prod .int)) hl
    have hs2 := hs.lift (B := Layout.int.prod (Layout.nat.prod .int)) hl
    have hv : PI (A.prod (Layout.int.prod (Layout.nat.prod .int))) (fun p : X × ℤ × ℕ × ℤ => p.2.1)
        (fun p => dom p.1 ∧ ∃ l₁ l₂, (E p.1).nbrs (y p.1) = l₁ ++ p.2.2 :: l₂ ∧
          p.2.1.natAbs < 2 ^ ((E p.1).md + 1)) fun p => (E p.1).h :=
      ⟨fst' (snd' id'), 3000, fun p ⟨_, _, _, _, h⟩ => h.trans_le
        (Nat.pow_le_pow_right (by norm_num) (by unfold Net.md; dsimp only; omega))⟩
    exact (PI.bmod (hv.sub ((hE2.cutI (snd' (snd' (snd' id')))).mul
      (close_comp hT hE2 hs2 (fst' (snd' (snd' id')))))) hE2.md).1
  · have h1 := (hE.ok x hx).le_τ
    have := hE.one_le_τ hx
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    calc ((E x).nbrs (y x)).length * ((E x).h + 1)
        ≤ ((E x).nbrs (y x)).length * (2 * τ (E x).par) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (((E x).nbrs (y x)).length * τ (E x).par) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)

/-- One entry of the output. -/
theorem entry_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s) {a : X → ℕ × ℤ}
    (ha : Computes A (Layout.nat.prod .int) a dom (fun x => (E x).h) fun x => (E x).h) :
    Computes A .int (fun x => (E x).entry (s x) (a x)) dom (fun x => (E x).h)
      fun x => (((E x).nbrs (a x).1).length + 1) * τ (E x).par := by
  have ht := total_comp hT hE hs (fst' ha)
  have hl : ∀ p : X × ℤ, dom p.1 ∧ p.2 = (E p.1).total (s p.1) (a p.1).1 → dom p.1 := fun p h => h.1
  have hE2 := hE.lift (B := Layout.int) hl
  have hv : PI (A.prod .int) (fun p : X × ℤ => p.2)
      (fun p : X × ℤ => dom p.1 ∧ p.2 = (E p.1).total (s p.1) (a p.1).1) fun p => (E p.1).h :=
    ⟨snd' id', 3000, fun p ⟨_, hp⟩ => by
      dsimp only
      rw [hp]
      exact (natAbs_total_lt _ _ _).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by unfold Net.md; omega))⟩
  have h2 : PI (A.prod .int) (fun p : X × ℤ => cut (300 * (E p.1).h)
      (rnd ((E p.1).g + 65 * (E p.1).h + (E p.1).lT - ((E p.1).q + 8)) p.2 +
        cut (E p.1).wd (a p.1).2)) _ fun p => (E p.1).h :=
    .cut (hE2.h.cmul 300) ((PI.rnd (((hE2.g.add (hE2.h.cmul 65)).add hE2.lT).sub hE2.q8) hv).add
      ((hE.cutI (snd' ha)).lift hl)).1
  exact let' (G := fun p : X × ℤ => cut (300 * (E p.1).h)
      (rnd ((E p.1).g + 65 * (E p.1).h + (E p.1).lT - ((E p.1).q + 8)) p.2 +
        cut (E p.1).wd (a p.1).2)) ht (slow' h2.1 1 fun p hp => (le_deg hE p.1 _ hp.1).1)

theorem finished_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s) :
    Computes A .bool (fun x => (E x).finished (s x)) dom (fun x => (E x).h) fun x => (E x).h := by
  have hl : ∀ p : X × ℕ × Unit, dom p.1 ∧ (s p.1).heap.head? = some p.2 → dom p.1 := fun p h => h.1
  have hE' := hE.lift (B := Layout.nat.prod .unit) hl
  have hk : PN (A.prod (Layout.nat.prod .unit)) (fun p : X × ℕ × Unit => p.2.1)
      (fun p => dom p.1 ∧ (s p.1).heap.head? = some p.2) fun p => (E p.1).h :=
    ⟨fst' (snd' id'), 5000, fun p hp => ((hs.ok p.1 hp.1).2.2 _ (List.mem_of_mem_head? hp.2)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩
  exact PB.and (PB.not hs.bad) (match' (G := fun p : X × ℕ × Unit =>
    !decide (p.2.1 / 2 ^ (4 * (E p.1).h) < 2 ^ (E p.1).lT)) (head_comp hT hs)
    (PB.not (PB.lt (hk.shr (hE'.h.cmul 4)) (PN.pow hE'.lT))) (PB.const true))

/-- The time of the main loop with the start and the output. -/
theorem main_comp {z o : X → List (ℕ × ℤ)} {bd w T : X → ℕ}
    (hz : Computes A (Layout.nat.prod .int).list z dom (fun x => (E x).h) fun x => (E x).h)
    (ho : Computes A (Layout.nat.prod .int).list o dom (fun x => (E x).h) fun x => (E x).h)
    (hb : PN A bd dom fun x => (E x).h) (hzl : ∀ x, dom x → (z x).length ≤ 2 ^ (4 * (E x).h))
    (hw : ∀ x, dom x → ∀ y, walks (E x) y ≤ w x) (K : ℕ)
    (h1 : ∀ x, dom x → (((z x).map fun a => ((E x).nbrs a.1).length + 1).sum + (z x).length + 1) *
        τ (E x).par ≤ K * (T x + 1))
    (h2 : ∀ x, dom x → (((o x).map fun a => ((E x).nbrs a.1).length + 1).sum + (o x).length) *
        τ (E x).par ≤ K * (T x + 1))
    (h3 : ∀ x, dom x → (bd x + (z x).length + 1) * ((w x + 1) * τ (E x).par + 1) ≤ K * (T x + 1)) :
    Computes A Layout.int.list.option (fun x => (E x).main approx (z x) (o x) (bd x)) dom
      (fun x => (E x).h) T := by
  have hle : ∀ x, dom x → (E x).h ≤ K * (T x + 1) := fun x hx => by
    have h4 := (hE.ok x hx).le_τ
    have h5 := Nat.le_mul_of_pos_left (τ (E x).par) (Nat.succ_pos
      (((z x).map fun a => ((E x).nbrs a.1).length + 1).sum + (z x).length))
    rw [Nat.succ_eq_add_one] at h5
    exact (h4.trans h5).trans (h1 x hx)
  have hn : PN A (fun x => bd x + (z x).length + 1) dom fun x => (E x).h :=
    (hb.add ⟨length' hz, 5, fun x hx => (hzl x hx).trans_lt
      (Nat.pow_lt_pow_right (by norm_num) (by dsimp only; omega))⟩).add (.const 1)
  have h0 : Computes A (loopL DR DH) (fun x => ⟨(E x).start approx (z x), 0, 0⟩) dom
      (fun x => (E x).h) T :=
    pair' (A := A) (B := simL DR DH) (slow' (start_comp hT hE hz) K h1)
      (pair' (slow' (PN.const 0).1 K hle) (slow' (PN.const 0).1 K hle))
  have hit : Computes A (loopL DR DH)
      (fun x => ((E x).step approx (bd x))^[bd x + (z x).length + 1] ⟨(E x).start approx (z x), 0, 0⟩)
      dom (fun x => (E x).h) T := by
    refine iterate' (f := fun x => (E x).step approx (bd x)) (fun x c => LoopOk (E x).h c)
      (t := fun x => (w x + 1) * τ (E x).par) (slow' hn.1 K hle) h0 ?_
      (fun x hx => .start (hE.ok x hx).h_pos _)
      (fun x c hx h => h.step (hE.ok x hx).h_pos _) K h3
    have hl : ∀ p : X × LoopState, dom p.1 ∧ LoopOk (E p.1).h p.2 → dom p.1 := fun p h => h.1
    exact step_comp hT (hE.lift (B := loopL DR DH) hl) (c := fun p : X × LoopState => p.2)
      ⟨snd' id', fun p hp => hp.2⟩ (hb.lift hl) (w := fun p => w p.1) fun p hp => hw p.1 hp.1
  have hok : ∀ x, dom x → ∀ n,
      LoopOk (E x).h (((E x).step approx (bd x))^[n] ⟨(E x).start approx (z x), 0, 0⟩) := by
    intro x hx n
    induction n with
    | zero => exact .start (hE.ok x hx).h_pos _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.step (hE.ok x hx).h_pos _
  set dom2 : X × LoopState → Prop := fun p => dom p.1 ∧ p.2 = ((E p.1).step approx (bd p.1))^[
    bd p.1 + (z p.1).length + 1] ⟨(E p.1).start approx (z p.1), 0, 0⟩ with hdom2
  have hl : ∀ p, dom2 p → dom p.1 := fun p h => h.1
  have hE2 := hE.lift (B := loopL DR DH) hl
  have hc2 : LoopP (A.prod (loopL DR DH)) DR DH dom2 (fun p => E p.1) fun p : X × LoopState => p.2 :=
    ⟨snd' id', fun p hp => by rw [hp.2]; exact hok p.1 hp.1 _⟩
  have hs2 := hc2.sim
  refine let' (G := fun p : X × LoopState => if (E p.1).finished p.2.sim then
    some ((o p.1).map ((E p.1).entry p.2.sim)) else none) hit ?_
  refine ite' (slow' (finished_comp hT hE2 hs2) K fun p hp => hle p.1 hp.1) (some' (sub' ?_
    fun _ h => h.1)) none'
  refine map' (f := fun p : X × LoopState => (E p.1).entry p.2.sim)
    (t := fun p a => (((E p.1).nbrs a.1).length + 1) * τ (E p.1).par)
    (slow' (lift' ho hl) K fun p hp => hle p.1 hp.1) ?_ K fun p hp => ?_
  · have hl3 : ∀ q : (X × LoopState) × ℕ × ℤ, (dom2 q.1 ∧ q.2 ∈ o q.1.1) → dom2 q.1 := fun q h => h.1
    exact entry_comp hT (hE2.lift (B := Layout.nat.prod .int) hl3)
      (hs2.lift (B := Layout.nat.prod .int) hl3) (snd' id')
  · exact (sum_le_mul (hE.one_le_τ hp.1)).trans (h2 p.1 hp.1)

end CalcProgram

end MinCostFlowRandomizedNearLinear
