module

public import MinCostFlowRandomizedNearLinear.Program.Section6.CostMain

/-!
# Lemma 5.6(b): the running time of one pass
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ X Y : Type*} {A : Layout X} {B : Layout Y} {DA : Layout (List (ℕ × List (ℕ × ℤ)))}
  {DR : Layout (List (ℕ × Rec))} {DH : Layout (List (ℕ × Unit))} {LS : Layout S} {LR : Layout ρ}
  {good : ℕ → S → ρ → Prop} {τ : S → ℕ} {dom : X → Prop} {E : X → Net S ρ}
  {approx : ℕ × S × ρ × ℤ → ℤ} {s : X → Sim} {y now : X → ℕ}

variable (hT : Tools DA DR DH LS LR good τ approx) (hE : NetP A DA LS LR good τ dom E)


include hT hE

omit hT hE in
/-- The loops of `save`. -/
def propLoop (E : Net S ρ) (approx : ℕ × S × ρ × ℤ → ℤ) (now : ℕ) (s : Sim) (y : ℕ) (δ : ℤ) : Sim :=
  (E.nbrs y).foldl (fun s' a => E.prop approx now s' a.1 (cut E.wd a.2 * δ) 0)
    (E.prop approx now s y (δ * 2 ^ (65 * E.h)) 0)

omit hT hE in
/-- The change of the display of position `y`. -/
def dNu (E : Net S ρ) (s' s : Sim) (y : ℕ) : ℤ :=
  betaI E.h E.g (E.look s' y).om - betaI E.h E.g (E.look s y).om

omit hT hE in
theorem save_eq (E : Net S ρ) (now : ℕ) (s : Sim) (y : ℕ) : E.save approx now s y =
    propLoop E approx now (E.touch approx now s y 0 0 false true) y
      (dNu E (E.touch approx now s y 0 0 false true) s y) := rfl

/-- One save takes `O(w τ)` word operations. -/
theorem save_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h)
    (hn : PN A now dom fun x => (E x).h) :
    Computes A (simL DR DH) (fun x => (E x).save approx (now x) (s x) (y x)) dom
      (fun x => (E x).h) fun x => (walks (E x) (y x) + 1) * τ (E x).par := by
  have ht := touch_comp hT hE hs hy hn PI.zero.1 PI.zero.1 (.const false) (.const true)
  have hl : ∀ p : X × Sim, dom p.1 ∧ p.2 = (E p.1).touch approx (now p.1) (s p.1) (y p.1) 0 0 false
    true → dom p.1 := fun p h => h.1
  have hE' := hE.lift (B := simL DR DH) hl
  have hy' := lift' (B := simL DR DH) hy hl
  have hs1 : SimP (A.prod (simL DR DH)) DR DH (fun p : X × Sim => dom p.1 ∧ p.2 =
      (E p.1).touch approx (now p.1) (s p.1) (y p.1) 0 0 false true) (fun p => E p.1)
      (fun p => (E p.1).h) fun p : X × Sim => p.2 := ⟨snd' id', fun p hp => by
        rw [hp.2]
        exact (hs.ok p.1 hp.1).touch (hE.ok p.1 hp.1).h_pos _ _ _ _ _ _⟩
  have hδ' := (PI.beta hE'.h hE'.g (look_comp hT hE' hs1 hy').om).sub
      (PI.beta hE'.h hE'.g (look_comp hT hE' (hs.lift hl) hy').om)
  have hδ : PI (A.prod (simL DR DH)) (fun p : X × Sim => dNu (E p.1) p.2 (s p.1) (y p.1)) 
      (fun p : X × Sim => dom p.1 ∧ p.2 = (E p.1).touch approx (now p.1) (s p.1) (y p.1) 0 0 false true)
      fun p => (E p.1).h := hδ'.congr fun _ => rfl
  have hG : Computes (A.prod (simL DR DH)) (simL DR DH) (fun p : X × Sim =>
      propLoop (E p.1) approx (now p.1) p.2 (y p.1) (dNu (E p.1) p.2 (s p.1) (y p.1)))
      (fun p : X × Sim => dom p.1 ∧ p.2 = (E p.1).touch approx (now p.1) (s p.1) (y p.1) 0 0 false true)
      (fun p => (E p.1).h) fun p => (walks (E p.1) (y p.1) + 1) * τ (E p.1).par := propLoop_comp hT hE' hs1 hy' (hn.lift hl) hδ
  have h := let' (G := fun p : X × Sim => propLoop (E p.1) approx (now p.1) p.2 (y p.1)
    (dNu (E p.1) p.2 (s p.1) (y p.1))) (slow' ht 1 fun x hx => (le_deg hE x (walks (E x) (y x)) hx).2) hG
  exact congr' h fun x _ => save_eq _ _ _ _

omit hE in
/-- The first key of the heap, and the time and the position in it. -/
theorem head_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s) :
    Computes A (Layout.nat.prod .unit).option (fun x => (s x).heap.head?) dom (fun x => (E x).h)
      fun x => (E x).h :=
  comp' hT.heap.head hs.heap 5001 fun x hx =>
    ⟨(hs.ok x hx).2.1, keyBits_bound (hs.ok x hx).2, keyBits_bound (hs.ok x hx).2⟩

/-! ## Line 8 -/

theorem big_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h)
    (hn : PN A now dom fun x => (E x).h) :
    PB A (fun x => (E x).big (now x) (s x) (y x)) dom fun x => (E x).h :=
  PB.lt ((((hE.h.cmul 256).add (.const 1)).pn).shl hE.g)
    (PN.natAbs (cur_comp hE (look_comp hT hE hs hy) hn))

/-- The memories of a position and its neighbors. -/
theorem bigNear_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h)
    (hn : PN A now dom fun x => (E x).h) :
    Computes A .bool (fun x => (E x).bigNear (now x) (s x) (y x)) dom (fun x => (E x).h)
      fun x => (((E x).nbrs (y x)).length + 1) * τ (E x).par := by
  refine foldl' (Lσ := .bool) (f := fun x b (a : ℕ × ℤ) => if b then true else (E x).big (now x) (s x) a.1)
    (fun _ _ _ => True) (t := fun x _ => (E x).h)
    (slow' (nbrs_comp hT hE hy) 1 fun x hx => (le_deg hE x _ hx).1)
    (slow' (big_comp hT hE hs hy hn) 1 fun x hx => (le_deg hE x _ hx).1) ?_
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) 2 fun x hx => ?_
  · have hl : ∀ p : X × Bool × ℕ × ℤ, (dom p.1 ∧ ∃ l₁ l₂, (E p.1).nbrs (y p.1) = l₁ ++ p.2.2 :: l₂ ∧
        True) → dom p.1 := fun p h => h.1
    exact PB.ite₀ (fst' (snd' id')) (PB.const true)
      (big_comp hT (hE.lift (B := Layout.bool.prod (Layout.nat.prod .int)) hl) (hs.lift hl)
        (fst' (snd' (snd' id'))) (hn.lift hl))
  · have h1 := (hE.ok x hx).le_τ
    have := hE.one_le_τ hx
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    calc ((E x).nbrs (y x)).length * ((E x).h + 1)
        ≤ ((E x).nbrs (y x)).length * (2 * τ (E x).par) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (((E x).nbrs (y x)).length * τ (E x).par) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)

/-- The memories within distance two. -/
theorem bigNear2_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h)
    (hn : PN A now dom fun x => (E x).h) :
    Computes A .bool (fun x => (E x).bigNear2 (now x) (s x) (y x)) dom (fun x => (E x).h)
      fun x => (walks (E x) (y x) + 1) * τ (E x).par := by
  refine foldl' (Lσ := .bool)
    (f := fun x b (a : ℕ × ℤ) => if b then true else (E x).bigNear (now x) (s x) a.1)
    (fun _ _ _ => True) (t := fun x a => (((E x).nbrs a.1).length + 1) * τ (E x).par)
    (slow' (nbrs_comp hT hE hy) 1 fun x hx => (le_deg hE x _ hx).1)
    (slow' (bigNear_comp hT hE hs hy hn) 1 fun x hx => ?_) ?_
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) 1 fun x hx => ?_
  · have : (((E x).nbrs (y x)).length + 1) * τ (E x).par ≤ (walks (E x) (y x) + 1) * τ (E x).par :=
      Nat.mul_le_mul_right _ (by unfold walks; omega)
    omega
  · have hl : ∀ p : X × Bool × ℕ × ℤ, (dom p.1 ∧ ∃ l₁ l₂, (E p.1).nbrs (y p.1) = l₁ ++ p.2.2 :: l₂ ∧
        True) → dom p.1 := fun p h => h.1
    exact ite' (fst' (snd' id')) (zero' (Computes.const (B := .bool) true (fun _ => 1) (fun _ => rfl) _ _))
      (sub' (bigNear_comp hT (hE.lift (B := Layout.bool.prod (Layout.nat.prod .int)) hl) (hs.lift hl)
        (fst' (snd' (snd' id'))) (hn.lift hl)) fun _ h => h.1)
  · have h1 := sum_le_mul (l := (E x).nbrs (y x)) (f := fun a => ((E x).nbrs a.1).length + 1)
      (hE.one_le_τ hx)
    have h2 : (((E x).nbrs (y x)).map fun a => ((E x).nbrs a.1).length + 1).sum +
      ((E x).nbrs (y x)).length = walks (E x) (y x) := Nat.add_comm _ _
    rw [h2] at h1
    refine h1.trans ?_
    rw [Nat.add_mul (walks _ _)]
    omega

/-! ## One pass -/

omit hT hE

/-- How the state of the main loop is stored. -/
def loopL (DR : Layout (List (ℕ × Rec))) (DH : Layout (List (ℕ × Unit))) : Layout LoopState :=
  ((simL DR DH).prod (Layout.nat.prod .nat)).comap fun c => (c.sim, c.cnt, c.now)

/-- The numbers of the state are not too large. -/
structure LoopOk (h : ℕ) (c : LoopState) : Prop where
  sim : SimOk h c.sim
  cnt : c.cnt ≤ 2 ^ (4000 * h)
  now : c.now < 2 ^ (5000 * h)

theorem LoopOk.start {E : Net S ρ} (hh : 1 ≤ E.h) (z : List (ℕ × ℤ)) :
    LoopOk E.h ⟨E.start approx z, 0, 0⟩ :=
  ⟨.start hh z, Nat.zero_le _, Nat.two_pow_pos _⟩

theorem LoopOk.step {E : Net S ρ} (hh : 1 ≤ E.h) {c : LoopState} (hc : LoopOk E.h c) (B : ℕ) :
    LoopOk E.h (E.step approx B c) := by
  unfold Net.step
  cases h : c.sim.heap.head? with
  | none => exact hc
  | some a =>
    dsimp only [Option.elim]
    split_ifs
    · unfold Net.visit
      split_ifs
      · exact ⟨hc.sim, hc.cnt, hc.now⟩
      · exact ⟨hc.sim.save hh _ _, cutN_lt _ _, (Nat.div_le_self _ _).trans_lt
          (hc.sim.2.2 _ (List.mem_of_mem_head? h))⟩
    · exact hc

variable (A DR DH dom E) in
/-- The state `c` of the main loop is an input. -/
structure LoopP (c : X → LoopState) : Prop where
  comp : Computes A (loopL DR DH) c dom (fun x => (E x).h) fun x => (E x).h
  ok : ∀ x, dom x → LoopOk (E x).h (c x)

namespace LoopP

variable {c : X → LoopState} (hc : LoopP A DR DH dom E c)
include hc

theorem tup : Computes A ((simL DR DH).prod (Layout.nat.prod .nat))
    (fun x => ((c x).sim, (c x).cnt, (c x).now)) dom (fun x => (E x).h) fun x => (E x).h := hc.comp

theorem sim : SimP A DR DH dom E (fun x => (E x).h) fun x => (c x).sim :=
  ⟨fst' hc.tup, fun x hx => (hc.ok x hx).sim⟩

theorem cnt : PN A (fun x => (c x).cnt) dom fun x => (E x).h :=
  ⟨fst' (snd' hc.tup), 4001, fun x hx => (hc.ok x hx).cnt.trans_lt
    (Nat.pow_lt_pow_right (by norm_num) (by dsimp only; omega))⟩

theorem nowP : PN A (fun x => (c x).now) dom fun x => (E x).h :=
  ⟨snd' (snd' hc.tup), 5000, fun x hx => (hc.ok x hx).now.trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩

theorem lift {dom' : X × Y → Prop} (h : ∀ p, dom' p → dom p.1) :
    LoopP (A.prod B) DR DH dom' (fun p => E p.1) fun p => c p.1 :=
  ⟨lift' hc.comp h, fun p hp => hc.ok p.1 (h p hp)⟩

end LoopP

variable {c : X → LoopState} {bd t i : X → ℕ}

include hT hE

/-- The tests of line 8 and one save take `O(w τ)` word operations. -/
theorem visit_comp (hc : LoopP A DR DH dom E c) (hb : PN A bd dom fun x => (E x).h)
    (ht : PN A t dom fun x => (E x).h)
    (hi : Computes A .nat i dom (fun x => (E x).h) fun x => (E x).h) :
    Computes A (loopL DR DH) (fun x => (E x).visit approx (bd x) (c x) (t x) (i x)) dom
      (fun x => (E x).h) fun x => (walks (E x) (i x) + 1) * τ (E x).par := by
  have hsl : ∀ {Z : Type} {C : Layout Z} {F : X → Z}, Computes A C F dom (fun x => (E x).h)
      (fun x => (E x).h) → Computes A C F dom (fun x => (E x).h)
        fun x => (walks (E x) (i x) + 1) * τ (E x).par :=
    fun h => slow' h 1 fun x hx => (le_deg hE x _ hx).1
  have hbad : Computes A (loopL DR DH)
      (fun x => { c x with sim := { (c x).sim with bad := true } }) dom (fun x => (E x).h)
      fun x => (E x).h :=
    pair' (A := A) (B := simL DR DH) (pair' hc.sim.recs (pair' hc.sim.heap (PB.const true)))
      (pair' hc.cnt.1 hc.nowP.1)
  have hnew : Computes A (loopL DR DH)
      (fun x => ⟨(E x).save approx (t x) (c x).sim (i x), cutN (E x).wd (c x).cnt + 1, t x⟩) dom
      (fun x => (E x).h) fun x => (walks (E x) (i x) + 1) * τ (E x).par :=
    pair' (A := A) (B := simL DR DH) (save_comp hT hE hc.sim hi ht)
      (pair' (hsl ((hE.cutN' hc.cnt.1).add (.const 1)).1) (hsl ht.1))
  have h := ite' (bigNear2_comp hT hE hc.sim hi ht) (sub' (hsl hbad) fun _ h => h.1)
    (ite' (sub' (hsl ((PB.lt hc.nowP ht).and (PB.lt hb hc.cnt))) fun _ h => h.1)
      (sub' (hsl hbad) fun _ h => h.1.1) (sub' hnew fun _ h => h.1.1))
  refine congr' h fun x _ => ?_
  rw [Net.visit]
  cases (E x).bigNear2 (t x) (c x).sim (i x) <;> simp

/-- One pass of the main loop takes `O(w τ)` word operations. -/
theorem step_comp (hc : LoopP A DR DH dom E c) (hb : PN A bd dom fun x => (E x).h) {w : X → ℕ}
    (hw : ∀ x, dom x → ∀ y, walks (E x) y ≤ w x) :
    Computes A (loopL DR DH) (fun x => (E x).step approx (bd x) (c x)) dom
      (fun x => (E x).h) fun x => (w x + 1) * τ (E x).par := by
  have hs := hc.sim
  have hle : ∀ x, dom x → (E x).h ≤ 1 * ((w x + 1) * τ (E x).par + 1) := fun x hx =>
    (le_deg hE x _ hx).1
  refine match' (G := fun p : X × ℕ × Unit =>
    if decide (p.2.1 / 2 ^ (4 * (E p.1).h) < 2 ^ (E p.1).lT) && !(c p.1).sim.bad then
      (E p.1).visit approx (bd p.1) (c p.1) (p.2.1 / 2 ^ (4 * (E p.1).h)) (p.2.1 % 2 ^ (4 * (E p.1).h))
    else c p.1) (slow' (head_comp hT hs) 1 hle) ?_ (slow' hc.comp 1 hle)
  have hl : ∀ p : X × ℕ × Unit, dom p.1 ∧ (c p.1).sim.heap.head? = some p.2 → dom p.1 := fun p h => h.1
  have hE' := hE.lift (B := Layout.nat.prod .unit) hl
  have hc' := hc.lift (B := Layout.nat.prod .unit) hl
  have hk : PN (A.prod (Layout.nat.prod .unit)) (fun p : X × ℕ × Unit => p.2.1)
      (fun p => dom p.1 ∧ (c p.1).sim.heap.head? = some p.2) fun p => (E p.1).h :=
    ⟨fst' (snd' id'), 5000, fun p hp => ((hs.ok p.1 hp.1).2.2 _ (List.mem_of_mem_head? hp.2)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩
  have ht := hk.shr (hE'.h.cmul 4)
  have hi := hk.modPow (hE'.h.cmul 4)
  have hc1 := (PB.lt ht (PN.pow hE'.lT)).and (PB.not hc'.sim.bad)
  have hv := slow' (visit_comp hT hE' hc' (hb.lift hl) ht hi.1) 1
    (tm' := fun p => (w p.1 + 1) * τ (E p.1).par) fun p hp => by
      have := Nat.mul_le_mul_right (τ (E p.1).par) (Nat.succ_le_succ (hw p.1 hp.1
        (p.2.1 % 2 ^ (4 * (E p.1).h))))
      simp only [Nat.succ_eq_add_one] at this
      omega
  exact ite' (slow' hc1 1 fun p hp => hle p.1 hp.1) (sub' hv fun _ h => h.1)
    (sub' (slow' hc'.comp 1 fun p hp => hle p.1 hp.1) fun _ h => h.1)

end CalcProgram

end MinCostFlowRandomizedNearLinear
