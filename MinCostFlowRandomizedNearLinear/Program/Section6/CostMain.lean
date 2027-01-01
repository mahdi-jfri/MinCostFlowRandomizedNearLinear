module

public import MinCostFlowRandomizedNearLinear.Program.Section6.CostSteps

/-!
# Lemma 5.6(b): the running time of the main loop
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ X Y : Type*} {A : Layout X} {B : Layout Y} {DA : Layout (List (ℕ × List (ℕ × ℤ)))}
  {DR : Layout (List (ℕ × Rec))} {DH : Layout (List (ℕ × Unit))} {LS : Layout S} {LR : Layout ρ}
  {good : ℕ → S → ρ → Prop} {τ : S → ℕ} {dom : X → Prop} {E : X → Net S ρ}
  {approx : ℕ × S × ρ × ℤ → ℤ} {s : X → Sim} {y now : X → ℕ}

section Lift

variable {sz : X → ℕ} {dom' : X × Y → Prop} (h : ∀ p, dom' p → dom p.1)
include h

theorem PN.lift {F : X → ℕ} (hF : PN A F dom sz) :
    PN (A.prod B) (fun p => F p.1) dom' fun p => sz p.1 :=
  ⟨lift' hF.1 h, hF.2.imp fun _ hK p hp => hK p.1 (h p hp)⟩

theorem PI.lift {F : X → ℤ} (hF : PI A F dom sz) :
    PI (A.prod B) (fun p => F p.1) dom' fun p => sz p.1 :=
  ⟨lift' hF.1 h, hF.2.imp fun _ hK p hp => hK p.1 (h p hp)⟩

theorem SimP.lift (hs : SimP A DR DH dom E (fun x => (E x).h) s) :
    SimP (A.prod B) DR DH dom' (fun p => E p.1) (fun p => (E p.1).h) fun p => s p.1 :=
  ⟨lift' hs.comp h, fun p hp => hs.ok p.1 (h p hp)⟩

end Lift

theorem sum_le_mul {l : List Y} {f : Y → ℕ} {t : ℕ} (ht : 1 ≤ t) :
    (l.map fun y => f y * t + 1).sum ≤ ((l.map f).sum + l.length) * t := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : (f y + (l.map f).sum + (l.length + 1)) * t =
      f y * t + t + ((l.map f).sum + l.length) * t := by ring
    omega

variable (hT : Tools DA DR DH LS LR good τ approx) (hE : NetP A DA LS LR good τ dom E)

theorem NetP.one_le_τ (hE : NetP A DA LS LR good τ dom E) {x : X} (hx : dom x) : 1 ≤ τ (E x).par :=
  (hE.ok x hx).h_pos.trans (hE.ok x hx).le_τ

include hT hE

omit hT in
theorem le_deg (x : X) (n : ℕ) (hx : dom x) :
    (E x).h ≤ 1 * ((n + 1) * τ (E x).par + 1) ∧ τ (E x).par ≤ 1 * ((n + 1) * τ (E x).par + 1) := by
  have h1 := (hE.ok x hx).le_τ
  have h2 := Nat.le_mul_of_pos_left (τ (E x).par) (Nat.succ_pos n)
  rw [Nat.succ_eq_add_one] at h2
  omega

/-- Update the second sums of the neighbors. -/
theorem touchLoop_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h)
    (hn : PN A now dom fun x => (E x).h) {δ : X → ℤ} (hδ : PI A δ dom fun x => (E x).h) :
    Computes A (simL DR DH) (fun x => ((E x).nbrs (y x)).foldl (fun s' a =>
      (E x).touch approx (now x) s' a.1 0 (cut (E x).wd a.2 * δ x) false false) (s x)) dom
      (fun x => (E x).h) fun x => (((E x).nbrs (y x)).length + 1) * τ (E x).par := by
  refine foldl' (fun x _ s => SimOk (E x).h s) (t := fun x _ => τ (E x).par)
    (slow' (nbrs_comp hT hE hy) 1 fun x hx => (le_deg hE x _ hx).1)
    (slow' hs.comp 1 fun x hx => (le_deg hE x _ hx).1) ?_
    (fun x hx => hs.ok x hx)
    (fun x _ _ _ _ hx _ h => h.touch (hE.ok x hx).h_pos _ _ _ _ _ _) 2 fun x hx => ?_
  · have hl : ∀ p : X × Sim × ℕ × ℤ, (dom p.1 ∧ ∃ l₁ l₂, (E p.1).nbrs (y p.1) = l₁ ++ p.2.2 :: l₂ ∧
        SimOk (E p.1).h p.2.1) → dom p.1 := fun p h => h.1
    have hE2 := hE.lift (B := (simL DR DH).prod (Layout.nat.prod .int)) hl
    have hs2 : SimP (A.prod ((simL DR DH).prod (Layout.nat.prod .int))) DR DH
        (fun p => dom p.1 ∧ ∃ l₁ l₂, (E p.1).nbrs (y p.1) = l₁ ++ p.2.2 :: l₂ ∧ SimOk (E p.1).h p.2.1)
        (fun p => E p.1) (fun p => (E p.1).h) fun p : X × Sim × ℕ × ℤ => p.2.1 :=
      ⟨fst' (snd' id'), fun p ⟨_, _, _, _, h⟩ => h⟩
    exact touch_comp hT hE2 hs2 (fst' (snd' (snd' id'))) (hn.lift hl) PI.zero.1
      ((hE2.cutI (snd' (snd' (snd' id')))).mul (hδ.lift hl)).1 (.const false) (.const false)
  · have := hE.one_le_τ hx
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    calc ((E x).nbrs (y x)).length * (τ (E x).par + 1)
        ≤ ((E x).nbrs (y x)).length * (2 * τ (E x).par) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (((E x).nbrs (y x)).length * τ (E x).par) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)

/-- The time of `prop` for a position with `d` neighbors is `O((d + 1) τ)`. -/
theorem prop_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h)
    (hn : PN A now dom fun x => (E x).h) {d1 d2 : X → ℤ}
    (h1 : Computes A .int d1 dom (fun x => (E x).h) fun x => (E x).h)
    (h2 : Computes A .int d2 dom (fun x => (E x).h) fun x => (E x).h) :
    Computes A (simL DR DH) (fun x => (E x).prop approx (now x) (s x) (y x) (d1 x) (d2 x)) dom
      (fun x => (E x).h) fun x => (((E x).nbrs (y x)).length + 1) * τ (E x).par := by
  have ht := touch_comp hT hE hs hy hn h1 h2 (.const true) (.const false)
  refine let' (G := fun p : X × Sim => ((E p.1).nbrs (y p.1)).foldl (fun s' a =>
    (E p.1).touch approx (now p.1) s' a.1 0 (cut (E p.1).wd a.2 *
      (((E p.1).look p.2 (y p.1)).u - ((E p.1).look (s p.1) (y p.1)).u)) false false) p.2)
    (slow' ht 1 fun x hx => (le_deg hE x _ hx).2) ?_
  have hl : ∀ p : X × Sim, dom p.1 ∧ p.2 = (E p.1).touch approx (now p.1) (s p.1) (y p.1) (d1 p.1)
    (d2 p.1) true false → dom p.1 := fun p h => h.1
  have hE' := hE.lift (B := simL DR DH) hl
  have hy' := lift' (B := simL DR DH) hy hl
  have hs1 : SimP (A.prod (simL DR DH)) DR DH _ (fun p => E p.1) (fun p => (E p.1).h)
      fun p : X × Sim => p.2 := ⟨snd' id', fun p (hp : dom p.1 ∧ p.2 = (E p.1).touch approx (now p.1)
        (s p.1) (y p.1) (d1 p.1) (d2 p.1) true false) => by
        rw [hp.2]
        exact (hs.ok p.1 hp.1).touch (hE.ok p.1 hp.1).h_pos _ _ _ _ _ _⟩
  exact touchLoop_comp hT hE' hs1 hy' (hn.lift hl)
    ((look_comp hT hE' hs1 hy').u.sub (look_comp hT hE' (hs.lift hl) hy').u)

omit hT hE in
/-- The number of walks of length at most two from a position, without the walk of length zero. -/
def walks (E : Net S ρ) (y : ℕ) : ℕ :=
  (E.nbrs y).length + ((E.nbrs y).map fun a => (E.nbrs a.1).length + 1).sum

/-- Update all sums within distance two. -/
theorem propLoop_comp (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h)
    (hn : PN A now dom fun x => (E x).h) {δ : X → ℤ} (hδ : PI A δ dom fun x => (E x).h) :
    Computes A (simL DR DH) (fun x => ((E x).nbrs (y x)).foldl (fun s' a =>
      (E x).prop approx (now x) s' a.1 (cut (E x).wd a.2 * δ x) 0)
        ((E x).prop approx (now x) (s x) (y x) (δ x * 2 ^ (65 * (E x).h)) 0)) dom
      (fun x => (E x).h) fun x => (walks (E x) (y x) + 1) * τ (E x).par := by
  refine foldl' (fun x _ s => SimOk (E x).h s)
    (t := fun x a => (((E x).nbrs a.1).length + 1) * τ (E x).par)
    (slow' (nbrs_comp hT hE hy) 1 fun x hx => (le_deg hE x _ hx).1)
    (slow' (prop_comp hT hE hs hy hn (hδ.shl (hE.h.cmul 65)).1 PI.zero.1) 1
      fun x hx => ?_) ?_
    (fun x hx => (hs.ok x hx).prop (hE.ok x hx).h_pos _ _ _ _)
    (fun x _ _ _ _ hx _ h => h.prop (hE.ok x hx).h_pos _ _ _ _) 1 fun x hx => ?_
  · have : (((E x).nbrs (y x)).length + 1) * τ (E x).par ≤ (walks (E x) (y x) + 1) * τ (E x).par :=
      Nat.mul_le_mul_right _ (by unfold walks; omega)
    omega
  · have hl : ∀ p : X × Sim × ℕ × ℤ, (dom p.1 ∧ ∃ l₁ l₂, (E p.1).nbrs (y p.1) = l₁ ++ p.2.2 :: l₂ ∧
        SimOk (E p.1).h p.2.1) → dom p.1 := fun p h => h.1
    have hE2 := hE.lift (B := (simL DR DH).prod (Layout.nat.prod .int)) hl
    have hs2 : SimP (A.prod ((simL DR DH).prod (Layout.nat.prod .int))) DR DH
        (fun p => dom p.1 ∧ ∃ l₁ l₂, (E p.1).nbrs (y p.1) = l₁ ++ p.2.2 :: l₂ ∧ SimOk (E p.1).h p.2.1)
        (fun p => E p.1) (fun p => (E p.1).h) fun p : X × Sim × ℕ × ℤ => p.2.1 :=
      ⟨fst' (snd' id'), fun p ⟨_, _, _, _, h⟩ => h⟩
    exact prop_comp hT hE2 hs2 (fst' (snd' (snd' id'))) (hn.lift hl)
      ((hE2.cutI (snd' (snd' (snd' id')))).mul (hδ.lift hl)).1 PI.zero.1
  · have h1 := sum_le_mul (l := (E x).nbrs (y x)) (f := fun a => ((E x).nbrs a.1).length + 1)
      (hE.one_le_τ hx)
    have h2 : (((E x).nbrs (y x)).map fun a => ((E x).nbrs a.1).length + 1).sum +
      ((E x).nbrs (y x)).length = walks (E x) (y x) := Nat.add_comm _ _
    rw [h2] at h1
    refine h1.trans ?_
    rw [Nat.add_mul (walks _ _)]
    omega

end CalcProgram

end MinCostFlowRandomizedNearLinear
