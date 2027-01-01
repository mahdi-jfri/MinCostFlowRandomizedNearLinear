module

public import MinCostFlowRandomizedNearLinear.Program.Section6.CostFormulas
public import MinCostFlowRandomizedNearLinear.Program.Section6.Keyed

/-!
# Lemma 5.6(b): the running time of the simulation

One save takes `O(w τ)` word operations, where `w` bounds the numbers of walks of length at most two in the
graph of the positions.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

/-! ## Loops -/

section Loops

variable {X Y σ : Type*} {A : Layout X} {B : Layout Y} {Lσ : Layout σ} {dom : X → Prop}
  {sz tm : X → ℕ}

/-- A loop over a list. The invariant `Inv x l₁ s` is about the entries `l₁` that were processed. The passes
have the total time `tm`. -/
theorem foldl' {l : X → List Y} {s₀ : X → σ} {f : X → σ → Y → σ} (Inv : X → List Y → σ → Prop)
    {t : X → Y → ℕ} (hl : Computes A B.list l dom sz tm) (hs : Computes A Lσ s₀ dom sz tm)
    (hf : Computes (A.prod (Lσ.prod B)) Lσ (fun p => f p.1 p.2.1 p.2.2)
      (fun p => dom p.1 ∧ (∃ l₁ l₂, l p.1 = l₁ ++ p.2.2 :: l₂ ∧ Inv p.1 l₁ p.2.1)) (fun p => sz p.1)
      fun p => t p.1 p.2.2)
    (h0 : ∀ x, dom x → Inv x [] (s₀ x))
    (hi : ∀ x l₁ y l₂ s, dom x → l x = l₁ ++ y :: l₂ → Inv x l₁ s → Inv x (l₁ ++ [y]) (f x s y))
    (K : ℕ) (ht : ∀ x, dom x → ((l x).map fun y => t x y + 1).sum ≤ K * (tm x + 1)) :
    Computes A Lσ (fun x => (l x).foldl (f x) (s₀ x)) dom sz tm := by
  have hdom : ∀ x, dom x → ∀ l₂ l₁ s, l x = l₁ ++ l₂ → Inv x l₁ s →
      FoldDom (fun p : X × σ × Y => f p.1 p.2.1 p.2.2)
        (fun p => dom p.1 ∧ (∃ l₁ l₂, l p.1 = l₁ ++ p.2.2 :: l₂ ∧ Inv p.1 l₁ p.2.1)) x s l₂ := by
    intro x hx l₂
    induction l₂ with
    | nil => intro _ _ _ _; trivial
    | cons y l₂ ih =>
      intro l₁ s h1 h2
      exact ⟨⟨hx, l₁, l₂, h1, h2⟩, ih (l₁ ++ [y]) _ (by simpa using h1) (hi x l₁ y l₂ s hx h1 h2)⟩
  have hcost : ∀ x l₂ s, foldCost (fun p : X × σ × Y => f p.1 p.2.1 p.2.2) (fun p => t p.1 p.2.2) x s l₂ =
      (l₂.map fun y => t x y + 1).sum := by
    intro x l₂
    induction l₂ with
    | nil => intro _; rfl
    | cons y l₂ ih =>
      intro s
      rw [foldCost, ih, List.map_cons, List.sum_cons]
  refine comp' (F := fun x => (x, s₀ x, l x)) (Computes.foldl hf) (pair' id' (pair' hs hl)) (K + 1)
    fun x hx => ⟨hdom x hx (l x) [] (s₀ x) rfl (h0 x hx), ?_, ?_⟩
  · dsimp only
    rw [Nat.add_mul]
    omega
  · dsimp only
    rw [hcost, Nat.add_mul]
    exact (ht x hx).trans (Nat.le_add_right _ _)

/-- Apply a function to all entries of a list. -/
theorem map' {Z : Type*} {C : Layout Z} {l : X → List Y} {f : X → Y → Z} {t : X → Y → ℕ}
    (hl : Computes A B.list l dom sz tm)
    (hf : Computes (A.prod B) C (fun p => f p.1 p.2) (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => sz p.1)
      fun p => t p.1 p.2)
    (K : ℕ) (ht : ∀ x, dom x → ((l x).map fun y => t x y + 1).sum ≤ K * (tm x + 1)) :
    Computes A C.list (fun x => (l x).map (f x)) dom sz tm :=
  comp' (F := fun x => (x, l x)) (Computes.map hf (fun p => sz p.1) fun _ _ _ _ => le_rfl)
    (pair' id' hl) (K + 1) fun x hx => ⟨fun y hy => ⟨hx, hy⟩, by dsimp only; rw [Nat.add_mul]; omega,
      by dsimp only; rw [Nat.add_mul]; exact (ht x hx).trans (Nat.le_add_right _ _)⟩

/-- Repeat a function `n` times. -/
theorem iterate' {n : X → ℕ} {s₀ : X → σ} {f : X → σ → σ} (Inv : X → σ → Prop) {t : X → ℕ}
    (hn : Computes A .nat n dom sz tm) (hs : Computes A Lσ s₀ dom sz tm)
    (hf : Computes (A.prod Lσ) Lσ (fun p => f p.1 p.2) (fun p => dom p.1 ∧ Inv p.1 p.2)
      (fun p => sz p.1) fun p => t p.1)
    (h0 : ∀ x, dom x → Inv x (s₀ x)) (hi : ∀ x s, dom x → Inv x s → Inv x (f x s))
    (K : ℕ) (ht : ∀ x, dom x → n x * (t x + 1) ≤ K * (tm x + 1)) :
    Computes A Lσ (fun x => (f x)^[n x] (s₀ x)) dom sz tm := by
  have hr : Computes A Layout.nat.list (fun x => List.range (n x)) dom sz tm :=
    comp' (Computes.range fun _ => 0) hn K fun x hx => ⟨trivial, Nat.zero_le _,
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ht x hx)⟩
  refine congr' (foldl' (B := .nat) (f := fun x s _ => f x s) (fun x _ s => Inv x s)
    (t := fun x _ => t x) hr hs ?_ h0 (fun x _ _ _ s hx _ h => hi x s hx h) K fun x hx => ?_) fun x _ => ?_
  · have h1 : Computes (A.prod (Lσ.prod .nat)) (A.prod Lσ) (fun p : X × σ × ℕ => (p.1, p.2.1))
        (fun p => dom p.1 ∧ ∃ l₁ l₂, List.range (n p.1) = l₁ ++ p.2.2 :: l₂ ∧ Inv p.1 p.2.1)
        (fun p => sz p.1) fun p => t p.1 := pair' (fst' id') (fst' (snd' id'))
    exact comp' (F := fun p : X × σ × ℕ => (p.1, p.2.1)) hf h1 1 fun p ⟨hp, _, _, _, h⟩ =>
      ⟨⟨hp, h⟩, by dsimp only; omega, by dsimp only; omega⟩
  · simpa using ht x hx
  · rw [List.foldl_const, List.length_range]

end Loops

/-! ## Steps of the simulation -/

section Steps

variable {S ρ X : Type*} {A : Layout X} {DA : Layout (List (ℕ × List (ℕ × ℤ)))}
  {DR : Layout (List (ℕ × Rec))} {DH : Layout (List (ℕ × Unit))} {LS : Layout S} {LR : Layout ρ}
  {good : ℕ → S → ρ → Prop} {τ : S → ℕ} {dom : X → Prop} {E : X → Net S ρ}
  {approx : ℕ × S × ρ × ℤ → ℤ}

/-- How the state is stored. -/
def simL (DR : Layout (List (ℕ × Rec))) (DH : Layout (List (ℕ × Unit))) : Layout Sim :=
  (DR.prod (DH.prod .bool)).comap fun s => (s.recs, s.heap, s.bad)

/-- The two search trees are sorted, and their keys are not too large. -/
def SimOk (h : ℕ) (s : Sim) : Prop := KeyOk (5000 * h) s.recs ∧ KeyOk (5000 * h) s.heap

theorem Net.pos_lt (E : Net S ρ) (y : ℕ) : E.pos y < 2 ^ (4 * E.h) := cutN_lt _ _

theorem Net.key_lt (E : Net S ρ) (n y : ℕ) (hh : 1 ≤ E.h) : E.key (cutN E.wd n) y < 2 ^ (5000 * E.h) := by
  have h1 := E.pos_lt y
  have h2 : cutN E.wd n < 2 ^ (4000 * E.h) := cutN_lt _ _
  have h3 : 2 ^ (4000 * E.h) * 2 ^ (4 * E.h) ≤ 2 ^ (5000 * E.h) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (cutN E.wd n + 1) * 2 ^ (4 * E.h) ≤ 2 ^ (4000 * E.h) * 2 ^ (4 * E.h) :=
    Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul] at h4
  unfold Net.key
  omega

theorem SimOk.put {E : Net S ρ} (hh : 1 ≤ E.h) {s : Sim} (hs : SimOk E.h s) (y : ℕ) (r r' : Rec) :
    SimOk E.h (E.put s y r r') :=
  ⟨hs.1.insert ((E.pos_lt y).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
    hs.2.erase.insert (E.key_lt _ _ hh)⟩

theorem SimOk.touch {E : Net S ρ} (hh : 1 ≤ E.h) {s : Sim} (hs : SimOk E.h s) (now y : ℕ) (d1 d2 : ℤ)
    (m1 sv : Bool) : SimOk E.h (E.touch approx now s y d1 d2 m1 sv) := hs.put hh _ _ _

theorem foldl_inv {α β : Type*} (P : α → Prop) (f : α → β → α) (h : ∀ a b, P a → P (f a b)) (l : List β)
    (a : α) (ha : P a) : P (l.foldl f a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih => exact ih _ (h a b ha)

theorem SimOk.prop {E : Net S ρ} (hh : 1 ≤ E.h) {s : Sim} (hs : SimOk E.h s) (now y : ℕ) (d1 d2 : ℤ) :
    SimOk E.h (E.prop approx now s y d1 d2) :=
  foldl_inv (SimOk E.h) _ (fun _ _ h => h.touch hh _ _ _ _ _ _) _ _ (hs.touch hh _ _ _ _ _ _)

theorem SimOk.save {E : Net S ρ} (hh : 1 ≤ E.h) {s : Sim} (hs : SimOk E.h s) (now i : ℕ) :
    SimOk E.h (E.save approx now s i) :=
  foldl_inv (SimOk E.h) _ (fun _ _ h => h.prop hh _ _ _ _) _ _ ((hs.touch hh _ _ _ _ _ _).prop hh _ _ _ _)

theorem SimOk.start {E : Net S ρ} (hh : 1 ≤ E.h) (z : List (ℕ × ℤ)) : SimOk E.h (E.start approx z) :=
  foldl_inv (SimOk E.h) _ (fun _ _ h => h.prop hh _ _ _ _) _ _ ⟨keyOk_nil _, keyOk_nil _⟩

/-- The programs for the parts of the input. -/
structure Tools (DA : Layout (List (ℕ × List (ℕ × ℤ)))) (DR : Layout (List (ℕ × Rec)))
    (DH : Layout (List (ℕ × Unit))) (LS : Layout S) (LR : Layout ρ) (good : ℕ → S → ρ → Prop)
    (τ : S → ℕ) (approx : ℕ × S × ρ × ℤ → ℤ) : Prop where
  adj : TreeOps DA (Layout.nat.prod .int).list
  recs : TreeOps DR recL
  heap : TreeOps DH .unit
  rule : Computes (Layout.nat.prod (LS.prod (LR.prod .int))) .int approx
    (fun x => good x.1 x.2.1 x.2.2.1 ∧ |x.2.2.2| ≤ 2 ^ (1400 * x.1)) (fun x => x.1) fun x => τ x.2.1

variable (A DR DH dom E) in
/-- The state `s` is an input. -/
structure SimP (tm : X → ℕ) (s : X → Sim) : Prop where
  comp : Computes A (simL DR DH) s dom (fun x => (E x).h) tm
  ok : ∀ x, dom x → SimOk (E x).h (s x)

namespace SimP

variable {tm : X → ℕ} {s : X → Sim} (hs : SimP A DR DH dom E tm s)
include hs

theorem tup : Computes A (DR.prod (DH.prod .bool)) (fun x => ((s x).recs, (s x).heap, (s x).bad)) dom
    (fun x => (E x).h) tm := hs.comp

theorem recs : Computes A DR (fun x => (s x).recs) dom (fun x => (E x).h) tm := fst' hs.tup

theorem heap : Computes A DH (fun x => (s x).heap) dom (fun x => (E x).h) tm := fst' (snd' hs.tup)

theorem bad : Computes A .bool (fun x => (s x).bad) dom (fun x => (E x).h) tm := snd' (snd' hs.tup)

end SimP

theorem keyBits_bound {V : Type*} {h : ℕ} {l : List (ℕ × V)} (hl : KeyOk (5000 * h) l) :
    keyBits l ≤ 5001 * (h + 1) := by
  have := hl.keyBits_le
  omega

variable {s : X → Sim} {y now : X → ℕ}

theorem pos_comp (hE : NetP A DA LS LR good τ dom E)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h) :
    PN A (fun x => (E x).pos (y x)) dom fun x => (E x).h := .cut (hE.h.cmul 4) hy

theorem look_comp (hT : Tools DA DR DH LS LR good τ approx) (hE : NetP A DA LS LR good τ dom E)
    (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h) :
    RecP A dom (fun x => (E x).h) fun x => (E x).look (s x) (y x) := by
  refine .norm hE ?_
  have h1 : Computes A recL.option (fun x => keyedFind (s x).recs ((E x).pos (y x))) dom
      (fun x => (E x).h) fun x => (E x).h :=
    comp' (F := fun x => ((s x).recs, (E x).pos (y x))) hT.recs.find (pair' hs.recs (pos_comp hE hy).1) 5001
      fun x hx => ⟨(hs.ok x hx).1.1, keyBits_bound (hs.ok x hx).1, keyBits_bound (hs.ok x hx).1⟩
  have h0 : RecP A dom (fun x => (E x).h) fun _ => rec0 :=
    ⟨.zero, .const 0, .zero, .const 0, .zero, .zero, .zero, .zero, .const 0⟩
  exact congr' (match' (G := fun p : X × Rec => p.2) h1 (snd' id') h0.comp)
    fun x _ => by cases keyedFind (s x).recs ((E x).pos (y x)) <;> rfl

theorem put_comp (hT : Tools DA DR DH LS LR good τ approx) (hE : NetP A DA LS LR good τ dom E)
    (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h) {r r' : X → Rec}
    (hr : RecP A dom (fun x => (E x).h) r) (hr' : RecP A dom (fun x => (E x).h) r') :
    SimP A DR DH dom E (fun x => (E x).h) fun x => (E x).put (s x) (y x) (r x) (r' x) := by
  have hp := pos_comp hE hy
  have hk : ∀ {t : X → ℕ}, PN A t dom (fun x => (E x).h) →
      PN A (fun x => (E x).key (t x) (y x)) dom fun x => (E x).h := fun ht =>
    (ht.shl (hE.h.cmul 4)).add hp
  have h1 : Computes A DR (fun x => keyedInsert (s x).recs ((E x).pos (y x)) (r' x)) dom
      (fun x => (E x).h) fun x => (E x).h :=
    comp' (F := fun x => ((s x).recs, (E x).pos (y x), r' x)) hT.recs.insert
      (pair' hs.recs (pair' hp.1 hr'.comp)) 5001
      fun x hx => ⟨(hs.ok x hx).1.1, keyBits_bound (hs.ok x hx).1, keyBits_bound (hs.ok x hx).1⟩
  have h2 : Computes A DH (fun x => keyedErase (s x).heap ((E x).key (r x).nxt (y x))) dom
      (fun x => (E x).h) fun x => (E x).h :=
    comp' (F := fun x => ((s x).heap, (E x).key (r x).nxt (y x))) hT.heap.erase
      (pair' hs.heap (hk hr.nxt).1) 5001
      fun x hx => ⟨(hs.ok x hx).2.1, keyBits_bound (hs.ok x hx).2, keyBits_bound (hs.ok x hx).2⟩
  have hu : Computes A Layout.unit (fun _ => ()) dom (fun x => (E x).h) fun x => (E x).h :=
    zero' (Computes.rewire _ Fin.elim0 fun _ _ _ _ _ => trivial)
  have h3 : Computes A DH (fun x => keyedInsert (keyedErase (s x).heap ((E x).key (r x).nxt (y x)))
      ((E x).key (cutN (E x).wd (r' x).nxt) (y x)) ()) dom (fun x => (E x).h) fun x => (E x).h :=
    comp' (F := fun x => (keyedErase (s x).heap ((E x).key (r x).nxt (y x)),
        (E x).key (cutN (E x).wd (r' x).nxt) (y x), ())) hT.heap.insert
      (pair' h2 (pair' (hk (hE.cutN' hr'.nxt.1)).1 hu)) 5001
      fun x hx => ⟨isKeyed_erase (hs.ok x hx).2.1, keyBits_bound (hs.ok x hx).2.erase,
        keyBits_bound (hs.ok x hx).2.erase⟩
  exact ⟨pair' h1 (pair' h3 hs.bad), fun x hx => (hs.ok x hx).put (hE.ok x hx).h_pos _ _ _⟩

/-- One `touch` takes `O(τ)` word operations. -/
theorem touch_comp (hT : Tools DA DR DH LS LR good τ approx) (hE : NetP A DA LS LR good τ dom E)
    (hs : SimP A DR DH dom E (fun x => (E x).h) s)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h)
    (hn : PN A now dom fun x => (E x).h) {d1 d2 : X → ℤ} {m1 sv : X → Bool}
    (h1 : Computes A .int d1 dom (fun x => (E x).h) fun x => (E x).h)
    (h2 : Computes A .int d2 dom (fun x => (E x).h) fun x => (E x).h)
    (hm : PB A m1 dom fun x => (E x).h) (hv : PB A sv dom fun x => (E x).h) :
    Computes A (simL DR DH)
      (fun x => (E x).touch approx (now x) (s x) (y x) (d1 x) (d2 x) (m1 x) (sv x)) dom
      (fun x => (E x).h) fun x => τ (E x).par := by
  have hr := look_comp hT hE hs hy
  have hs1 := PI.bmod (hr.s1.add (hE.cutI h1)) hE.md
  have ha := arg_comp hE hs1
  have hu := uRaw_comp hT.rule hE hy ha.1 fun x _ => natAbs_cut_lt _ _
  refine let' (G := fun p : X × Option ℤ => (E p.1).put (s p.1) (y p.1) ((E p.1).look (s p.1) (y p.1))
    ((E p.1).timed (now p.1) ((E p.1).change (now p.1) (d1 p.1) (d2 p.1) (m1 p.1) (sv p.1)
      ((E p.1).uFin ((((E p.1).look (s p.1) (y p.1)).s1 + cut (E p.1).wd (d1 p.1)).bmod
        (2 ^ ((E p.1).md + 1))) p.2) ((E p.1).look (s p.1) (y p.1))))) hu ?_
  have hl : ∀ p : X × Option ℤ, dom p.1 ∧ p.2 = (E p.1).uRaw approx (y p.1) ((E p.1).arg
      ((((E p.1).look (s p.1) (y p.1)).s1 + cut (E p.1).wd (d1 p.1)).bmod (2 ^ ((E p.1).md + 1)))) →
      dom p.1 := fun p h => h.1
  have hE' := hE.lift (B := Layout.int.option) hl
  have hs' : SimP (A.prod Layout.int.option) DR DH _ (fun p => E p.1) (fun p => (E p.1).h)
      fun p : X × Option ℤ => s p.1 := ⟨lift' hs.comp hl, fun p hp => hs.ok p.1 (hl p hp)⟩
  have hy' := lift' (B := Layout.int.option) hy hl
  have hr' := look_comp hT hE' hs' hy'
  have hn' : PN (A.prod Layout.int.option) (fun p : X × Option ℤ => now p.1) _ fun p => (E p.1).h :=
    ⟨lift' hn.1 hl, hn.2.imp fun _ hK p hp => hK p.1 (hl p hp)⟩
  have h1' := hE'.cutI (lift' (B := Layout.int.option) h1 hl)
  have h2' := hE'.cutI (lift' (B := Layout.int.option) h2 hl)
  have hs1' := PI.bmod (hr'.s1.add h1') hE'.md
  have hu' := uFin_comp hE' hs1' (snd' id')
  exact hE'.slow (put_comp hT hE' hs' hy' hr' (timed_comp hE' (change_comp hE' hr' hn' h1' h2'
    (hE'.cutI hu'.1) (lift' hm hl) (lift' hv hl)) hn')).comp

theorem nbrs_comp (hT : Tools DA DR DH LS LR good τ approx) (hE : NetP A DA LS LR good τ dom E)
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h) :
    Computes A (Layout.nat.prod .int).list (fun x => (E x).nbrs (y x)) dom (fun x => (E x).h)
      fun x => (E x).h := by
  have h1 : Computes A (Layout.nat.prod .int).list.option (fun x => keyedFind (E x).adj (y x)) dom
      (fun x => (E x).h) fun x => (E x).h :=
    comp' (F := fun x => ((E x).adj, y x)) hT.adj.find (pair' hE.adj hy) 5001 fun x hx =>
      ⟨(hE.ok x hx).keyed, keyBits_bound ⟨(hE.ok x hx).keyed, (hE.ok x hx).key_lt⟩,
        keyBits_bound ⟨(hE.ok x hx).keyed, (hE.ok x hx).key_lt⟩⟩
  exact congr' (match' (G := fun p : X × List (ℕ × ℤ) => p.2) h1 (snd' id') nil')
    fun x _ => by unfold Net.nbrs; cases keyedFind (E x).adj (y x) <;> rfl

end Steps

end CalcProgram

end MinCostFlowRandomizedNearLinear
