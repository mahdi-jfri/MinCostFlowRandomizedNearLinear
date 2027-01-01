module

public import MinCostFlowRandomizedNearLinear.Program.Section6.Algorithm

/-!
# Lemma 5.6(b): programs for the formulas of Algorithm 4

Every formula on one record takes `O(h)` word operations, apart from the call of the program for the row rules.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ X Y : Type*}

/-! ## Layouts -/

/-- How the fixed data are stored. -/
def netL (DA : Layout (List (ℕ × List (ℕ × ℤ)))) (LS : Layout S) (LR : Layout ρ) : Layout (Net S ρ) :=
  (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod
    (LS.prod (LR.list.prod DA)))))).comap fun E => (E.h, E.q, E.lh, E.lT, E.par, E.row, E.adj)

/-- How a record is stored. -/
def recL : Layout Rec :=
  (Layout.int.prod (Layout.nat.prod (Layout.int.prod (Layout.nat.prod (Layout.int.prod (Layout.int.prod
    (Layout.int.prod (Layout.int.prod .nat)))))))).comap fun r =>
      (r.mem, r.tm, r.om, r.last, r.s1, r.u, r.s2, r.acc, r.nxt)

/-- What the program assumes about the fixed data, apart from the numbers of neighbors. -/
structure NetOk (good : ℕ → S → ρ → Prop) (τ : S → ℕ) (E : Net S ρ) : Prop where
  h_pos : 1 ≤ E.h
  q_le : E.q ≤ 4 * E.h
  lh_le : E.lh ≤ E.h
  lT_le : E.lT ≤ 2000 * E.h
  good_row : ∀ a ∈ E.row, good E.h E.par a
  le_τ : E.h ≤ τ E.par
  keyed : IsKeyed E.adj
  key_lt : ∀ a ∈ E.adj, a.1 < 2 ^ (5000 * E.h)

/-! ## Formulas on the fixed data and on one record -/

section Formulas

variable {A : Layout X} {DA : Layout (List (ℕ × List (ℕ × ℤ)))} {LS : Layout S} {LR : Layout ρ}
  {good : ℕ → S → ρ → Prop} {τ : S → ℕ} {dom : X → Prop} {E : X → Net S ρ}

variable (A DA LS LR good τ dom E) in
/-- The fixed data `E` are an input. -/
structure NetP : Prop where
  comp : Computes A (netL DA LS LR) E dom (fun x => (E x).h) fun x => (E x).h
  ok : ∀ x, dom x → NetOk good τ (E x)

namespace NetP

variable (hE : NetP A DA LS LR good τ dom E)

theorem lift {B : Layout Y} {dom' : X × Y → Prop} (hE : NetP A DA LS LR good τ dom E)
    (h : ∀ p, dom' p → dom p.1) : NetP (A.prod B) DA LS LR good τ dom' fun p => E p.1 :=
  ⟨lift' hE.comp h, fun p hp => hE.ok p.1 (h p hp)⟩

include hE

theorem tup : Computes A (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod
    (LS.prod (LR.list.prod DA))))))
    (fun x => ((E x).h, (E x).q, (E x).lh, (E x).lT, (E x).par, (E x).row, (E x).adj)) dom
    (fun x => (E x).h) fun x => (E x).h := hE.comp

theorem h : PE A (fun x => (E x).h) dom fun x => (E x).h :=
  .of_le (fst' hE.tup) fun _ _ => le_rfl

theorem q : PE A (fun x => (E x).q) dom fun x => (E x).h :=
  ⟨fst' (snd' hE.tup), 4, fun x hx => by have := (hE.ok x hx).q_le; dsimp only; omega⟩

theorem lh : PE A (fun x => (E x).lh) dom fun x => (E x).h :=
  .of_le (fst' (snd' (snd' hE.tup))) fun x hx => (hE.ok x hx).lh_le

theorem lT : PE A (fun x => (E x).lT) dom fun x => (E x).h :=
  ⟨fst' (snd' (snd' (snd' hE.tup))), 2000, fun x hx => by
    have := (hE.ok x hx).lT_le; dsimp only; omega⟩

theorem par : Computes A LS (fun x => (E x).par) dom (fun x => (E x).h) fun x => (E x).h :=
  fst' (snd' (snd' (snd' (snd' hE.tup))))

theorem row : Computes A LR.list (fun x => (E x).row) dom (fun x => (E x).h) fun x => (E x).h :=
  fst' (snd' (snd' (snd' (snd' (snd' hE.tup)))))

theorem adj : Computes A DA (fun x => (E x).adj) dom (fun x => (E x).h) fun x => (E x).h :=
  snd' (snd' (snd' (snd' (snd' (snd' hE.tup)))))

theorem g : PE A (fun x => (E x).g) dom fun x => (E x).h :=
  ((hE.h.cmul 1024).add hE.q).add (.const 8)

theorem q8 : PE A (fun x => (E x).q + 8) dom fun x => (E x).h := hE.q.add (.const 8)

theorem wd : PE A (fun x => (E x).wd) dom fun x => (E x).h := hE.h.cmul 4000

theorem md : PE A (fun x => (E x).md) dom fun x => (E x).h := hE.h.cmul 3000

/-- `h ≤ τ`. -/
theorem slow {LY : Layout Y} {F : X → Y}
    (h : Computes A LY F dom (fun x => (E x).h) fun x => (E x).h) :
    Computes A LY F dom (fun x => (E x).h) fun x => τ (E x).par :=
  slow' h 1 fun x hx => by have := (hE.ok x hx).le_τ; omega

/-- A cut that comes from memory. -/
theorem cutI {F : X → ℤ} (hF : Computes A .int F dom (fun x => (E x).h) fun x => (E x).h) :
    PI A (fun x => cut (E x).wd (F x)) dom fun x => (E x).h := .cut hE.wd hF

theorem cutN' {F : X → ℕ} (hF : Computes A .nat F dom (fun x => (E x).h) fun x => (E x).h) :
    PN A (fun x => cutN (E x).wd (F x)) dom fun x => (E x).h := .cut hE.wd hF

end NetP

section Basic

variable {sz : X → ℕ}

theorem PI.rnd {e : X → ℕ} {F : X → ℤ} (he : PE A e dom sz) (hF : PI A F dom sz) :
    PI A (fun x => CalcProgram.rnd (e x) (F x)) dom sz :=
  ((hF.add (PI.ofNat (PN.pow (he.sub (.const 1))))).shr he).congr fun x => by
    unfold CalcProgram.rnd
    push_cast
    rfl

theorem PI.sgn {F : X → ℤ} (hF : PI A F dom sz) : PI A (fun x => CalcProgram.sgn (F x)) dom sz :=
  (PI.ite₀ (PB.isNeg hF) (PI.neg (PI.ofNat (.const 1)))
    (PI.ite₀ (PB.ilt .zero hF) (PI.ofNat (.const 1)) .zero)).congr fun x => by
    simp [CalcProgram.sgn]

theorem PN.ceilDiv {a b : X → ℕ} (ha : PN A a dom sz) (hb : PN A b dom sz) :
    PN A (fun x => CalcProgram.ceilDiv (a x) (b x)) dom sz :=
  ((ha.add hb).sub (.const 1)).div hb

theorem PI.beta {h g : X → ℕ} {w : X → ℤ} (hh : PE A h dom sz) (hg : PE A g dom sz)
    (hw : PI A w dom sz) : PI A (fun x => betaI (h x) (g x) (w x)) dom sz := by
  have hw' := PN.natAbs hw
  have hk := PE.minLeft (hw'.shr hg) ((hh.cmul 256).add (.const 1))
  have hv := (PN.pow ((hh.cmul 256).add hg)).min
    (((((PN.pow hg).add hw').sub (hk.pn.shl hg)).shl hk).sub (PN.pow hg))
  exact (PI.ite₀ (PB.isNeg hw) (PI.ofNat hv).neg (PI.ofNat hv)).congr fun x => by
    simp only [betaI, decide_eq_true_eq]

end Basic

variable (A dom) in
/-- The record `r` is an input, and its numbers have `O(sz)` bits. -/
structure RecP (sz : X → ℕ) (r : X → Rec) : Prop where
  mem : PI A (fun x => (r x).mem) dom sz
  tm : PN A (fun x => (r x).tm) dom sz
  om : PI A (fun x => (r x).om) dom sz
  last : PN A (fun x => (r x).last) dom sz
  s1 : PI A (fun x => (r x).s1) dom sz
  u : PI A (fun x => (r x).u) dom sz
  s2 : PI A (fun x => (r x).s2) dom sz
  acc : PI A (fun x => (r x).acc) dom sz
  nxt : PN A (fun x => (r x).nxt) dom sz

theorem RecP.comp {sz : X → ℕ} {r : X → Rec} (hr : RecP A dom sz r) : Computes A recL r dom sz sz :=
  pair' hr.mem.1 (pair' hr.tm.1 (pair' hr.om.1 (pair' hr.last.1 (pair' hr.s1.1 (pair' hr.u.1
    (pair' hr.s2.1 (pair' hr.acc.1 hr.nxt.1)))))))

theorem RecP.norm {r : X → Rec} (hE : NetP A DA LS LR good τ dom E)
    (hr : Computes A recL r dom (fun x => (E x).h) fun x => (E x).h) :
    RecP A dom (fun x => (E x).h) fun x => (E x).norm (r x) := by
  have h : Computes A (Layout.int.prod (Layout.nat.prod (Layout.int.prod (Layout.nat.prod
      (Layout.int.prod (Layout.int.prod (Layout.int.prod (Layout.int.prod .nat))))))))
      (fun x => ((r x).mem, (r x).tm, (r x).om, (r x).last, (r x).s1, (r x).u, (r x).s2, (r x).acc,
        (r x).nxt)) dom (fun x => (E x).h) fun x => (E x).h := hr
  have h2 := snd' h
  have h3 := snd' h2
  have h4 := snd' h3
  have h5 := snd' h4
  have h6 := snd' h5
  have h7 := snd' h6
  have h8 := snd' h7
  exact ⟨hE.cutI (fst' h), hE.cutN' (fst' h2), hE.cutI (fst' h3), hE.cutN' (fst' h4),
    hE.cutI (fst' h5), hE.cutI (fst' h6), hE.cutI (fst' h7), hE.cutI (fst' h8), hE.cutN' (snd' h8)⟩

variable {r : X → Rec} {now : X → ℕ}

theorem rate_comp (hE : NetP A DA LS LR good τ dom E) (hr : RecP A dom (fun x => (E x).h) r) :
    PI A (fun x => (E x).rate (r x)) dom fun x => (E x).h :=
  (PI.rnd ((hE.g.add (hE.h.cmul 130)).sub hE.q8)
    (hr.s2.sub ((hr.s1.sub hr.u).shl (hE.h.cmul 65)))).sub
    ((PI.ofNat (.const 260)).mul (PI.sgn (PI.beta hE.h hE.g hr.om)))

theorem cur_comp (hE : NetP A DA LS LR good τ dom E) (hr : RecP A dom (fun x => (E x).h) r)
    (hn : PN A now dom fun x => (E x).h) :
    PI A (fun x => (E x).cur (now x) (r x)) dom fun x => (E x).h :=
  hr.mem.add ((rate_comp hE hr).mul (PI.ofNat (hn.sub hr.tm)))

theorem slowTime_comp (hE : NetP A DA LS LR good τ dom E) (hr : RecP A dom (fun x => (E x).h) r) :
    PN A (fun x => (E x).slowTime (r x)) dom fun x => (E x).h :=
  hr.last.add (PN.ceilDiv (PN.pow (hE.g.add ((hE.h.cmul 1024).sub (.const 8))))
    ((PN.pow hE.g).add (PN.natAbs (PI.beta hE.h hE.g hr.om))))

theorem next_comp (hE : NetP A DA LS LR good τ dom E) (hr : RecP A dom (fun x => (E x).h) r)
    (hn : PN A now dom fun x => (E x).h) :
    PN A (fun x => (E x).next (now x) (r x)) dom fun x => (E x).h := by
  have hθ : PN A (fun x => 2 ^ ((E x).g - 8)) dom fun x => (E x).h := PN.pow (hE.g.sub (.const 8))
  have hd := hr.mem.sub hr.om
  have hk := rate_comp hE hr
  have h1 := hn.max (slowTime_comp hE hr)
  have h2 := hn.add (PN.ceilDiv (PN.natAbs (PI.ite₀ (PB.ilt .zero hk) ((PI.ofNat hθ).sub hd)
    ((PI.ofNat hθ).add hd))) (PN.natAbs hk))
  exact (PN.ite₀ (PB.lt (PN.natAbs hd) hθ)
    (PN.ite₀ (PB.lt (PN.natAbs hk) (.const 1)) h1 (h1.min h2)) hn).congr fun x => by
      simp only [Net.next, decide_eq_true_eq]
      push_cast
      rfl

theorem change_comp (hE : NetP A DA LS LR good τ dom E) (hr : RecP A dom (fun x => (E x).h) r)
    (hn : PN A now dom fun x => (E x).h) {d1 d2 u : X → ℤ} {m1 sv : X → Bool}
    (h1 : PI A (fun x => cut (E x).wd (d1 x)) dom fun x => (E x).h)
    (h2 : PI A (fun x => cut (E x).wd (d2 x)) dom fun x => (E x).h)
    (hu : PI A (fun x => cut (E x).wd (u x)) dom fun x => (E x).h)
    (hm : PB A m1 dom fun x => (E x).h) (hs : PB A sv dom fun x => (E x).h) :
    RecP A dom (fun x => (E x).h)
      fun x => (E x).change (now x) (d1 x) (d2 x) (m1 x) (sv x) (u x) (r x) where
  mem := cur_comp hE hr hn
  tm := hn
  om := PI.ite₀ hs (cur_comp hE hr hn) hr.om
  last := PN.ite₀ hs hn hr.last
  s1 := PI.bmod (hr.s1.add h1) hE.md
  u := PI.ite₀ hm hu hr.u
  s2 := PI.bmod (hr.s2.add h2) hE.md
  acc := PI.ite₀ hs (hr.acc.add ((PI.beta hE.h hE.g hr.om).mul (PI.ofNat (hn.sub hr.last)))) hr.acc
  nxt := .const 0

theorem timed_comp (hE : NetP A DA LS LR good τ dom E) (hr : RecP A dom (fun x => (E x).h) r)
    (hn : PN A now dom fun x => (E x).h) :
    RecP A dom (fun x => (E x).h) fun x => (E x).timed (now x) (r x) :=
  { hr with nxt := next_comp hE hr hn }

/-! ## The proposal -/

variable {approx : ℕ × S × ρ × ℤ → ℤ}

/-- The call of the program for the row rules takes `O(τ)` word operations. -/
theorem uRaw_comp (hrule : Computes (Layout.nat.prod (LS.prod (LR.prod .int))) .int approx
      (fun x => good x.1 x.2.1 x.2.2.1 ∧ |x.2.2.2| ≤ 2 ^ (1400 * x.1)) (fun x => x.1) fun x => τ x.2.1)
    (hE : NetP A DA LS LR good τ dom E) {y : X → ℕ} {ζ : X → ℤ}
    (hy : Computes A .nat y dom (fun x => (E x).h) fun x => (E x).h)
    (hζ : Computes A .int ζ dom (fun x => (E x).h) fun x => (E x).h)
    (hb : ∀ x, dom x → (ζ x).natAbs < 2 ^ (1400 * (E x).h)) :
    Computes A Layout.int.option (fun x => (E x).uRaw approx (y x) (ζ x)) dom (fun x => (E x).h)
      fun x => τ (E x).par := by
  refine match' (F := fun x => (E x).row[y x]?) (G := fun p : X × ρ =>
    some (approx ((E p.1).h, (E p.1).par, p.2, ζ p.1))) (hE.slow (getElem?' hE.row hy)) (some' ?_) none'
  have hl : ∀ p : X × ρ, dom p.1 ∧ (E p.1).row[y p.1]? = some p.2 → dom p.1 := fun p h => h.1
  refine comp' (F := fun p : X × ρ => ((E p.1).h, (E p.1).par, p.2, ζ p.1)) hrule
    (pair' (lift' (hE.slow hE.h.1) hl) (pair' (lift' (hE.slow hE.par) hl) (pair' (snd' id') (lift' (hE.slow hζ) hl)))) 1
    fun p hp => ⟨⟨?_, ?_⟩, by dsimp only; omega, by dsimp only; omega⟩
  · exact (hE.ok p.1 hp.1).good_row _ (List.mem_of_getElem? hp.2)
  · have := hb p.1 hp.1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this.le

theorem arg_comp (hE : NetP A DA LS LR good τ dom E) {s1 : X → ℤ} (h1 : PI A s1 dom fun x => (E x).h) :
    PI A (fun x => (E x).arg (s1 x)) dom fun x => (E x).h :=
  .cut (hE.h.cmul 1400) (h1.shl ((hE.h.cmul 1100).sub ((hE.g.add (hE.h.cmul 65)).add hE.lh))).1

/-- The proposal, when the value of the row rule is an input. -/
theorem uFin_comp (hE : NetP A DA LS LR good τ dom E) {s1 : X → ℤ} {o : X → Option ℤ}
    (h1 : PI A s1 dom fun x => (E x).h)
    (ho : Computes A Layout.int.option o dom (fun x => (E x).h) fun x => (E x).h) :
    PI A (fun x => (E x).uFin (s1 x) (o x)) dom fun x => (E x).h := by
  have hc : PI A (fun x => cut (320 * (E x).h) ((o x).getD 0))
      (fun x => dom x ∧ (o x).isSome = true) fun x => (E x).h :=
    .cut ⟨sub' (hE.h.cmul 320).1 fun _ h => h.1, (hE.h.cmul 320).2.imp fun _ hK x hx => hK x hx.1⟩
      (getD' 0 (sub' ho fun _ h => h.1) fun _ h => h.2)
  have hE' : NetP A DA LS LR good τ (fun x => dom x ∧ (o x).isSome = true) E :=
    ⟨sub' hE.comp fun _ h => h.1, fun x hx => hE.ok x hx.1⟩
  refine (PI.ite (c := fun x => (o x).isSome) (isSome' ho)
    ((PI.rnd (((hE'.h.cmul 8).sub hE'.q8).sub hE'.lh) hc).shl
      ((hE'.g.add (hE'.h.cmul 65)).sub hE'.q8)) (h1.sub_dom fun _ h => h.1)).congr fun x => ?_
  cases h : o x <;> simp [Net.uFin]

end Formulas

end CalcProgram

end MinCostFlowRandomizedNearLinear
