module

public import MinCostFlowRandomizedNearLinear.Program.Finish.Search

/-!
# The program of the graph search

Two loops with two arrays each. The first one links the edges with the same tail, and the second one is the
search.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SearchProgram

open Cslib.WordRAM BoxProgram FinishProgram

/-- How a graph is stored. -/
abbrev grL : Layout Gr := Layout.nat.prod (Layout.nat.prod .nat).list

/-- The number of bits of the numbers of the program. -/
def bitsOf (g : Gr) : ℕ := Nat.size g.1 + Nat.size g.2.length

section Access

variable {X : Type*} {L : Layout X} {p : X → Gr} {dom : X → Prop} {h T : X → ℕ}
  (hp : Computes L grL p dom h T)

include hp

theorem computes_length : Computes L .nat (fun x => (p x).2.length) dom h T :=
  comp (F := fun x => (p x).2) (time' := fun _ => 0) (Computes.length (Layout.nat.prod .nat) fun _ => 0)
    (snd hp) 0 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

variable {i : X → ℕ} (hi : Computes L .nat i dom h T) (hlt : ∀ x, dom x → i x < (p x).2.length)

include hi hlt

theorem computes_tl : Computes L .nat (fun x => tl (p x) (i x)) dom h T :=
  fst (CheckProgram.entry (0, 0) (snd hp) hi hlt)

theorem computes_hd : Computes L .nat (fun x => hd (p x) (i x)) dom h T :=
  snd (CheckProgram.entry (0, 0) (snd hp) hi hlt)

end Access

/-- The next number. -/
theorem computes_succ {X : Type*} {L : Layout X} {dom : X → Prop} {h T : X → ℕ} {i n : X → ℕ}
    (hi : Computes L .nat i dom h T) (hn : Computes L .nat n dom h T) (hlt : ∀ x, dom x → i x < n x) :
    Computes L .nat (fun x => i x + 1) dom h T :=
  comp (F := fun x => (i x, n x)) (Computes.succBelow (fun x => x.1 < x.2) (fun _ h => h) fun _ => 0)
    (pair hi hn) 0 hlt (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

/-! ### Linking the edges -/

/-- What the arrays hold before edge `y.2`. -/
structure LInv (y : Gr × ℕ) (a : Fin 2 → List ℕ) : Prop where
  ok : Ok y.1
  le : y.2 ≤ y.1.2.length
  length₀ : (a 0).length = y.1.1
  length₁ : (a 1).length = y.1.2.length
  head : ∀ v < y.1.1, (a 0).getD v 0 = prev y.1 v y.2
  next : ∀ e < y.1.2.length, (a 1).getD e 0 = if e < y.2 then prev y.1 (tl y.1 e) e else 0

/-- One pass: edge `y.2` becomes the last edge of its tail. -/
def lstep (y : Gr × ℕ) (a : Fin 2 → List ℕ) : ℕ × (Fin 2 → List ℕ) :=
  let u := (a 0).getD (tl y.1 y.2) 0
  let a := Function.update a 1 ((a 1).set y.2 u)
  (y.2 + 1, Function.update a 0 ((a 0).set (tl y.1 y.2) (y.2 + 1)))

theorem linv_step {y : Gr × ℕ} {a : Fin 2 → List ℕ} (hI : LInv y a) (hlt : y.2 < y.1.2.length) :
    LInv (y.1, (lstep y a).1) (lstep y a).2 := by
  have ht := hI.ok.tl_lt _ hlt
  have h0 : tl y.1 y.2 < (a 0).length := by rw [hI.length₀]; exact ht
  have h1 : y.2 < (a 1).length := by rw [hI.length₁]; exact hlt
  refine ⟨hI.ok, hlt, ?_, ?_, fun v hv => ?_, fun e he => ?_⟩ <;>
    simp only [lstep, Function.update_self, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Function.update_of_ne]
  · simpa using hI.length₀
  · simpa using hI.length₁
  · rw [getD_set _ _ _ _ h0, hI.head v hv]
    rfl
  · rw [getD_set _ _ _ _ h1, hI.head _ ht, hI.next e he]
    rcases lt_trichotomy e y.2 with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_left h.symm, ite_eq_left (by omega), h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem up_lstep : Up (grL.prod .nat) .nat lstep
    (fun y a => LInv y a ∧ decide (y.2 < y.1.2.length) = true) (fun y => bitsOf y.1) := by
  let d : Gr × ℕ → Prop := fun y => Ok y.1 ∧ y.2 < y.1.2.length
  have h0 := ident (grL.prod .nat) d (fun y => bitsOf y.1) (fun _ => 0)
  have ht := computes_tl (fst h0) (snd h0) fun _ h => h.2
  let d₂ : (Gr × ℕ) × ℕ → Prop := fun z => d z.1
  have g0 := ident ((grL.prod .nat).prod .nat) d₂ (fun z => bitsOf z.1.1) (fun _ => 0)
  have ht₂ := computes_tl (fst (fst g0)) (snd (fst g0)) fun _ h => h.2
  have hs₂ := computes_succ (snd (fst g0)) (computes_length (fst (fst g0))) fun _ h => h.2
  let D₂ : (Gr × ℕ) × ℕ → (Fin 2 → List ℕ) → Prop := fun z a => d z.1 ∧
    (a 0).length = z.1.1.1 ∧ (a 1).length = z.1.1.2.length
  have w1 := Up.write (q := 2) (D := D₂) 1 (snd (fst g0)) (snd g0) fun z a h => ⟨h.1, by
    rw [h.2.2]; exact h.1.2⟩
  have w0 := Up.write (q := 2) (D := D₂) 0 ht₂ hs₂ fun z a h => ⟨h.1, by
    rw [h.2.1]; exact h.1.1.tl_lt _ h.1.2⟩
  have w2 := Up.pure (q := 2) (D := fun z _ => d₂ z) (fun _ _ _ _ h => h) hs₂ fun _ _ h => h
  have hbody := w1.seq (w0.seq w2 fun _ _ h => h.1) fun z a h => ⟨h.1, by simpa using h.2.1, by
    simpa using h.2.2⟩
  have hread := Up.read (q := 2) (D := fun y a => LInv y a ∧ d y) 0 ht fun y a h => ⟨h.2, by
    rw [h.1.length₀]; exact h.2.1.tl_lt _ h.2.2⟩
  exact (hread.bind hbody fun y a h => ⟨h.2, h.1.length₀, h.1.length₁⟩).weaken
    (fun y a h => ⟨h.1, h.1.ok, by simpa using h.2⟩) fun _ _ _ => rfl

/-- The program that links the edges. -/
theorem exists_linked : ∃ H X : Gr → List ℕ, (∀ g, Ok g → Linked g (H g) (X g)) ∧
    Computes grL Layout.nat.list H Ok bitsOf (fun g => g.1 + g.2.length) ∧
    Computes grL Layout.nat.list X Ok bitsOf fun g => g.1 + g.2.length := by
  have h0 := ident grL Ok bitsOf (fun _ => 0)
  have g0 := ident (grL.prod .nat) (fun y => Ok y.1) (fun y => bitsOf y.1) (fun _ => 0)
  refine Exists.elim (exists_loop (A := grL) (q := 2) (dom := Ok) (h := bitsOf)
    (T := fun g => g.1 + g.2.length) (S := .nat) (fun _ _ _ _ h => h)
    (go := fun y : Gr × ℕ => decide (y.2 < y.1.2.length)) (f := lstep) (s₀ := fun _ => 0)
    (n := fun g => ![g.1, g.2.length]) LInv (fun y _ => y.1.2.length - y.2)
    (fun _ _ h => h.ok) (natLt (snd g0) (computes_length (fst g0))) up_lstep ?_
    (natConst 0 _ _ _) ?_ ?_ 2 ?_) ?_
  · intro y a hI hg
    have hg : y.2 < y.1.2.length := by simpa using hg
    refine ⟨linv_step hI hg, ?_⟩
    simp only [lstep]
    omega
  · intro i
    fin_cases i
    · exact fst h0
    · exact computes_length h0
  · intro g hg
    refine ⟨hg, Nat.zero_le _, by simp, by simp, fun v hv => ?_, fun j hj => ?_⟩
    · simp [prev, List.getD_eq_getElem?_getD, hv]
    · simp [List.getD_eq_getElem?_getD, hj]
  · intro g _
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · rintro G ⟨hG, hc⟩
    refine ⟨fun g => G g 0, fun g => G g 1, fun g hg => ?_, hc 0, hc 1⟩
    obtain ⟨s, hI, hs⟩ := hG g hg
    have hs : ¬ s < g.2.length := by simpa using hs
    obtain rfl : s = g.2.length := le_antisymm hI.le (not_lt.1 hs)
    exact ⟨hg, hI.length₀, hI.length₁, hI.head, fun e he => (hI.next e he).trans (ite_eq_left he)⟩

/-! ### The search -/

/-- How the input of the search is stored. -/
abbrev sL : Layout SIn := grL.prod (Layout.nat.list.prod Layout.nat.list)

/-- How the state is stored. -/
abbrev stL : Layout St := Layout.nat.prod .nat

/-- The inputs of a pass. -/
structure Pass (y : SIn × St) : Prop where
  linked : Linked y.1.1 y.1.2.1 y.1.2.2
  ptr_le : y.2.1 ≤ y.1.1.2.length
  top_le : y.2.2 ≤ y.1.1.1

theorem Inv.pass {y : SIn × St} {a : Fin 2 → List ℕ} (h : Inv y a) : Pass y :=
  ⟨h.linked, h.ptr_le, (Nat.le_add_right _ _).trans h.room⟩

/-- There is room for one more vertex on the stack. -/
theorem Inv.top_lt {y : SIn × St} {a : Fin 2 → List ℕ} (h : Inv y a) (hp : 0 < y.2.1)
    (hm : (a 0).getD (hd y.1.1 (y.2.1 - 1)) 0 = 0) : y.2.2 < y.1.1.1 := by
  have h1 := h.ptr_le
  have hu := h.linked.ok.hd_lt (y.2.1 - 1) (by omega)
  have h2 := sum_mark (fun _ => 1) (a 0) y.1.1.1 _ hu (by rw [h.lengthM]; exact hu) hm
  have h3 := h.room
  omega

section PassAccess

variable {X : Type*} {L : Layout X} {p : X → SIn × St} {dom : X → Prop} {T : X → ℕ}
  (hp : Computes L (sL.prod stL) p dom (fun x => bitsOf (p x).1.1) T) (hd' : ∀ x, dom x → Pass (p x))

include hp hd'

/-- The number of the current edge. -/
theorem computes_edge : Computes L .nat (fun x => (p x).2.1 - 1) dom (fun x => bitsOf (p x).1.1) T :=
  (Nn.sub ⟨fst (snd hp), 1, fun x hx => by
    have := Nat.size_le_size (hd' x hx).ptr_le
    simp only [bitsOf]; omega⟩ (Nn.const 1)).1

/-- The place of the top of the stack. -/
theorem computes_top : Computes L .nat (fun x => (p x).2.2 - 1) dom (fun x => bitsOf (p x).1.1) T :=
  (Nn.sub ⟨snd (snd hp), 1, fun x hx => by
    have := Nat.size_le_size (hd' x hx).top_le
    simp only [bitsOf]; omega⟩ (Nn.const 1)).1

variable (hpos : ∀ x, dom x → 0 < (p x).2.1)

include hpos

omit hp in
theorem edge_lt (x : X) (hx : dom x) : (p x).2.1 - 1 < (p x).1.1.2.length := by
  have := (hd' x hx).ptr_le; have := hpos x hx; omega

theorem computes_head : Computes L .nat (fun x => hd (p x).1.1 ((p x).2.1 - 1)) dom
    (fun x => bitsOf (p x).1.1) T :=
  computes_hd (fst (fst hp)) (computes_edge hp hd') (edge_lt hd' hpos)

theorem computes_next : Computes L .nat (fun x => (p x).1.2.2.getD ((p x).2.1 - 1) 0) dom
    (fun x => bitsOf (p x).1.1) T :=
  CheckProgram.entry 0 (snd (snd (fst hp))) (computes_edge hp hd') fun x hx => by
    rw [(hd' x hx).linked.lengthX]; exact edge_lt hd' hpos x hx

end PassAccess

theorem up_step : Up (sL.prod stL) stL step
    (fun y a => Inv y a ∧ decide (0 < y.2.1 + y.2.2) = true) (fun y => bitsOf y.1.1) := by
  have hW : stL.IsWords := fun _ _ _ _ h => h
  have h0 := ident (sL.prod stL) Pass (fun y => bitsOf y.1.1) (fun _ => 0)
  -- the pointer is at an edge
  let d₁ : SIn × St → Prop := fun y => Pass y ∧ 0 < y.2.1
  have h1 := ident (sL.prod stL) d₁ (fun y => bitsOf y.1.1) (fun _ => 0)
  have hread := Up.read (q := 2) (D := fun y a => Inv y a ∧ 0 < y.2.1) 0
    (computes_head h1 (fun _ h => h.1) fun _ h => h.2) fun y a h => ⟨⟨h.1.pass, h.2⟩, by
      rw [h.1.lengthM]; exact h.1.linked.ok.hd_lt _ (by have := h.1.ptr_le; have := h.2; omega)⟩
  let D₂ : (SIn × St) × ℕ → (Fin 2 → List ℕ) → Prop := fun z a =>
    (Inv z.1 a ∧ 0 < z.1.2.1) ∧ z.2 = (a 0).getD (hd z.1.1.1 (z.1.2.1 - 1)) 0
  have g1 := ident ((sL.prod stL).prod .nat) (fun z => d₁ z.1) (fun z => bitsOf z.1.1.1) (fun _ => 0)
  have hnext := computes_next (fst g1) (fun _ h => h.1) fun _ h => h.2
  -- the head has a mark
  have hA := Up.pure (q := 2) (D := fun z a => D₂ z a ∧ decide (0 < z.2) = true) hW
    (pair hnext (snd (snd (fst g1)))) fun z a h => ⟨h.1.1.1.pass, h.1.1.2⟩
  -- the head has no mark
  let d₃ : (SIn × St) × ℕ → Prop := fun z => d₁ z.1 ∧ z.1.2.2 < z.1.1.1.1
  have g3 := ident ((sL.prod stL).prod .nat) d₃ (fun z => bitsOf z.1.1.1) (fun _ => 0)
  have hhead₃ := computes_head (fst g3) (fun _ h => h.1.1) fun _ h => h.1.2
  have hsucc := computes_succ (snd (snd (fst g3))) (fst (fst (fst (fst g3)))) fun _ h => h.2
  let D₃ : (SIn × St) × ℕ → (Fin 2 → List ℕ) → Prop := fun z a => d₃ z ∧
    (a 0).length = z.1.1.1.1 ∧ (a 1).length = z.1.1.1.1
  have w0 := Up.write (q := 2) (D := D₃) 0 hhead₃ (natConst 1 _ _ _) fun z a h => ⟨h.1, by
    rw [h.2.1]
    exact h.1.1.1.linked.ok.hd_lt _ (edge_lt (p := fun z : (SIn × St) × ℕ => z.1) (dom := d₃)
      (fun _ h => h.1.1) (fun _ h => h.1.2) z h.1)⟩
  have w1 := Up.write (q := 2) (D := D₃) 1 (snd (snd (fst g3))) hhead₃ fun z a h => ⟨h.1, by
    rw [h.2.2]; exact h.1.2⟩
  have w2 := Up.pure (q := 2) (D := fun z _ => d₃ z) hW
    (pair (computes_next (fst g3) (fun _ h => h.1.1) fun _ h => h.1.2) hsucc) fun _ _ h => h
  have hB := w0.seq (w1.seq w2 fun _ _ h => h.1) fun z a h => ⟨h.1, by simpa using h.2.1, by
    simpa using h.2.2⟩
  have hbranch := Up.ite (D := D₂) (natLt (natConst 0 _ _ _) (snd g1))
    (fun z a h => ⟨h.1.1.pass, h.1.2⟩) hA (hB.weaken (fun z a h => by
      have hz : z.2 = 0 := by simpa using h.2
      exact ⟨⟨⟨h.1.1.1.pass, h.1.1.2⟩, h.1.1.1.top_lt h.1.1.2 (h.1.2.symm.trans hz)⟩,
        h.1.1.1.lengthM, h.1.1.1.lengthK⟩) fun _ _ _ => rfl)
  have hpos := hread.bind hbranch fun y a h => ⟨h, rfl⟩
  -- the pointer is at no edge
  have hreadK := Up.read (q := 2) (D := fun y a => Inv y a ∧ 0 < y.2.2) 1
    (computes_top h0 fun _ h => h) fun y a h => ⟨h.1.pass, by
      have := h.1.pass.top_le; have := h.2
      rw [h.1.lengthK]; omega⟩
  have g4 := ident ((sL.prod stL).prod .nat) (fun z => Pass z.1 ∧ z.2 < z.1.1.1.1)
    (fun z => bitsOf z.1.1.1) (fun _ => 0)
  have hC := Up.pure (q := 2) (D := fun z _ => Pass z.1 ∧ z.2 < z.1.1.1.1) hW
    (pair (CheckProgram.entry 0 (fst (snd (fst (fst g4)))) (snd g4) fun z h => by
      rw [h.1.linked.lengthH]; exact h.2) (computes_top (fst g4) fun _ h => h.1)) fun _ _ h => h
  have hzero := hreadK.bind hC fun y a h => ⟨h.1.pass, (h.1.stack _ (Nat.sub_lt h.2 one_pos)).1⟩
  refine Up.weaken (Up.ite (D := fun y a => Inv y a ∧ 0 < y.2.1 + y.2.2)
    (natLt (natConst 0 _ _ _) (fst (snd h0))) (fun _ _ h => h.1.pass)
    (hpos.weaken (fun y a h => ⟨h.1.1, by simpa using h.2⟩) fun _ _ _ => rfl)
    (hzero.weaken (fun y a h => ⟨h.1.1, by
      have h1 := h.1.2
      have h2 : y.2.1 = 0 := by simpa using h.2
      omega⟩) fun _ _ _ => rfl)) (fun y a h => ⟨h.1, by simpa using h.2⟩) fun _ _ _ => rfl

/-- The program of the search, for linked edges. -/
theorem exists_search : ∃ M : SIn → List ℕ, (∀ x, Linked x.1 x.2.1 x.2.2 → (M x).length = x.1.1 ∧
      ∀ v < x.1.1, (M x).getD v 0 ≠ 0 ↔ Relation.TransGen (Edge x.1) (x.1.1 - 1) v) ∧
    Computes sL Layout.nat.list M (fun x => Linked x.1 x.2.1 x.2.2) (fun x => bitsOf x.1)
      fun x => x.1.1 + x.1.2.length := by
  have h0 := ident sL (fun x => Linked x.1 x.2.1 x.2.2) (fun x => bitsOf x.1) (fun _ => 0)
  have g0 := ident (sL.prod stL) (fun y => Linked y.1.1 y.1.2.1 y.1.2.2) (fun y => bitsOf y.1.1)
    (fun _ => 0)
  -- the loop goes on while the pointer or the height of the stack is positive
  have hgo : Computes (sL.prod stL) .bool (fun y => decide (0 < y.2.1 + y.2.2))
      (fun y => Linked y.1.1 y.1.2.1 y.1.2.2) (fun y => bitsOf y.1.1) (fun _ => 0) :=
    BoxProgram.congr (BoxProgram.ite (natLt (natConst 0 _ _ _) (fst (snd g0)))
      (BoxProgram.mono (TreeFast.boolConst true) (fun _ h => h) 0 fun _ _ => by omega)
      (natLt (natConst 0 _ _ _) (snd (snd g0)))) fun y _ => by
        by_cases h : 0 < y.2.1
        · simp [h]
        · have h : y.2.1 = 0 := by omega
          simp [h]
  have hstart : Computes sL .nat (fun x => x.2.1.getD (x.1.1 - 1) 0) (fun x => Linked x.1 x.2.1 x.2.2)
      (fun x => bitsOf x.1) (fun _ => 0) :=
    CheckProgram.entry 0 (fst (snd h0)) (Nn.sub ⟨fst (fst h0), 1, fun x _ => by
      simp only [bitsOf]; omega⟩ (Nn.const 1)).1 fun x hx => by
        rw [hx.lengthH]; exact Nat.sub_lt hx.ok.pos one_pos
  refine Exists.elim (exists_loop (A := sL) (q := 2) (dom := fun x => Linked x.1 x.2.1 x.2.2)
    (h := fun x => bitsOf x.1) (T := fun x => x.1.1 + x.1.2.length) (S := stL)
    (fun _ _ _ _ h => h) (f := step) (s₀ := fun x => (x.2.1.getD (x.1.1 - 1) 0, 0))
    (n := fun x _ => x.1.1) Inv pot (fun _ _ h => h.linked) hgo up_step
    (fun y a hI hg => inv_step hI (by have : 0 < y.2.1 + y.2.2 := by simpa using hg
                                      omega))
    (pair hstart (natConst 0 _ _ _)) (fun _ => fst (fst h0)) (fun x hx => inv_start hx) 3 ?_) ?_
  · intro x hx
    have := pot_start hx
    simp only [Fin.sum_univ_two]
    omega
  · rintro G ⟨hG, hc⟩
    refine ⟨fun x => G x 0, fun x hx => ?_, hc 0⟩
    obtain ⟨⟨p, t⟩, hI, hs⟩ := hG x hx
    have hs : ¬ 0 < p + t := by simpa using hs
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ t = 0 := by omega
    exact ⟨hI.lengthM, fun v hv => inv_end hI hv⟩

/-- **Graph search.** One program marks, in linear time, the vertices that can be reached from the last
vertex by at least one edge. -/
theorem exists_reach : ∃ M : Gr → List ℕ, (∀ g, Ok g → (M g).length = g.1 ∧
      ∀ v < g.1, (M g).getD v 0 ≠ 0 ↔ Relation.TransGen (Edge g) (g.1 - 1) v) ∧
    Computes grL Layout.nat.list M Ok bitsOf fun g => g.1 + g.2.length := by
  obtain ⟨H, X, hL, hH, hX⟩ := exists_linked
  obtain ⟨M, hM, hc⟩ := exists_search
  exact ⟨fun g => M (g, H g, X g), fun g hg => hM _ (hL g hg),
    comp hc (pair (ident _ _ _ _) (pair hH hX)) 1 hL (fun _ _ => by dsimp only; omega)
      fun _ _ => by dsimp only; omega⟩

end SearchProgram

end MinCostFlowRandomizedNearLinear
