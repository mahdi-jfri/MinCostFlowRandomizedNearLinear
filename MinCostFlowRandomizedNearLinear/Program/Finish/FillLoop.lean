module

public import MinCostFlowRandomizedNearLinear.Program.Check.Access
public import MinCostFlowRandomizedNearLinear.Program.Finish.Fill
public import MinCostFlowRandomizedNearLinear.Program.Finish.Tools

/-!
# The program for Lemma 4.21(a)

A loop over the given arcs with two arrays: how much of the amount of each group is given away, and the new
flow.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace FillProgram

open Matrix Cslib.WordRAM BoxProgram FinishProgram

/-! ### The program -/

theorem getD_set (l : List ℕ) (i j v : ℕ) (hi : i < l.length) :
    (l.set i v).getD j 0 = if i = j then v else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> simp

/-- How the input is stored. -/
abbrev inL : Layout In := Prepared.layout.prod Layout.nat.list

/-- What the arrays hold before arc `y.2`: how much of each group is given away, and the new flow. -/
structure Inv (y : In × ℕ) (a : Fin 2 → List ℕ) : Prop where
  dom : Dom y.1
  le : y.2 ≤ y.1.1.arcs.length
  length₀ : (a 0).length = y.1.1.A.k
  length₁ : (a 1).length = y.1.1.arcs.length
  used : ∀ g < y.1.1.A.k, (a 0).getD g 0 = used y.1 g y.2
  share : ∀ j < y.1.1.arcs.length, (a 1).getD j 0 = if j < y.2 then share y.1 j else 0

/-- One pass: the arc number `y.2` gets its amount. -/
def step (y : In × ℕ) (a : Fin 2 → List ℕ) : ℕ × (Fin 2 → List ℕ) :=
  if decide (0 < capAt y.1.1 y.2) then
    let u := (a 0).getD (grpAt y.1.1 y.2) 0
    let r := y.1.2.getD (grpAt y.1.1 y.2) 0 - u
    let r := r - (r - capAt y.1.1 y.2)
    let a := Function.update a 0 ((a 0).set (grpAt y.1.1 y.2) (u + r))
    (y.2 + 1, Function.update a 1 ((a 1).set y.2 r))
  else (y.2 + 1, a)

theorem inv_step {y : In × ℕ} {a : Fin 2 → List ℕ} (hI : Inv y a) (hlt : y.2 < y.1.1.arcs.length) :
    Inv (y.1, (step y a).1) (step y a).2 := by
  have hs := share_eq y.1 y.2
  unfold step
  by_cases hc : 0 < capAt y.1.1 y.2
  · have hg := hI.dom.group_lt _ hlt hc
    have hu := hI.used _ hg
    simp only [hc, decide_true, ite_true, hu]
    have hr : y.1.2.getD (grpAt y.1.1 y.2) 0 - FillProgram.used y.1 (grpAt y.1.1 y.2) y.2 -
        (y.1.2.getD (grpAt y.1.1 y.2) 0 - FillProgram.used y.1 (grpAt y.1.1 y.2) y.2 -
          capAt y.1.1 y.2) = FillProgram.share y.1 y.2 := by omega
    rw [hr]
    refine ⟨hI.dom, hlt, ?_, ?_, fun g hk => ?_, fun j hj => ?_⟩
    · simpa using hI.length₀
    · simpa using hI.length₁
    · have h0 : (a 0).length = y.1.1.A.k := hI.length₀
      simp only [ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne, Function.update_self]
      rw [getD_set _ _ _ _ (by rw [h0]; exact hg), used_succ, hI.used g hk]
      split_ifs with h
      · rw [h]
      · rfl
    · have h1 : (a 1).length = y.1.1.arcs.length := hI.length₁
      simp only [ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne, Function.update_self]
      rw [getD_set _ _ _ _ (by rw [h1]; exact hlt), hI.share j hj]
      rcases lt_trichotomy j y.2 with h | h | h
      · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_left h.symm, ite_eq_left (by omega), h]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    have h0 : FillProgram.share y.1 y.2 = 0 := by omega
    refine ⟨hI.dom, hlt, hI.length₀, hI.length₁, fun g hk => ?_, fun j hj => ?_⟩
    · rw [used_succ, h0, hI.used g hk]
      simp
    · rw [hI.share j hj]
      rcases lt_trichotomy j y.2 with h | h | h
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), h, h0]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

section Access

variable {X : Type*} {L : Layout X} {p : X → In} {dom : X → Prop} {T : X → ℕ}

theorem fields {h : X → ℕ} (hp : Computes L inL p dom h T) :
    Computes L (CheckProgram.arcL.list.prod Layout.nat.list) (fun x => ((p x).1.arcs, (p x).1.group))
      dom h T :=
  snd (snd (uncomap (fun P : Prepared => (P.balanced, P.A, P.arcs, P.group)) (fst hp)))

variable (hp : Computes L inL p dom (fun x => (p x).1.size) T) (hd : ∀ x, dom x → Dom (p x))

include hp hd

omit hd in
theorem computes_length :
    Computes L .nat (fun x => (p x).1.arcs.length) dom (fun x => (p x).1.size) T :=
  comp (F := fun x => (p x).1.arcs) (time' := fun _ => 0)
    (Computes.length CheckProgram.arcL fun _ => 0) (fst (fields hp)) 0 (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem computes_k : Computes L .nat (fun x => (p x).1.A.k) dom (fun x => (p x).1.size) T :=
  BoxProgram.congr (comp (F := fun x => (p x).2) (time' := fun _ => 0)
    (Computes.length Layout.nat fun _ => 0) (snd hp) 0 (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _) fun x hx => (hd x hx).f_length.symm

variable {i : X → ℕ} (hi : Computes L .nat i dom (fun x => (p x).1.size) T)
  (hlt : ∀ x, dom x → i x < (p x).1.arcs.length)

include hi hlt

theorem computes_grp : Computes L .nat (fun x => grpAt (p x).1 (i x)) dom (fun x => (p x).1.size) T :=
  CheckProgram.entry 0 (snd (fields hp)) hi fun x hx => by
    rw [(hd x hx).group_length]; exact hlt x hx

theorem computes_cap : Nn L dom (fun x => (p x).1.size) T fun x => capAt (p x).1 (i x) :=
  ⟨fst (snd (snd (CheckProgram.entry (0, 0, 0, 0) (fst (fields hp)) hi hlt))), 2, fun x hx =>
    (CheckProgram.size_of_le (c := 1) (h := (p x).1.A.h) (by
      rw [one_mul]; exact (hd x hx).cap_le _ (hlt x hx))).trans
      (Nat.mul_le_mul_left _ (by simp only [Prepared.size]; omega))⟩

end Access

theorem size_amount {x : In} (hx : Dom x) (g : ℕ) : Nat.size (x.2.getD g 0) ≤ 33 * (x.1.size + 1) := by
  refine (CheckProgram.size_of_le (c := 32) (h := x.1.A.h) ?_).trans
    (Nat.mul_le_mul_left _ (by simp only [Prepared.size]; omega))
  rcases lt_or_ge g x.2.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact hx.f_le _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ h]
    exact Nat.zero_le _

/-- One pass takes constant time. -/
theorem up_step : Up (inL.prod .nat) .nat step
    (fun y a => Inv y a ∧ decide (y.2 < y.1.1.arcs.length) = true) (fun y => y.1.1.size) := by
  -- the next number
  let d : In × ℕ → Prop := fun y => Dom y.1 ∧ y.2 < y.1.1.arcs.length
  have h0 := ident (inL.prod .nat) d (fun y => y.1.1.size) (fun _ => 0)
  have hd : ∀ y, d y → Dom y.1 := fun _ h => h.1
  have hlt : ∀ y, d y → y.2 < y.1.1.arcs.length := fun _ h => h.2
  have hsucc : Computes (inL.prod .nat) .nat (fun y => y.2 + 1) d (fun y => y.1.1.size) (fun _ => 0) :=
    comp (F := fun y : In × ℕ => (y.2, y.1.1.arcs.length))
      (Computes.succBelow (fun x => x.1 < x.2) (fun _ h => h) fun _ => 0)
      (pair (snd h0) (computes_length (fst h0))) 0 hlt (fun _ _ => Nat.zero_le _)
      fun _ _ => Nat.zero_le _
  have hcap := computes_cap (fst h0) hd (snd h0) hlt
  -- the case of positive capacity: read what the group has given away
  let d₂ : (In × ℕ) × ℕ → Prop := fun z => (d z.1 ∧ 0 < capAt z.1.1.1 z.1.2) ∧
    z.2 = used z.1.1 (grpAt z.1.1.1 z.1.2) z.1.2
  have g0 := ident ((inL.prod .nat).prod .nat) d₂ (fun z => z.1.1.1.size) (fun _ => 0)
  have hd₂ : ∀ z, d₂ z → Dom z.1.1 := fun _ h => h.1.1.1
  have hlt₂ : ∀ z, d₂ z → z.1.2 < z.1.1.1.arcs.length := fun _ h => h.1.1.2
  have hgrp₂ := computes_grp (fst (fst g0)) hd₂ (snd (fst g0)) hlt₂
  have hu : Nn ((inL.prod .nat).prod .nat) d₂ (fun z => z.1.1.1.size) (fun _ => 0) fun z => z.2 :=
    ⟨snd g0, 33, fun z hz => by
      change Nat.size z.2 ≤ _
      rw [hz.2]
      exact (Nat.size_le_size (min_le_left _ _)).trans (size_amount hz.1.1.1 _)⟩
  have hF : Nn ((inL.prod .nat).prod .nat) d₂ (fun z => z.1.1.1.size) (fun _ => 0)
      fun z => z.1.1.2.getD (grpAt z.1.1.1 z.1.2) 0 :=
    ⟨CheckProgram.entry 0 (snd (fst (fst g0))) hgrp₂ fun z hz => by
      rw [(hd₂ z hz).f_length]; exact (hd₂ z hz).group_lt _ (hlt₂ z hz) hz.1.2, 33,
      fun z hz => size_amount (hd₂ z hz) _⟩
  have hr := (hF.sub hu).sub ((hF.sub hu).sub (computes_cap (fst (fst g0)) hd₂ (snd (fst g0)) hlt₂))
  have hsucc₂ : Computes ((inL.prod .nat).prod .nat) .nat (fun z => z.1.2 + 1) d₂
      (fun z => z.1.1.1.size) (fun _ => 0) :=
    comp (F := fun z : (In × ℕ) × ℕ => z.1) hsucc (fst g0) 1 (fun _ h => h.1.1)
        (fun _ _ => by omega) fun _ _ => Nat.zero_le _
  let D₂ : (In × ℕ) × ℕ → (Fin 2 → List ℕ) → Prop := fun z a => d₂ z ∧
    (a 0).length = z.1.1.1.A.k ∧ (a 1).length = z.1.1.1.arcs.length
  have w0 := Up.write (q := 2) (D := D₂) 0 hgrp₂ (hu.add hr).1 fun z a h => ⟨h.1, by
    rw [h.2.1]; exact (hd₂ z h.1).group_lt _ (hlt₂ z h.1) h.1.1.2⟩
  have w1 := Up.write (q := 2) (D := D₂) 1 (snd (fst g0)) hr.1 fun z a h => ⟨h.1, by
    rw [h.2.2]; exact hlt₂ z h.1⟩
  have w2 := Up.pure (q := 2) (D := fun z _ => d₂ z) (fun _ _ _ _ h => h) hsucc₂ fun _ _ h => h
  have hbody := w0.seq (w1.seq w2 fun _ _ h => h.1) fun z a h => ⟨h.1, by simpa using h.2.1, by
    simpa using h.2.2⟩
  let d₁ : In × ℕ → Prop := fun y => d y ∧ 0 < capAt y.1.1 y.2
  have hgrp : Computes (inL.prod .nat) .nat (fun y => grpAt y.1.1 y.2) d₁ (fun y => y.1.1.size)
      (fun _ => 0) := by
    have e0 := ident (inL.prod .nat) d₁ (fun y => y.1.1.size) (fun _ => 0)
    exact computes_grp (fst e0) (fun _ h => h.1.1) (snd e0) fun _ h => h.1.2
  have hread := Up.read (q := 2) (D := fun y a => Inv y a ∧ d₁ y) 0 hgrp fun y a h => ⟨h.2, by
    rw [h.1.length₀]; exact h.2.1.1.group_lt _ h.2.1.2 h.2.2⟩
  have hpos := hread.bind hbody fun y a h => ⟨⟨h.2, h.1.used _
    (h.2.1.1.group_lt _ h.2.1.2 h.2.2)⟩, h.1.length₀, h.1.length₁⟩
  have hc : Computes (inL.prod .nat) .bool (fun y => decide (0 < capAt y.1.1 y.2)) d
      (fun y => y.1.1.size) (fun _ => 0) := natLt (natConst 0 _ _ _) hcap.1
  refine Up.weaken (Up.ite (D := fun y a => Inv y a ∧ d y) hc (fun _ _ h => h.2)
    (hpos.weaken (fun y a h => ⟨h.1.1, h.1.2, by simpa using h.2⟩) fun _ _ _ => rfl)
    (Up.pure (fun _ _ _ _ h => h) hsucc fun _ _ h => h.1.2))
    (fun y a h => ⟨h.1, h.1.dom, by simpa using h.2⟩) fun y a _ => ?_
  rfl

/-- The program of Lemma 4.21(a). -/
theorem exists_program : ∃ F : In → List ℕ, (∀ x, Dom x → (F x).length = x.1.arcs.length ∧
      ∀ j < x.1.arcs.length, (F x).getD j 0 = share x j) ∧
    Computes inL Layout.nat.list F Dom (fun x => x.1.size) fun x => x.1.arcs.length + x.1.A.k := by
  have h0 := ident inL Dom (fun x => x.1.size) (fun _ => 0)
  have g0 := ident (inL.prod .nat) (fun y => Dom y.1) (fun y => y.1.1.size) (fun _ => 0)
  refine Exists.elim (exists_loop (A := inL) (q := 2) (dom := Dom) (h := fun x => x.1.size)
    (T := fun x => x.1.arcs.length + x.1.A.k)
    (S := .nat) (fun _ _ _ _ h => h)
    (go := fun y : In × ℕ => decide (y.2 < y.1.1.arcs.length)) (f := step) (s₀ := fun _ => 0)
    (n := fun x => ![x.1.A.k, x.1.arcs.length]) Inv (fun y _ => y.1.1.arcs.length - y.2)
    (fun _ _ h => h.dom) (natLt (snd g0) (computes_length (fst g0))) up_step ?_
    (natConst 0 _ _ _) ?_ ?_ 2 ?_) ?_
  · intro y a hI hg
    have hg : y.2 < y.1.1.arcs.length := by simpa using hg
    refine ⟨inv_step hI hg, ?_⟩
    have : (step y a).1 = y.2 + 1 := by unfold step; split_ifs <;> rfl
    dsimp only
    omega
  · intro i
    fin_cases i
    · exact computes_k h0 fun _ h => h
    · exact computes_length h0
  · intro x hx
    refine ⟨hx, Nat.zero_le _, by simp, by simp, fun g hg => ?_, fun j hj => ?_⟩
    · simp [used, pre, List.getD_eq_getElem?_getD, hg]
    · simp [List.getD_eq_getElem?_getD, hj]
  · intro x _
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · rintro G ⟨hG, hc⟩
    refine ⟨fun x => G x 1, fun x hx => ?_, hc 1⟩
    obtain ⟨s, hI, hs⟩ := hG x hx
    refine ⟨hI.length₁, fun j hj => ?_⟩
    have hs : ¬ s < x.1.arcs.length := by simpa using hs
    rw [hI.share j hj]
    exact ite_eq_left (by dsimp only; omega)

/-- The new flow. -/
def newFlow (x : In) : List ℕ := (List.range x.1.arcs.length).map (share x)

theorem getD_newFlow (x : In) {i : ℕ} (hi : i < x.1.arcs.length) : (newFlow x).getD i 0 = share x i := by
  rw [List.getD_eq_getElem _ _ (by simpa [newFlow] using hi)]
  simp [newFlow]

theorem computes_newFlow :
    Computes inL Layout.nat.list newFlow Dom (fun x => x.1.size) fun x => x.1.arcs.length + x.1.A.k := by
  obtain ⟨F, hF, hc⟩ := exists_program
  refine BoxProgram.congr hc fun x hx => ?_
  obtain ⟨h1, h2⟩ := hF x hx
  refine List.ext_getElem (by simp [newFlow, h1]) fun i h3 h4 => ?_
  have hi : i < x.1.arcs.length := h1 ▸ h4
  have h5 := h2 i hi
  rw [List.getD_eq_getElem _ _ h4] at h5
  rw [h5]
  simp [newFlow]

end FillProgram

end MinCostFlowRandomizedNearLinear
