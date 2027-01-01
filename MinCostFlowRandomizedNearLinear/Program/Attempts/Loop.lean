module

public import MinCostFlowRandomizedNearLinear.Program.Attempts.Average
public import MinCostFlowRandomizedNearLinear.Program.Attempts.Charge

/-!
# The loop over the attempts

`drawCode` draws the bits of one attempt into consecutive cells. `loopCode` makes attempts while a flag is
smaller than one. `total_loop` bounds the expected charge of the loop when an attempt succeeds with
probability at least `3/4`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Attempts

open Cslib Cslib.WordRAM

open scoped ENNReal

variable {r w : ℕ} {P : Program wordOps r} {Ok : ℕ → Data r → Prop} {a b : ℝ≥0∞}

/-- Addition of two registers. -/
def addOp (d i j : Fin r) : Op wordOps r :=
  .alu (⟨.bin .add, by simp⟩ : {o : StandardOp // o ∈ [StandardOp.bin .add, .bin .sub,
    .bin .shiftLeft, .bin .shiftRight]}) d ![i, j]

theorem exec_add {d i j : Fin r} {x : Data r} (h : Fits w (x.regs i + x.regs j)) :
    ExecWithin w (.op (addOp d i j)) x (x.set d (x.regs i + x.regs j)) 1 :=
  ExecWithin.alu rfl h

/-! ## The steps of a loop -/

section Steps

variable {cond : Cond r} {body : Code wordOps r} {pc : ℕ} {x : Data r}

theorem step_loop_true (hp : P.Contains pc ((Code.loop cond body).assemble pc)) (hc : cond.Holds x) :
    step w P ⟨pc, x⟩ = .next ⟨pc + 2, x⟩ := by
  rw [step_branch (s := ⟨pc, x⟩) hp.head]
  simp [hc]

theorem step_loop_false (hp : P.Contains pc ((Code.loop cond body).assemble pc))
    (hc : ¬cond.Holds x) : step w P ⟨pc, x⟩ = .next ⟨pc + 1, x⟩ := by
  rw [step_branch (s := ⟨pc, x⟩) hp.head]
  simp [hc]

theorem step_loop_exit (hp : P.Contains pc ((Code.loop cond body).assemble pc)) :
    step w P ⟨pc + 1, x⟩ = .next ⟨pc + (Code.loop cond body).size, x⟩ :=
  step_jump (s := ⟨pc + 1, x⟩) hp.cons_tail.head

theorem contains_body (hp : P.Contains pc ((Code.loop cond body).assemble pc)) :
    P.Contains (pc + 2) (body.assemble (pc + 2)) :=
  hp.cons_tail.cons_tail.append_left

theorem step_loop_back (hp : P.Contains pc ((Code.loop cond body).assemble pc)) :
    step w P ⟨pc + 2 + body.size, x⟩ = .next ⟨pc, x⟩ := by
  have h : P.Contains (pc + 2 + (body.assemble (pc + 2)).length) [.jump pc] :=
    hp.cons_tail.cons_tail.append_right
  rw [Code.length_assemble] at h
  exact step_jump (s := ⟨pc + 2 + body.size, x⟩) h.head

theorem contains_seq_left {c₁ c₂ : Code wordOps r}
    (hp : P.Contains pc ((Code.seq c₁ c₂).assemble pc)) : P.Contains pc (c₁.assemble pc) :=
  hp.append_left

theorem contains_seq_right {c₁ c₂ : Code wordOps r}
    (hp : P.Contains pc ((Code.seq c₁ c₂).assemble pc)) :
    P.Contains (pc + c₁.size) (c₂.assemble (pc + c₁.size)) := by
  have h : P.Contains (pc + (c₁.assemble pc).length) (c₂.assemble (pc + c₁.size)) := hp.append_right
  rwa [Code.length_assemble] at h

/-- Leaving a loop costs two steps. -/
theorem total_loop_false (hp : P.Contains pc ((Code.loop cond body).assemble pc))
    (hc : ¬cond.Holds x) (N : ℕ) :
    total w P Ok a b N (.running ⟨pc, x⟩) ≤
      2 * a + total w P Ok a b N (.running ⟨pc + (Code.loop cond body).size, x⟩) := by
  refine (total_next_le (step_loop_false hp hc) N).trans ?_
  refine (add_le_add le_rfl (total_next_le (step_loop_exit hp) N)).trans_eq ?_
  ring

end Steps

/-! ## Drawing the bits of an attempt -/

/-- Draw bits into the cells from `ptr` up to `lim`. -/
def drawCode (one lim ptr v : Fin r) : Code wordOps r :=
  .loop (.lt ptr lim) (.seq (.rand v one) (.seq (.op (.store ptr v)) (.op (addOp ptr ptr one))))

/-- The state `y` is the state `z` after the bits `l` were drawn into the cells from `c` on. -/
structure Drawn (w c : ℕ) (ptr v : Fin r) (z : Data r) (l : List Bool) (y : Data r) : Prop where
  bounded : y.Bounded w
  regs : ∀ i, i ≠ ptr → i ≠ v → y.regs i = z.regs i
  ptr : y.regs ptr = c + l.length
  mem : ∀ d < c, y.mem d = z.mem d
  bits : ∀ (i : ℕ) (hi : i < l.length), y.mem (c + i) = l[i].toNat

/-- One more bit. -/
theorem Drawn.snoc {c : ℕ} {one ptr v : Fin r} {z y : Data r} {l : List Bool}
    (h : Drawn w c ptr v z l y) (hone : z.regs one = 1) (hop : one ≠ ptr) (hov : one ≠ v)
    (hpv : ptr ≠ v) (hw : Fits w (c + l.length + 1)) (β : Bool) :
    ∃ y', ExecWithin w (.seq (.op (.store ptr v)) (.op (addOp ptr ptr one))) (y.set v β.toNat) y' 2 ∧
      Drawn w c ptr v z (l ++ [β]) y' := by
  have hβ : Fits w β.toNat := by
    have h1 : β.toNat ≤ 1 := Bool.toNat_le β
    exact hw.of_le (by omega)
  let x₁ : Data r := (y.set v β.toNat).write (c + l.length) β.toNat
  have h₁ : ExecWithin (B := wordOps) w (.op (.store ptr v)) (y.set v β.toNat) x₁ 1 := by
    have := ExecWithin.store (B := wordOps) (w := w) (a := ptr) (s := v) (x := y.set v β.toNat)
    simpa [x₁, Function.update_of_ne hpv, h.ptr] using this
  have hp₁ : x₁.regs ptr = c + l.length := by simp [x₁, Function.update_of_ne hpv, h.ptr]
  have ho₁ : x₁.regs one = 1 := by
    simp [x₁, Function.update_of_ne hov, h.regs one hop hov, hone]
  have h₂ : ExecWithin w (.op (addOp ptr ptr one)) x₁ (x₁.set ptr (c + l.length + 1)) 1 := by
    have := exec_add (w := w) (d := ptr) (i := ptr) (j := one) (x := x₁) (by rwa [hp₁, ho₁])
    rwa [hp₁, ho₁] at this
  refine ⟨_, h₁.seq h₂, ((h.bounded.set hβ).write hβ).set hw, ?_, ?_, ?_, ?_⟩
  · intro i hi hiv
    simp [x₁, Function.update_of_ne hi, Function.update_of_ne hiv, h.regs i hi hiv]
  · simp [Nat.add_assoc]
  · intro d hd
    have hne : d ≠ c + l.length := by omega
    simp [x₁, Function.update_of_ne hne, h.mem d hd]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · have hne : c + i ≠ c + l.length := by omega
      rw [List.getElem_append_left hi']
      simp [x₁, Function.update_of_ne hne, h.bits i hi']
    · simp [x₁]

private theorem half_add (c x y : ℝ≥0∞) : ((c + x) + (c + y)) / 2 = c + (x + y) / 2 := by
  rw [show (c + x) + (c + y) = (c + c) + (x + y) by ring, ENNReal.add_div, ENNReal.add_div,
    ENNReal.add_halves]

/-- The loop that draws the last `n` of `R` bits. The run goes on with each list of bits equally often. -/
theorem total_draw {c R pc : ℕ} {one lim ptr v : Fin r} {z : Data r}
    (hp : P.Contains pc ((drawCode one lim ptr v).assemble pc))
    (hone : z.regs one = 1) (hlim : z.regs lim = c + R)
    (hop : one ≠ ptr) (hov : one ≠ v) (hlp : lim ≠ ptr) (hlv : lim ≠ v) (hpv : ptr ≠ v)
    (hw : Fits w (c + R)) (hw1 : Fits w 1) {N : ℕ} {K : List Bool → ℝ≥0∞}
    (hK : ∀ l y, l.length = R → Drawn w c ptr v z l y →
      total w P Ok a b N (.running ⟨pc + (drawCode one lim ptr v).size, y⟩) ≤ K l) :
    ∀ (n : ℕ) (l : List Bool) (y : Data r), l.length + n = R → Drawn w c ptr v z l y →
      total w P Ok a b N (.running ⟨pc, y⟩) ≤
        ((4 * a + b) * n + 2 * a) + average n (fun l' => K (l ++ l')) := by
  intro n
  induction n with
  | zero =>
    intro l y hl hy
    have hc : ¬(Cond.lt ptr lim).Holds y := by
      rw [Cond.holds_lt, hy.ptr, hy.regs lim hlp hlv, hlim]
      omega
    refine (total_loop_false hp hc N).trans ?_
    rw [average_zero, List.append_nil]
    rw [Nat.cast_zero, mul_zero, zero_add]
    exact add_le_add le_rfl (hK l y (by omega) hy)
  | succ n ih =>
    intro l y hl hy
    have hc : (Cond.lt ptr lim).Holds y := by
      rw [Cond.holds_lt, hy.ptr, hy.regs lim hlp hlv, hlim]
      omega
    have hb := contains_body hp
    have hone' : y.regs one = 1 := (hy.regs one hop hov).trans hone
    have hbit : ∀ β : Bool, total w P Ok a b N (.running ⟨pc + 2 + 1, y.set v β.toNat⟩) ≤
        (3 * a + ((4 * a + b) * n + 2 * a)) + average n (fun l' => K (l ++ β :: l')) := by
      intro β
      obtain ⟨y', hexec, hy'⟩ := hy.snoc hone hop hov hpv (hw.of_le (by omega)) β
      refine (total_exec hexec (contains_seq_right hb) N).trans ?_
      have hback := total_next_le (Ok := Ok) (a := a) (b := b) (step_loop_back (w := w) (x := y') hp) N
      have hih := ih (l ++ [β]) y' (by simp; omega) hy'
      simp only [List.append_assoc, List.singleton_append] at hih
      refine (add_le_add le_rfl (hback.trans (add_le_add le_rfl hih))).trans_eq ?_
      push_cast
      ring
    refine (total_next_le (step_loop_true hp hc) N).trans ?_
    refine (add_le_add le_rfl (total_rand (contains_seq_left hb).head hone' hw1 N)).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl
      (ENNReal.div_le_div_right (add_le_add (hbit false) (hbit true)) 2))).trans_eq ?_
    rw [half_add, average_succ]
    push_cast
    ring

/-! ## The attempts -/

/-- A pass: set the frontier back, draw the bits, and run the code `att` of the attempt. -/
def passCode (fr base one lim ptr v : Fin r) (att : Code wordOps r) : Code wordOps r :=
  .seq (.op (.copy ptr base)) (.seq (drawCode one lim ptr v) (.seq (.op (.copy fr lim)) att))

/-- Make attempts while the flag is smaller than one. -/
def loopCode (flag fr base one lim ptr v : Fin r) (att : Code wordOps r) : Code wordOps r :=
  .loop (.lt flag one) (passCode fr base one lim ptr v att)

private theorem four_thirds (D : ℝ≥0∞) : D + 4 / 3 * D / 4 = 4 / 3 * D := by
  have h : (1 : ℝ≥0∞) + 4 / 3 / 4 = 4 / 3 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  calc D + 4 / 3 * D / 4 = (1 + 4 / 3 / 4) * D := by
        simp only [ENNReal.div_eq_inv_mul]
        ring
    _ = 4 / 3 * D := by rw [h]

open scoped Classical in
/-- **The loop.** Let `Inv` hold at the start of every attempt. An attempt with the bits `l` ends in a state
with `Done` if `p l` holds, and in a state with `Inv` if not. If `p` holds for at least `3/4` of the lists,
then the loop costs at most `4/3` of what one attempt costs. -/
theorem total_loop {c R T pc : ℕ} {flag fr base one lim ptr v : Fin r} {att : Code wordOps r}
    {Inv Done : Data r → Prop} {p : List Bool → Prop} {E : ℝ≥0∞}
    (hp : P.Contains pc ((loopCode flag fr base one lim ptr v att).assemble pc))
    (hop : one ≠ ptr) (hov : one ≠ v) (hlp : lim ≠ ptr) (hlv : lim ≠ v) (hpv : ptr ≠ v)
    (hw : Fits w (c + R)) (hw1 : Fits w 1)
    (hInv : ∀ z, Inv z → z.Bounded w ∧ z.regs one = 1 ∧ z.regs base = c ∧ z.regs lim = c + R ∧
      z.regs flag = 0)
    (hatt : ∀ z l y, Inv z → l.length = R → Drawn w c ptr v z l y →
      ∃ y', ExecWithin w att (y.set fr (c + R)) y' T ∧ (p l → Done y') ∧ (¬p l → Inv y'))
    (hDone : ∀ z, Done z → 1 ≤ z.regs flag ∧ z.regs one = 1 ∧ ∀ N,
      total w P Ok a b N (.running ⟨pc + (loopCode flag fr base one lim ptr v att).size, z⟩) ≤ E)
    (hprob : (3 / 4 : ℝ) ≤
      ((Finset.univ.filter fun β : Fin R → Bool => p (List.ofFn β)).card : ℝ) / 2 ^ R) :
    ∀ N z, Inv z → total w P Ok a b N (.running ⟨pc, z⟩) ≤
      4 / 3 * (a * (8 + 4 * R + T) + b * R + E) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    intro z hz
    set M := 4 / 3 * (a * (8 + 4 * R + T) + b * R + E) with hM
    obtain ⟨hzb, hz1, hzc, hzl, hzf⟩ := hInv z hz
    have hc : (Cond.lt flag one).Holds z := by rw [Cond.holds_lt, hzf, hz1]; exact Nat.one_pos
    have hb := contains_body hp
    have hb₂ := contains_seq_right hb
    have hb₃ := contains_seq_right hb₂
    have hcR : c ≤ c + R := Nat.le_add_right _ _
    -- the state in which no bit is drawn yet
    have hcopy : ExecWithin (B := wordOps) w (.op (.copy ptr base)) z (z.set ptr c) 1 := by
      simpa [hzc] using ExecWithin.copy (B := wordOps) (w := w) (d := ptr) (s := base) (x := z)
    have h0 : Drawn w c ptr v z [] (z.set ptr c) :=
      ⟨hzb.set (hw.of_le hcR), fun i hi _ => by simp [Function.update_of_ne hi], by simp,
        fun _ _ => rfl, fun i hi => absurd hi (by simp)⟩
    -- the run after the bits `l` are drawn
    have hK : ∀ l y, l.length = R → Drawn w c ptr v z l y →
        total w P Ok a b N (.running ⟨pc + 2 + (Code.op (B := wordOps) (.copy ptr base)).size +
          (drawCode one lim ptr v).size, y⟩) ≤
        (a * (4 + T) + E) + (if p l then 0 else M) := by
      intro l y hl hy
      have hyl : y.regs lim = c + R := (hy.regs lim hlp hlv).trans hzl
      have hcopy' : ExecWithin (B := wordOps) w (.op (.copy fr lim)) y (y.set fr (c + R)) 1 := by
        simpa [hyl] using ExecWithin.copy (B := wordOps) (w := w) (d := fr) (s := lim) (x := y)
      obtain ⟨y', hexec, hd, hi⟩ := hatt z l y hz hl hy
      refine (total_exec (hcopy'.seq hexec) hb₃ N).trans ?_
      have hback : total w P Ok a b N (.running ⟨pc + 2 +
          (passCode fr base one lim ptr v att).size, y'⟩) ≤
          a + total w P Ok a b N (.running ⟨pc, y'⟩) := total_next_le (step_loop_back hp) N
      have hpc : pc + 2 + (Code.op (B := wordOps) (.copy ptr base)).size +
          (drawCode one lim ptr v).size +
          (Code.seq (.op (.copy fr lim)) att).size =
          pc + 2 + (passCode fr base one lim ptr v att).size := by
        simp only [passCode, Code.size]
        omega
      rw [hpc]
      refine (add_le_add le_rfl hback).trans ?_
      by_cases hpl : p l
      · obtain ⟨hf, ho, hE⟩ := hDone y' (hd hpl)
        have hc' : ¬(Cond.lt flag one).Holds y' := by rw [Cond.holds_lt, ho]; omega
        refine (add_le_add le_rfl (add_le_add le_rfl ((total_loop_false hp hc' N).trans
          (add_le_add le_rfl (hE N))))).trans_eq ?_
        rw [ite_eq_left hpl]
        push_cast
        ring
      · refine (add_le_add le_rfl (add_le_add le_rfl (ih y' (hi hpl)))).trans ?_
        rw [ite_eq_right hpl]
        have h2 : a * ((1 + T : ℕ) : ℝ≥0∞) + a ≤ a * (4 + T) + E := by
          refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_right
            (add_le_add_left (show (2 : ℝ≥0∞) ≤ 4 by norm_num) (T : ℝ≥0∞)) a) le_self_add)
          push_cast
          ring
        rw [← add_assoc]
        exact add_le_add h2 le_rfl
    have hdraw := total_draw hb₂.append_left hz1 hzl hop hov hlp hlv hpv hw hw1 hK R [] _
      (by simp) h0
    simp only [List.nil_append] at hdraw
    rw [average_add, average_const] at hdraw
    rw [total_next (step_loop_true hp hc)]
    refine (add_le_add le_rfl (total_exec hcopy hb.append_left N)).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl (hdraw.trans
      (add_le_add le_rfl (add_le_add le_rfl (average_fail M hprob)))))).trans ?_
    refine le_of_eq (Eq.trans ?_ (four_thirds (a * (8 + 4 * R + T) + b * R + E)))
    rw [← hM]
    push_cast
    ring

end MinCostFlowRandomizedNearLinear.Attempts
