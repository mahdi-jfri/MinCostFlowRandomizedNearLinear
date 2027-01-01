module

public import MinCostFlowRandomizedNearLinear.Paper.Section7
public import MinCostFlowRandomizedNearLinear.Program.Data
public import MinCostFlowRandomizedNearLinear.Program.Section7.Bounds
public import MinCostFlowRandomizedNearLinear.Program.Section7.Setup

/-!
# The program of Section 7

Algorithm 5 on the word RAM: the running time in Lemma 7.1.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-- The input of Algorithm 5 as it is stored. The ends of the intervals and the costs are multiples of
`Δ = 2^(-64 ℓ)`. -/
structure BoxInput where
  /-- The parameter `ℓ`. -/
  ell : ℕ
  /-- The exponent of `θ = 2^-q`. -/
  q : ℕ
  /-- The rows of `M`. -/
  rows : SparseRows
  /-- The number of columns. -/
  cols : ℕ
  /-- The lower ends of the intervals. -/
  lo : List ℤ
  /-- The upper ends of the intervals. -/
  hi : List ℤ
  /-- The costs. -/
  c : List ℤ

namespace BoxInput

/-- The data of Lemma 7.1. -/
noncomputable def toBox (X : BoxInput) : BoxData (Fin X.rows.length) (Fin X.cols) where
  M := X.rows.matrix _ _
  lo i := dyadic (64 * X.ell) X.lo i
  hi i := dyadic (64 * X.ell) X.hi i
  c i := dyadic (64 * X.ell) X.c i
  ell := X.ell
  θ := (2 ^ X.q)⁻¹

/-- The hypotheses of Lemma 7.1, and "all data are dyadic numbers with `O(ℓ)` bits". -/
structure IsValid (X : BoxInput) : Prop where
  /-- The hypotheses of Lemma 7.1. -/
  box : X.toBox.IsValid
  /-- The rows describe a matrix, with entries of at most `64 ℓ` binary digits. -/
  rows : X.rows.IsValid X.rows.length X.cols (2 * X.ell) (64 * X.ell)
  /-- One lower end for each row. -/
  lo_length : X.lo.length = X.rows.length
  /-- One upper end for each row. -/
  hi_length : X.hi.length = X.rows.length
  /-- One cost for each row. -/
  c_length : X.c.length = X.rows.length

/-- How the input is stored. -/
def layout : Layout BoxInput :=
  (Layout.nat.prod (Layout.nat.prod (SparseRows.layout.prod (Layout.nat.prod
    (Layout.int.list.prod (Layout.int.list.prod Layout.int.list)))))).comap fun X =>
    (X.ell, X.q, X.rows, X.cols, X.lo, X.hi, X.c)

end BoxInput

namespace BoxProgram

/-- The parts of the input in one tuple. -/
def raw (X : BoxInput) : Raw := (X.ell, X.q, X.rows, X.cols, X.lo, X.hi, X.c)

variable {X : BoxInput}

/-- A list of numbers of magnitude at most `2^a` in units of `Δ`. -/
theorem size_input {l : List ℤ} {ell a : ℕ} (ha : a ≤ 8 * ell)
    (h : ∀ i < l.length, |dyadic (64 * ell) l i| ≤ 2 ^ a) :
    ∀ z ∈ l, Nat.size z.natAbs ≤ 500 * (ell + 1) :=
  size_list fun i hi => (size_entry (h i hi)).trans (by omega)

theorem rawDom (hX : X.IsValid) : RawDom (raw X) := by
  have hb := hX.box
  have hbox : ∀ i : Fin X.rows.length, |dyadic (64 * X.ell) X.lo i| ≤ 2 ^ 0 ∧
      |dyadic (64 * X.ell) X.hi i| ≤ 2 ^ 0 := fun i => by
    have h : -(1 / 2) ≤ dyadic (64 * X.ell) X.lo i ∧ dyadic (64 * X.ell) X.lo i ≤ 0 ∧
      0 ≤ dyadic (64 * X.ell) X.hi i ∧ dyadic (64 * X.ell) X.hi i ≤ 1 / 2 := hb.box i
    rw [pow_zero, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hn : Fintype.card (Fin X.rows.length) = X.rows.length := Fintype.card_fin _
  refine ⟨le_trans (by norm_num) hb.ell_ge, ?_, hn ▸ hb.one_le_rows, hn ▸ hb.rows_le, ?_, hX.rows,
    hX.lo_length, hX.hi_length, hX.c_length,
    size_input (a := 0) (Nat.zero_le _) fun i hi => (hbox ⟨i, hX.lo_length ▸ hi⟩).1,
    size_input (a := 0) (Nat.zero_le _) fun i hi => (hbox ⟨i, hX.hi_length ▸ hi⟩).2,
    size_input (a := 8 * X.ell) le_rfl fun i hi => hb.cost_le ⟨i, hX.c_length ▸ hi⟩⟩
  · -- `2^(-6 ℓ) ≤ θ = 2^-q`
    have h : ((2 : ℝ) ^ (6 * X.ell))⁻¹ ≤ (2 ^ X.q)⁻¹ := hb.le_θ
    exact (pow_le_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1
      ((inv_le_inv₀ (by positivity) (by positivity)).1 h)
  · have h := hb.cols_le
    rwa [Fintype.card_fin, Fintype.card_fin] at h

theorem ctxRel (hX : X.IsValid) : CtxRel X.toBox (ctx (raw X)) := by
  have hr := rawDom hX
  have hA := rep_A hX.rows X.toBox rfl
  have hB := rep_B hX.rows X.toBox rfl
  have hg := goodCtx hr
  exact ⟨rfl, rfl, rfl, rfl, hA, hA.swap, hB, hB.swap, hg.eA.exp_le, hg.eAT.exp_le, hg.eB.exp_le,
    hg.eBT.exp_le, fun _ => rfl, fun _ => rfl⟩

/-- Entry `i` of a constant list. -/
theorem dyadic_const {e n i : ℕ} (z : ℤ) (hi : i < n) :
    dyadic e ((List.range n).map fun _ => z) i = z / 2 ^ e := by
  rw [dyadic, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- The first state is the one of line 1 of Algorithm 5. -/
theorem rel_start (X : BoxInput) : Rel (ctx (raw X)) (start (raw X)) X.toBox.start := by
  refine ⟨fun j => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · change 1 = dyadic (64 * X.ell) ((List.range (2 * X.cols)).map fun _ => 2 ^ (64 * X.ell)) (cix j)
    rw [dyadic_const _ (cix_lt j)]
    push_cast
    rw [div_self (by positivity)]
  · change 0 = dyadic (64 * X.ell) ((List.range X.rows.length).map fun _ => 0) i
    rw [dyadic_const _ i.2]
    simp
  · change 0 = dyadic (64 * X.ell) ((List.range X.rows.length).map fun _ => 0) i
    rw [dyadic_const _ i.2]
    simp
  · change (2 ^ X.q)⁻¹ * (2 ^ (8 * X.ell))⁻¹ * dyadic (64 * X.ell) X.c i =
      dyadic (dUnit (ctx (raw X))) (zip6 opStart (X.ell, X.q) X.rows.length X.c X.c X.c X.c X.c X.c) i
    rw [dyadic_zip6 _ _ _ i.2]
    have e : dUnit (ctx (raw X)) = (248 * X.ell + 1) + 8 * X.ell + 64 * X.ell + X.q := by
      change 4 * (64 * X.ell) + 1 + 64 * X.ell + X.q = _
      ring
    rw [e, pow_add _ _ X.q, pow_add _ _ (64 * X.ell), pow_add _ _ (8 * X.ell)]
    simp only [opStart, dyadic]
    push_cast
    field_simp

theorem passes_eq (hX : X.IsValid) : X.toBox.passes = rounds (raw X) := by
  have h := X.toBox.passes_mul_θ hX.box
  have hθ : X.toBox.θ = (2 ^ X.q)⁻¹ := rfl
  rw [hθ, ← div_eq_mul_inv, div_eq_iff (by positivity)] at h
  have h2 : (X.toBox.passes : ℝ) = ((64 * X.ell * 2 ^ X.q : ℕ) : ℝ) := by
    rw [h]; push_cast; rfl
  exact Nat.cast_injective h2

/-- The state after `t` passes is the one of Algorithm 5, and its lists have the right lengths. -/
theorem state_eq (hX : X.IsValid) (t : ℕ) :
    let s := (pass (ctx (raw X)))^[t] (start (raw X))
    Rel (ctx (raw X)) s (X.toBox.stateAt t) ∧ s.1.length = (ctx (raw X)).m ∧
      s.2.1.length = (ctx (raw X)).n ∧ s.2.2.1.length = (ctx (raw X)).n ∧
      s.2.2.2.length = (ctx (raw X)).n := by
  induction t with
  | zero =>
    exact ⟨rel_start X, by simp [start, ctx], by simp [start, ctx], by simp [start, ctx],
      length_zip6 _ _ _ _ _ _ _ _ _⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', X.toBox.stateAt_succ]
    exact ⟨rel_pass hX.box (ctxRel hX) ih.1 (X.toBox.stateAt_ranges hX.box t).1 fun j => by
        rw [← X.toBox.stateAt_succ]; exact (X.toBox.stateAt_ranges hX.box (t + 1)).1 j,
      length_zip6 _ _ _ _ _ _ _ _ _, length_zip6 _ _ _ _ _ _ _ _ _,
      length_zip6 _ _ _ _ _ _ _ _ _, length_zip6 _ _ _ _ _ _ _ _ _⟩

theorem goodState (hX : X.IsValid) {t : ℕ} (ht : t < rounds (raw X)) :
    GoodSt 500 (ctx (raw X)) ((pass (ctx (raw X)))^[t] (start (raw X))) := by
  obtain ⟨h, h1, h2, h3, h4⟩ := state_eq hX t
  exact goodSt hX.box (ctxRel hX) (rawDom hX).q_le (by rw [passes_eq hX]; exact ht.le) h h1 h2 h3 h4

/-- The program and what it computes. -/
theorem exists_program : ∃ F : BoxInput → List ℤ,
    (∀ X, X.IsValid → (F X).length = X.rows.length ∧
      ∀ i : Fin X.rows.length, dyadic (64 * X.ell) (F X) i = X.toBox.output i) ∧
    Computes BoxInput.layout Layout.int.list F BoxInput.IsValid (fun X => X.ell)
      (fun X => X.rows.length * X.ell ^ 2 * 2 ^ X.q) := by
  refine ⟨fun X => result (raw X), fun X hX => ?_, ?_⟩
  · obtain ⟨h, -, -, h3, -⟩ := state_eq hX (rounds (raw X))
    refine ⟨h3, fun i => ?_⟩
    rw [BoxData.output, passes_eq hX]
    exact (h.b i).symm
  · -- the program for tuples is the program for `BoxInput`
    let dom : Raw → Prop := fun x => ∃ X, BoxInput.IsValid X ∧ x = raw X
    have h := computes_result (dom := dom) (fun x hx => by
        obtain ⟨X, hX, rfl⟩ := hx; exact rawDom hX) fun x hx t ht => by
        obtain ⟨X, hX, rfl⟩ := hx; exact goodState hX ht
    have hr : Computes BoxInput.layout rawL raw BoxInput.IsValid (fun X => X.ell) fun X =>
        X.rows.length * X.ell ^ 2 * 2 ^ X.q :=
      uncomap (B := rawL) raw (ident BoxInput.layout _ _ _)
    exact BoxProgram.comp h hr 1 (fun X hX => ⟨X, hX, rfl⟩)
      (fun X _ => by change X.ell ≤ 1 * (X.ell + 1); omega) fun X _ => by
        change X.rows.length * X.ell ^ 2 * 2 ^ X.q ≤ _
        omega

end BoxProgram

/-- **Lemma 7.1**, the running time. One program computes the output `ȳ` of Algorithm 5, as multiples of
`Δ`, in `O(D ℓ² / θ)` word operations on words of `Ω(ℓ)` bits. -/
theorem lemma_7_1_program : ∃ F : BoxInput → List ℤ,
    (∀ X, X.IsValid → (F X).length = X.rows.length ∧
      ∀ i : Fin X.rows.length, dyadic (64 * X.ell) (F X) i = X.toBox.output i) ∧
    Computes BoxInput.layout Layout.int.list F BoxInput.IsValid (fun X => X.ell)
      (fun X => X.rows.length * X.ell ^ 2 * 2 ^ X.q) :=
  BoxProgram.exists_program

end MinCostFlowRandomizedNearLinear
