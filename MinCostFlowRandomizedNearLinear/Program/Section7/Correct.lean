module

public import MinCostFlowRandomizedNearLinear.Paper.Section7.Lemma7_3
public import MinCostFlowRandomizedNearLinear.Program.Section7.Entries
public import MinCostFlowRandomizedNearLinear.Program.Section7.Pass

/-!
# The pass on integers is the pass of Algorithm 5

We show that `BoxProgram.pass` computes exactly the numbers of `BoxData.pass`, in the units that
`Program/Section7/Pass.lean` fixes.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace BoxProgram

open Matrix

variable {n c : ℕ}

/-- The context `C` stores the data `X`. -/
structure CtxRel (X : BoxData (Fin n) (Fin c)) (C : Ctx) : Prop where
  ell : C.ell = X.ell
  θ : X.θ = (2 ^ C.q)⁻¹
  n : C.n = n
  m : C.m = 2 * c
  eA : Rep C.eA X.A (fun i => i) cix
  eAT : Rep C.eAT X.Aᵀ cix fun i => i
  eB : Rep C.eB X.B (fun i => i) cix
  eBT : Rep C.eBT X.Bᵀ cix fun i => i
  expA : ∀ a ∈ C.eA, a.2.2.2 ≤ 64 * C.ell
  expAT : ∀ a ∈ C.eAT, a.2.2.2 ≤ 64 * C.ell
  expB : ∀ a ∈ C.eB, a.2.2.2 ≤ 64 * C.ell
  expBT : ∀ a ∈ C.eBT, a.2.2.2 ≤ 64 * C.ell
  lo : ∀ i, X.lo i = dyadic (64 * C.ell) C.lo i
  hi : ∀ i, X.hi i = dyadic (64 * C.ell) C.hi i

/-- The unit of `d` and `v` is `2^-dUnit`. -/
def dUnit (C : Ctx) : ℕ := 4 * (64 * C.ell) + 1 + 64 * C.ell + C.q

/-- The lists in `s` store the state `S` of Algorithm 5. -/
structure Rel (C : Ctx) (s : St) (S : BoxState (Fin n) (Fin c)) : Prop where
  p : ∀ j, S.p j = dyadic (64 * C.ell) s.1 (cix j)
  x : ∀ i, S.x i = dyadic (64 * C.ell) s.2.1 i
  b : ∀ i, S.ybar i = dyadic (64 * C.ell) s.2.2.1 i
  d : ∀ i, S.d i = dyadic (dUnit C) s.2.2.2 i

/-! ### Rounding -/

theorem floor_div (a : ℤ) {b : ℤ} (hb : 0 < b) : ⌊(a : ℝ) / b⌋ = a / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine Int.floor_eq_iff.2 ⟨(le_div_iff₀ hb').2 ?_, (div_lt_iff₀ hb').2 ?_⟩
  · exact_mod_cast Int.ediv_mul_le a hb.ne'
  · exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

theorem ceil_div (a : ℤ) {b : ℤ} (hb : 0 < b) : ⌈(a : ℝ) / b⌉ = -(-a / b) := by
  rw [← floor_div (-a) hb, Int.cast_neg, neg_div, Int.floor_neg, neg_neg]

section Round

variable (X : BoxData (Fin n) (Fin c))

theorem div_Δ (z : ℝ) : z / X.Δ = z * 2 ^ (64 * X.ell) := by
  rw [BoxData.Δ, div_inv_eq_mul]

theorem mul_Δ (z : ℝ) : z * X.Δ = z / 2 ^ (64 * X.ell) := by
  rw [BoxData.Δ, div_eq_mul_inv]

theorem roundDown_eq {z : ℝ} {a b : ℤ} (hb : 0 < b) (h : z * 2 ^ (64 * X.ell) = a / b) :
    X.roundDown z = ((a / b : ℤ) : ℝ) / 2 ^ (64 * X.ell) := by
  rw [BoxData.roundDown, div_Δ, h, floor_div a hb, mul_Δ]

theorem roundUp_eq {z : ℝ} {a b : ℤ} (hb : 0 < b) (h : z * 2 ^ (64 * X.ell) = a / b) :
    X.roundUp z = ((-(-a / b) : ℤ) : ℝ) / 2 ^ (64 * X.ell) := by
  rw [BoxData.roundUp, div_Δ, h, ceil_div a hb, mul_Δ]

theorem toZero_eq {z : ℝ} {a b : ℤ} (hb : 0 < b) (h : z * 2 ^ (64 * X.ell) = a / b) :
    X.toZero z = (tdiv a b : ℝ) / 2 ^ (64 * X.ell) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hE : (0 : ℝ) < 2 ^ (64 * X.ell) := by positivity
  have hsign : 0 ≤ z ↔ 0 ≤ a := by
    rw [← mul_nonneg_iff_of_pos_right hE, h, le_div_iff₀ hb', zero_mul]
    exact_mod_cast Iff.rfl
  unfold tdiv
  by_cases ha : a < 0
  · rw [X.toZero_of_neg (not_le.1 fun h0 => (not_le.2 ha) (hsign.1 h0)), roundUp_eq X hb h,
      ite_eq_left ha]
  · rw [X.toZero_of_nonneg (hsign.2 (not_lt.1 ha)), roundDown_eq X hb h, ite_eq_right ha]

theorem toZero_mono : Monotone X.toZero := fun a b hab => by
  rcases le_or_gt 0 a with ha | ha
  · rw [X.toZero_of_nonneg ha, X.toZero_of_nonneg (ha.trans hab)]
    exact X.le_roundDown (X.onGrid_roundDown a) ((X.roundDown_le a).trans hab)
  · rw [X.toZero_of_neg ha]
    rcases le_or_gt 0 b with hb | hb
    · rw [X.toZero_of_nonneg hb]
      exact (X.roundUp_le X.onGrid_zero ha.le).trans (X.le_roundDown X.onGrid_zero hb)
    · rw [X.toZero_of_neg hb]
      exact X.roundUp_le (X.onGrid_roundUp b) (hab.trans (X.le_roundUp b))

/-- The ends of the intervals are on the grid, so one can round before the clip. -/
theorem toZero_clip {X : BoxData (Fin n) (Fin c)} (hX : X.IsValid) (z : Fin n → ℝ) (i : Fin n) :
    X.toZero (X.clip z i) = max (X.lo i) (min (X.hi i) (X.toZero (z i))) := by
  rw [BoxData.clip, (toZero_mono X).map_max, (toZero_mono X).map_min,
    X.toZero_of_onGrid (hX.box_grid i).1, X.toZero_of_onGrid (hX.box_grid i).2]

end Round

/-! ### Entries -/

theorem getD_eq (e : ℕ) (l : List ℤ) (i : ℕ) : (l.getD i 0 : ℝ) = dyadic e l i * 2 ^ e := by
  rw [dyadic, div_mul_cancel₀ _ (by positivity)]

theorem dyadic_zip6 (e : ℕ) (φ : Row → ℤ) (sc : ℕ × ℕ) {n i : ℕ} (hi : i < n)
    (l1 l2 l3 l4 l5 l6 : List ℤ) : dyadic e (zip6 φ sc n l1 l2 l3 l4 l5 l6) i =
      (φ (sc, (l1.getD i 0, l2.getD i 0, l3.getD i 0, l4.getD i 0, l5.getD i 0, l6.getD i 0)) : ℝ) /
        2 ^ e := by
  rw [dyadic, getD_zip6 φ sc hi]

variable {X : BoxData (Fin n) (Fin c)} {C : Ctx}

/-! ### The vectors of a pass -/

theorem aVec_eq (hC : CtxRel X C) {p : List ℤ} {P : Fin c ⊕ Fin c → ℝ}
    (hp : ∀ j, P j = dyadic (64 * C.ell) p (cix j)) (i : Fin n) :
    dyadic (2 * (64 * C.ell)) (C.aVec p) i = X.stepSize P i := by
  have hi : (i : ℕ) < C.n := hC.n ▸ i.2
  have h := dyadic_scat hC.eB Fin.val_injective hC.expB (n := C.n) p (64 * C.ell) i hi
  rw [Ctx.aVec, dyadic_zip6 _ _ _ hi]
  simp only [opA]
  rw [X.stepSize_eq]
  simp only [hp]
  rw [← h, dyadic, ← two_mul]
  push_cast
  field_simp

theorem qVec_eq (hC : CtxRel X C) {u w : List ℤ} {f g : Fin n → ℝ}
    (hu : ∀ i : Fin n, f i = dyadic (64 * C.ell) u i)
    (hw : ∀ i : Fin n, g i = dyadic (64 * C.ell) w i) (j : Fin c ⊕ Fin c) :
    dyadic (64 * C.ell + 64 * C.ell) (C.qVec u w) (cix j) = (X.Aᵀ *ᵥ (f - g)) j := by
  have h := dyadic_scat hC.eAT cix_injective hC.expAT (n := C.m)
    (zip6 opSub (C.ell, C.q) C.n u w w w w w) (64 * C.ell) j (hC.m ▸ cix_lt j)
  rw [Ctx.qVec, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dyadic_zip6 _ _ _ (hC.n ▸ i.2), Pi.sub_apply, hu, hw]
  simp only [opSub, dyadic]
  push_cast
  rw [sub_div]

theorem sqVec_eq (hC : CtxRel X C) {u : List ℤ} {f : Fin n → ℝ}
    (hu : ∀ i : Fin n, f i = dyadic (64 * C.ell) u i) (j : Fin c ⊕ Fin c) :
    dyadic (2 * (64 * C.ell) + 64 * C.ell) (C.sqVec u) (cix j) = (X.Bᵀ *ᵥ fun i => f i ^ 2) j := by
  have h := dyadic_scat hC.eBT cix_injective hC.expBT (n := C.m)
    (zip6 opSq (C.ell, C.q) C.n u u u u u u) (2 * (64 * C.ell)) j (hC.m ▸ cix_lt j)
  rw [Ctx.sqVec, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = X.Bᵀ j i * f i ^ 2
  rw [dyadic_zip6 _ _ _ (hC.n ▸ i.2), hu]
  simp only [opSq, dyadic]
  push_cast
  rw [div_pow, ← pow_mul, mul_comm (64 * C.ell) 2, sq]

section Pass

variable {s : St} {S : BoxState (Fin n) (Fin c)}

theorem rhoVec_eq (hC : CtxRel X C) (hs : Rel C s S) (j : Fin c ⊕ Fin c) :
    dyadic (4 * (64 * C.ell) + 1) (C.rhoVec s.1 s.2.1 s.2.2.1) (cix j) = X.passRho S j := by
  have h1 := sqVec_eq hC hs.x j
  have h2 := qVec_eq hC hs.x hs.b j
  rw [Ctx.rhoVec, dyadic_zip6 _ _ _ (hC.m ▸ cix_lt j)]
  simp only [opRho, BoxData.passRho, BoxData.φ]
  rw [← h1, ← h2, hs.p]
  push_cast
  simp only [dyadic]
  have e : ∀ k, (2 : ℝ) ^ (k * (64 * C.ell)) = (2 ^ (64 * C.ell)) ^ k := fun k => by
    rw [mul_comm, pow_mul]
  have hE : (2 : ℝ) ^ (64 * C.ell) ≠ 0 := by positivity
  simp only [pow_add, e]
  generalize (2 : ℝ) ^ (64 * C.ell) = E at *
  field_simp

theorem vVec_eq (hC : CtxRel X C) (hs : Rel C s S) (i : Fin n) :
    dyadic (dUnit C) (C.vVec s.1 s.2.1 s.2.2.1) i = X.passV S i := by
  have hi : (i : ℕ) < C.n := hC.n ▸ i.2
  have h := dyadic_scat hC.eA Fin.val_injective hC.expA (n := C.n)
    (C.rhoVec s.1 s.2.1 s.2.2.1) (4 * (64 * C.ell) + 1) i hi
  have h2 : (X.A *ᵥ X.passRho S) i =
      ∑ j, X.A i j * dyadic (4 * (64 * C.ell) + 1) (C.rhoVec s.1 s.2.1 s.2.2.1) (cix j) := by
    change ∑ j, X.A i j * X.passRho S j = _
    exact Finset.sum_congr rfl fun j _ => by rw [rhoVec_eq hC hs]
  rw [Ctx.vVec, dyadic_zip6 _ _ _ hi]
  simp only [opV, BoxData.passV]
  rw [h2, ← h, hC.θ, dUnit, dyadic, pow_add _ _ C.q]
  push_cast
  field_simp

theorem aVec_pos (hC : CtxRel X C) {p : List ℤ} {P : Fin c ⊕ Fin c → ℝ}
    (hp : ∀ j, P j = dyadic (64 * C.ell) p (cix j)) (hP : ∀ j, 0 < P j) {i : ℕ} (hi : i < C.n) :
    0 < (C.aVec p).getD i 0 := by
  have h1 := X.one_le_stepSize hP ⟨i, hC.n ▸ hi⟩
  rw [← aVec_eq hC hp] at h1
  have h2 : (0 : ℝ) < ((C.aVec p).getD i 0 : ℝ) := by
    rw [getD_eq (2 * (64 * C.ell))]
    exact mul_pos (by linarith) (by positivity)
  exact_mod_cast h2

theorem yVec_eq (hX : X.IsValid) (hC : CtxRel X C) (hs : Rel C s S) (hp : ∀ j, 0 < S.p j)
    (i : Fin n) : dyadic (64 * C.ell) (C.yVec s.1 s.2.1 s.2.2.1 s.2.2.2) i = X.passY S i := by
  have hi : (i : ℕ) < C.n := hC.n ▸ i.2
  have ha := aVec_eq hC hs.p i
  have hv := vVec_eq hC hs i
  have hpos := aVec_pos hC hs.p hp hi
  have hE : (0 : ℝ) < 2 ^ (64 * C.ell) := by positivity
  rw [Ctx.yVec, dyadic_zip6 _ _ _ hi, BoxData.passY, toZero_clip hX]
  -- the denominator
  let y : Row := ((C.ell, C.q), (s.2.1.getD i 0, (C.aVec s.1).getD i 0,
    (C.vVec s.1 s.2.1 s.2.2.1).getD i 0, s.2.2.2.getD i 0, C.lo.getD i 0, C.hi.getD i 0))
  have hden : 0 < opDen y := mul_pos hpos (by positivity)
  have hdenR : (opDen y : ℝ) =
      ((C.aVec s.1).getD i 0 : ℝ) * 2 ^ (2 * (64 * C.ell) + 1 + C.q) := by
    simp only [opDen, y]; push_cast; rfl
  have hmain := toZero_eq X (z := S.x i + (X.passV S i - S.d i) / X.stepSize S.p i)
    (a := s.2.1.getD i 0 * opDen y + ((C.vVec s.1 s.2.1 s.2.2.1).getD i 0 - s.2.2.2.getD i 0))
    (b := opDen y) hden (by
      have hposR : (0 : ℝ) < ((C.aVec s.1).getD i 0 : ℝ) := by exact_mod_cast hpos
      rw [← ha, ← hv, hs.x, hs.d, ← hC.ell]
      push_cast
      rw [hdenR]
      simp only [dyadic, dUnit]
      have e : ∀ k, (2 : ℝ) ^ (k * (64 * C.ell)) = (2 ^ (64 * C.ell)) ^ k := fun k => by
        rw [mul_comm, pow_mul]
      simp only [pow_add, e]
      generalize (2 : ℝ) ^ (64 * C.ell) = E at *
      generalize ((C.aVec s.1).getD i 0 : ℝ) = a at *
      field_simp)
  rw [hmain, hC.lo, hC.hi, ← hC.ell, dyadic, dyadic]
  change ((max (C.lo.getD i 0) (min (C.hi.getD i 0) (tdiv _ (opDen y))) : ℤ) : ℝ) / _ = _
  push_cast
  rw [min_div_div_right hE.le, max_div_div_right hE.le]

theorem pVec_eq (hX : X.IsValid) (hC : CtxRel X C) (hs : Rel C s S) (hp : ∀ j, 0 < S.p j)
    (j : Fin c ⊕ Fin c) :
    (X.pass S).p j = dyadic (64 * C.ell) (C.pVec s.1 s.2.1 s.2.2.1 s.2.2.2) (cix j) := by
  have h : dyadic (64 * C.ell + 64 * C.ell) (C.qVec (C.yVec s.1 s.2.1 s.2.2.1 s.2.2.2) s.2.2.1)
      (cix j) = X.passQ S j := qVec_eq hC (fun i => (yVec_eq hX hC hs hp i).symm) hs.b j
  rw [Ctx.pVec, dyadic_zip6 _ _ _ (hC.m ▸ cix_lt j)]
  change X.roundUp (S.p j * (1 - X.passQ S j + X.passQ S j ^ 2)) = _
  rw [hC.ell]
  refine roundUp_eq X (by positivity) ?_
  rw [← h, hs.p, ← hC.ell]
  simp only [dyadic]
  push_cast
  have e : ∀ k, (2 : ℝ) ^ (k * (64 * C.ell)) = (2 ^ (64 * C.ell)) ^ k := fun k => by
    rw [mul_comm, pow_mul]
  have hE : (2 : ℝ) ^ (64 * C.ell) ≠ 0 := by positivity
  simp only [pow_add, e]
  generalize (2 : ℝ) ^ (64 * C.ell) = E at *
  field_simp

theorem xVec_eq (hX : X.IsValid) (hC : CtxRel X C) (hs : Rel C s S) (hp : ∀ j, 0 < S.p j)
    (hp' : ∀ j, 0 < (X.pass S).p j) (i : Fin n) :
    (X.pass S).x i = dyadic (64 * C.ell) (C.xVec s.1 s.2.1 s.2.2.1 s.2.2.2) i := by
  have hi : (i : ℕ) < C.n := hC.n ▸ i.2
  have ha := aVec_eq hC hs.p i
  have ha' := aVec_eq hC (pVec_eq hX hC hs hp) i
  have hy := yVec_eq hX hC hs hp i
  have hpos := aVec_pos hC (pVec_eq hX hC hs hp) hp' hi
  rw [Ctx.xVec, dyadic_zip6 _ _ _ hi]
  change X.toZero (X.stepSize S.p i * X.passY S i / X.stepSize (X.pass S).p i) = _
  rw [hC.ell]
  refine toZero_eq X hpos ?_
  have hposR : (0 : ℝ) <
      ((C.aVec (C.pVec s.1 s.2.1 s.2.2.1 s.2.2.2)).getD i 0 : ℝ) := by exact_mod_cast hpos
  rw [← ha, ← ha', ← hy, ← hC.ell]
  simp only [dyadic]
  push_cast
  generalize ((C.aVec (C.pVec s.1 s.2.1 s.2.2.1 s.2.2.2)).getD i 0 : ℝ) = a at *
  field_simp

theorem dVec_eq (hC : CtxRel X C) (hs : Rel C s S) (i : Fin n) :
    (X.pass S).d i = dyadic (dUnit C) (C.dVec s.1 s.2.1 s.2.2.1 s.2.2.2) i := by
  have hi : (i : ℕ) < C.n := hC.n ▸ i.2
  have hv := vVec_eq hC hs i
  rw [Ctx.dVec, dyadic_zip6 _ _ _ hi]
  change X.toZero ((1 + X.θ) * S.d i - X.θ * X.passV S i) = _
  have e : ∀ k, (2 : ℝ) ^ (k * (64 * C.ell)) = (2 ^ (64 * C.ell)) ^ k := fun k => by
    rw [mul_comm, pow_mul]
  rw [toZero_eq X (a := s.2.2.2.getD i 0 * (2 ^ C.q + 1) - (C.vVec s.1 s.2.1 s.2.2.1).getD i 0)
    (b := 2 ^ (4 * (64 * C.ell) + 1 + 2 * C.q)) (by positivity) (by
      rw [← hv, hs.d, hC.θ, ← hC.ell]
      simp only [dyadic, dUnit]
      push_cast
      simp only [pow_add, e, two_mul C.q]
      have hE : (2 : ℝ) ^ (64 * C.ell) ≠ 0 := by positivity
      generalize (2 : ℝ) ^ (64 * C.ell) = E at *
      field_simp)]
  simp only [opD, dUnit, ← hC.ell]
  push_cast
  simp only [pow_add, e]
  have hE : (2 : ℝ) ^ (64 * C.ell) ≠ 0 := by positivity
  generalize (2 : ℝ) ^ (64 * C.ell) = E at *
  field_simp

theorem barVec_eq (hX : X.IsValid) (hC : CtxRel X C) (hs : Rel C s S) (hp : ∀ j, 0 < S.p j)
    (i : Fin n) :
    (X.pass S).ybar i = dyadic (64 * C.ell) (C.barVec s.1 s.2.1 s.2.2.1 s.2.2.2) i := by
  have hi : (i : ℕ) < C.n := hC.n ▸ i.2
  have hy := yVec_eq hX hC hs hp i
  have hd := dVec_eq hC hs i
  have hsign : 0 < (X.pass S).d i ↔ 0 < (C.dVec s.1 s.2.1 s.2.2.1 s.2.2.2).getD i 0 := by
    rw [hd, dyadic, div_pos_iff_of_pos_right (by positivity)]
    exact_mod_cast Iff.rfl
  have hmid : (S.ybar i + X.θ * X.passY S i) / (1 + X.θ) * 2 ^ (64 * X.ell) =
      ((s.2.2.1.getD i 0 * 2 ^ C.q + (C.yVec s.1 s.2.1 s.2.2.1 s.2.2.2).getD i 0 : ℤ) : ℝ) /
        ((2 ^ C.q + 1 : ℤ) : ℝ) := by
    rw [← hy, hs.b, hC.θ, ← hC.ell]
    simp only [dyadic]
    push_cast
    field_simp
  rw [Ctx.barVec, dyadic_zip6 _ _ _ hi]
  change (if 0 < (X.pass S).d i then X.roundDown ((S.ybar i + X.θ * X.passY S i) / (1 + X.θ))
    else X.roundUp ((S.ybar i + X.θ * X.passY S i) / (1 + X.θ))) = _
  simp only [opBar, opMid, hsign, hC.ell]
  split_ifs
  · exact roundDown_eq X (by positivity) hmid
  · exact roundUp_eq X (by positivity) hmid

/-- The pass on integers is the pass of Algorithm 5. -/
theorem rel_pass (hX : X.IsValid) (hC : CtxRel X C) (hs : Rel C s S) (hp : ∀ j, 0 < S.p j)
    (hp' : ∀ j, 0 < (X.pass S).p j) : Rel C (pass C s) (X.pass S) :=
  ⟨pVec_eq hX hC hs hp, xVec_eq hX hC hs hp hp', barVec_eq hX hC hs hp, dVec_eq hC hs⟩

end Pass

end BoxProgram

end MinCostFlowRandomizedNearLinear
