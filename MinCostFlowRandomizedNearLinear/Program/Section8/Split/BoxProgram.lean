module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Numbers

/-!
# Programs for the box problem (for Lemma 8.7)

The capacities, the numbers `a_e`, the normalizers of the tests, and the box problem, each with its time
budget.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

variable {A : Layout Raw} {Y : Type} {B : Layout Y} {k : ℕ}

namespace Raw.IsValid

variable {X : Raw}

theorem u_le (h : X.IsValid) {r : ℕ} (hr : r < X.D) : X.u r ≤ 2 ^ (10 * X.κ) := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.u_le hr

theorem lga_le (h : X.IsValid) {r : ℕ} (hr : r < X.D) : X.lga r ≤ 10 * X.κ + 1 := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.lga_le hr

theorem aa_le (h : X.IsValid) {r : ℕ} (hr : r < X.D) : X.aa r ≤ 2 ^ (10 * X.κ + 1) := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.aa_le hr

theorem lgV_le (h : X.IsValid) (c : ℕ) : X.lgV c ≤ 11 * X.κ + 17 := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.lgV_le c

end Raw.IsValid

theorem bnd_u : Bnd (dm Raw.D) κ₁ fun p => p.1.u p.2 := (bnd₁ (bnd_pow 10 0)).of_le fun _ h => h.1.u_le h.2

theorem bnd_aa : Bnd (dm Raw.D) κ₁ fun p => p.1.aa p.2 := (bnd₁ (bnd_pow 10 1)).of_le fun _ h => h.1.aa_le h.2

theorem bnd_lin (c d : ℕ) : Bnd Raw.IsValid Raw.κ fun X => c * X.κ + d := ((Bnd.const c).mul .self).add (.const d)

theorem bnd_lga : Bnd (dm Raw.D) κ₁ fun p => p.1.lga p.2 := (bnd₁ (bnd_lin 10 1)).of_le fun _ h => h.1.lga_le h.2

/-- The number `Q₀`. -/
theorem lin_Q (hκ : Has A .nat Raw.κ) (hq : Has A .nat Raw.rounds) {N : Raw → ℕ} :
    Lin A .nat Raw.Q Raw.IsValid Raw.κ N (k + 1) := by
  have h1 : Bnd Raw.IsValid Raw.κ fun X => X.κ * X.κ := Bnd.self.mul .self
  have h2 : Bnd Raw.IsValid Raw.κ fun X => X.κ * (X.κ * X.κ) := Bnd.self.mul h1
  refine Lin.mul ((Lin.natConst (2 ^ 32)).mul (hκ.lin.mul (hκ.lin.mul hκ.lin .self .self) .self h1) (.const _) h2) hq.lin
    ((Bnd.const _).mul h2) (bnd_Q.of_le fun X h => ?_)
  have h3 := h.κ_ge
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))))

/-- The capacities. -/
theorem lin_u (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges) (hτ : Has A .nat Raw.τ)
    (hL : Has A Layout.nat.list Raw.νL) (hR : Has A Layout.nat.list Raw.νR) (hQ : Has A .nat Raw.Q)
    (hcw : Has A Layout.nat.list fun X => tab X.m X.cw) (hpar : Has A Layout.nat.list fun X => tab (2 * X.n) X.par)
    (hC : Has A Layout.nat.list fun X => tab (2 * X.n) X.L) :
    Lin A Layout.nat.list (fun X => tab X.D X.u) Raw.IsValid Raw.κ Raw.sz 1 := by
  have h2 : ∀ {n : Raw → ℕ}, Lin (A.prod .nat) .nat (fun p => 2 * p.1.Q) (dm n) κ₁ (fun _ => 0) 1 := fun {n} =>
    (Lin.natConst 2).mul hQ.up.lin (.const 2) (bnd₁ bnd_Q)
  have hb2 : ∀ {n : Raw → ℕ}, Bnd (dm n) κ₁ fun p => 2 * p.1.Q := (Bnd.const 2).mul (bnd₁ bnd_Q)
  refine lin_tab (lin_D hn hE) (lin_kinds hn hE (f₁ := fun X r => 2 * X.Q * (X.τ * X.cw r))
    (f₂ := fun X c => if X.par c = c then 0 else X.L c) (f₃ := fun X v => 2 * X.Q * X.nuL v)
    (f₄ := fun X v => 2 * X.Q * X.nuR v) ?_ ?_ ?_ ?_) D_le_sz
  · exact h2.mul (hτ.up.lin.mul (hcw.up.rd 0 Lin.arg fun _ h => h.2) (bnd₁ bnd_τ) bnd_cw) hb2
      ((bnd₁ bnd_τ).mul bnd_cw)
  · exact Lin.dite (p := fun p : Raw × ℕ => p.1.par p.2 = p.2)
      (Lin.eq (F := fun p : Raw × ℕ => p.1.par p.2) (hpar.up.rd 0 Lin.arg fun _ h => h.2) Lin.arg) (Lin.natConst 0)
      (hC.up.rd 0 Lin.arg fun _ h => h.1.2)
  · refine h2.mul (hL.up.lin.get 0 Lin.arg fun p hp => ?_) hb2 (bnd_nu.of_le fun p _ => Nat.le_add_right _ _)
    rw [hp.1.lengths.2.2.1]; exact hp.2
  · refine h2.mul (hR.up.lin.get 0 Lin.arg fun p hp => ?_) hb2 (bnd_nu.of_le fun p _ => Nat.le_add_left _ _)
    rw [hp.1.lengths.2.2.2]; exact hp.2

/-- The exponents of the numbers `a_e`. -/
theorem lin_lga (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hu : Has A Layout.nat.list fun X => tab X.D X.u) :
    Lin A Layout.nat.list (fun X => tab X.D X.lga) Raw.IsValid Raw.κ Raw.sz 1 := by
  have h1 : Bnd (dm Raw.D) κ₁ fun p => 2 * p.1.u p.2 := (Bnd.const 2).mul bnd_u
  exact lin_tab (lin_D hn hE) ((((Lin.natConst 2).mul (hu.up.rd 0 Lin.arg fun _ h => h.2) (.const 2) bnd_u).tsub
    (Lin.natConst 1) h1 (.const 1)).size (h1.of_le fun _ _ => Nat.sub_le _ _)) D_le_sz

/-- The numbers `a_e`. -/
theorem lin_aa (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hu : Has A Layout.nat.list fun X => tab X.D X.u) (hg : Has A Layout.nat.list fun X => tab X.D X.lga) :
    Lin A Layout.nat.list (fun X => tab X.D X.aa) Raw.IsValid Raw.κ Raw.sz 1 := by
  have h1 : ∃ K, ∀ p, dm Raw.D p → p.1.lga p.2 ≤ K * (κ₁ p + 1) := ⟨10, fun p h => by
    have := h.1.lga_le h.2
    change p.1.lga p.2 ≤ 10 * (p.1.κ + 1); omega⟩
  have h2 : Lin (A.prod .nat) .nat (fun p => 1 * 2 ^ p.1.lga p.2) (dm Raw.D) κ₁ (fun _ => 0) 1 :=
    (Lin.natConst 1).shiftLeft (hg.up.rd 0 Lin.arg fun _ h => h.2) (.const 1) h1
  exact lin_tab (lin_D hn hE) (Lin.dite (p := fun p : Raw × ℕ => p.1.u p.2 = 0)
    (Lin.eq (F := fun p : Raw × ℕ => p.1.u p.2) (hu.up.rd 0 Lin.arg fun _ h => h.2) (Lin.natConst 0)) (Lin.natConst 0)
    (h2.congr (fun _ h => h.1) fun _ _ => (Nat.one_mul _).symm)) D_le_sz

/-- The exponents of the normalizers. -/
theorem lin_lgV (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hr : Has A (Layout.nat.prod .bool).list.list fun X => tab X.D X.row)
    (ha : Has A Layout.nat.list fun X => tab X.D X.aa) :
    Lin A Layout.nat.list (fun X => tab (2 * X.n) X.lgV) Raw.IsValid Raw.κ Raw.sz 3 := by
  have hG : ∀ X : Raw, X.IsValid → ∀ r < X.D, ((X.aa r : ℕ) : ℤ).natAbs ≤ 2 ^ (10 * X.κ + 1) := fun X h r hr => by
    rw [Int.natAbs_natCast]; exact h.aa_le hr
  have hb : Bnd (dm fun X => 2 * X.n) κ₁ fun p => (csum p.1.D p.1.absRow (fun r => (p.1.aa r : ℤ)) p.2).natAbs :=
    bnd_csum (g := fun X r => (X.aa r : ℤ)) bnd_D (bnd_pow 10 1) (fun _ h _ => h.length_absRow_le) hG
  have h1 := lin_natAbs (Lin.csums (ℓ := Raw.κ) (k := 1) (g := fun X r => (X.aa r : ℤ)) (lin_2n hn) (lin_D hn hE)
    (lin_absRow hr) ((ha.up.rd 0 Lin.arg fun _ h => h.2).ofNat bnd_aa) 4
    (fun X _ => two_n_le_sz X) (fun X _ => D_le_sz X) (fun X h r hr => by have := h.length_absRow_le hr; omega) bnd_D
    (fun X h r hr => h.colAbs_lt hr) ((Bnd.const 2).mul bnd_n) (bnd_pow 10 1) hG) two_n_le_sz hb
  have hb1 := hb.of_le (f := fun p => (csum p.1.D p.1.absRow (fun r => (p.1.aa r : ℤ)) p.2).natAbs - 1) fun _ _ =>
    Nat.sub_le _ _
  refine Lin.bring h1 ?_
  have h2 := (Has.right (A := A) (Has.here (C := Layout.nat.list) (F := fun X : Raw =>
    tab (2 * X.n) fun c => (csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs))).up (B := .nat)
  refine lin_tab (lin_2n hn.left) ((Lin.natConst 16).add ((Lin.tsub (h2.rd 0 Lin.arg fun _ h => h.2)
    (Lin.natConst 1) hb (.const 1)).size hb1) (.const 16) (hb1.of_le fun _ _ => ?_)) two_n_le_sz
  exact Nat.size_le.2 Nat.lt_two_pow_self

/-- The rows of the test matrix. -/
theorem lin_mrow (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hr : Has A (Layout.nat.prod .bool).list.list fun X => tab X.D X.row)
    (hu : Has A Layout.nat.list fun X => tab X.D X.u) (hg : Has A Layout.nat.list fun X => tab X.D X.lga)
    (hV : Has A Layout.nat.list fun X => tab (2 * X.n) X.lgV) :
    Lin A (Layout.nat.prod (Layout.bool.prod .nat)).list.list (fun X => tab X.D X.mrow) Raw.IsValid Raw.κ Raw.sz 2 := by
  refine lin_tab (lin_D hn hE) (Lin.dite (p := fun p : Raw × ℕ => p.1.u p.2 = 0)
    (Lin.eq (F := fun p : Raw × ℕ => p.1.u p.2) (hu.up.rd 0 Lin.arg fun _ h => h.2) (Lin.natConst 0)) Lin.nil ?_) D_le_sz
  refine absorb₀ (N := κ₁) (k := 1) (Lin.map' (l := fun p : Raw × ℕ => p.1.row p.2)
    (C := Layout.nat.prod (Layout.bool.prod .nat))
    (f := fun q => (q.2.1, q.2.2, q.1.1.lgV q.2.1 - q.1.1.lga q.1.2)) (hr.up.rd [] Lin.arg fun _ h => h.1.2)
    (Lin.arg.fst.pair (Lin.arg.snd.pair (Lin.tsub (hV.up.up.rd 0 Lin.arg.fst fun q hq => ?_)
      (hg.up.up.rd 0 Has.arg.up.lin fun q hq => hq.1.1.2) ?_ (bnd_lga.lift (p := Prod.fst) fun _ h => h.1.1)))) 2
    fun p hp => hp.1.1.length_row_le hp.1.2) 1 (fun _ _ => by omega) le_rfl
  · exact hq.1.1.1.col_lt hq.1.1.2 _ hq.2
  · exact ((bnd_lin 11 17).lift (p := fun q : (Raw × ℕ) × ℕ × Bool => q.1.1) fun _ h => h.1.1.1).of_le fun q hq =>
      hq.1.1.1.lgV_le _

theorem lin_64 (hκ : Has A .nat Raw.κ) {n : Raw → ℕ} :
    Lin (A.prod .nat) .nat (fun p => 64 * p.1.κ) (dm n) κ₁ (fun _ => 0) (k + 1) :=
  (Lin.natConst 64).mul hκ.up.lin (.const 64) (bnd₁ .self)

theorem bnd_64 {n : Raw → ℕ} : Bnd (dm n) κ₁ fun p => 64 * p.1.κ := (Bnd.const 64).mul (bnd₁ .self)

theorem bnd_hi' : Bnd (dm Raw.D) κ₁ fun p => p.1.u p.2 * 2 ^ (64 * p.1.κ - p.1.lga p.2) :=
  bnd_u.mul ((bnd₁ (bnd_pow 64 0)).of_le fun p _ => Nat.pow_le_pow_right two_pos (by omega))

theorem bnd_hi : Bnd (dm Raw.D) κ₁ fun p => (p.1.hi p.2).natAbs :=
  bnd_hi'.of_le fun _ _ => (Int.natAbs_natCast _).le

/-- The upper ends of the intervals. -/
theorem lin_hi (hκ : Has A .nat Raw.κ) (hu : Has A Layout.nat.list fun X => tab X.D X.u)
    (hg : Has A Layout.nat.list fun X => tab X.D X.lga) :
    Lin (A.prod .nat) .int (fun p => p.1.hi p.2) (dm Raw.D) κ₁ (fun _ => 0) 1 := by
  refine Lin.ofNat ((hu.up.rd 0 Lin.arg fun _ h => h.2).shiftLeft
    ((lin_64 hκ).tsub (hg.up.rd 0 Lin.arg fun _ h => h.2) bnd_64 bnd_lga) bnd_u ⟨64, fun p _ => ?_⟩) bnd_hi'
  change 64 * p.1.κ - p.1.lga p.2 ≤ 64 * (p.1.κ + 1); omega

/-- The exponent of `θ`. -/
theorem lin_q (hκ : Has A .nat Raw.κ) (hQ : Has A .nat Raw.Q) {N : Raw → ℕ} (c : ℕ) :
    Lin A .nat (fun X => Nat.size (c * X.κ * X.Q) - 1) Raw.IsValid Raw.κ N 1 := by
  have h1 : Bnd Raw.IsValid Raw.κ fun X => c * X.κ := (Bnd.const c).mul .self
  have h2 : Bnd Raw.IsValid Raw.κ fun X => c * X.κ * X.Q := h1.mul bnd_Q
  exact ((((Lin.natConst c).mul hκ.lin (.const c) .self).mul hQ.lin h1 bnd_Q).size h2).tsub
    (Lin.natConst 1) (h2.of_le fun _ _ => Nat.size_le.2 Nat.lt_two_pow_self) (.const 1)

/-- The costs. -/
theorem lin_cost (hn : Has A .nat Raw.n) (hκ : Has A .nat Raw.κ) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (ha : Has A Layout.nat.list fun X => tab X.D X.aa) :
    Lin (A.prod .nat) .int (fun p => p.1.cost p.2) (dm Raw.D) κ₁ (fun _ => 0) 1 := by
  have hm3 : Lin (A.prod .nat) .nat (fun p => p.1.m + 3 * p.1.n) (dm Raw.D) κ₁ (fun _ => 0) 1 :=
    Lin.add hE.up.lin.length ((Lin.natConst 3).mul hn.up.lin (.const 3) (bnd₁ bnd_n)) (bnd₁ bnd_m)
      ((Bnd.const 3).mul (bnd₁ bnd_n))
  refine Lin.ofNat (Lin.dite (p := fun p : Raw × ℕ => p.2 < p.1.m + 3 * p.1.n) (Lin.lt Lin.arg hm3) (Lin.natConst 0)
    (((ha.up.rd 0 Lin.arg fun _ h => h.2).shiftLeft (lin_64 hκ) bnd_aa ⟨64, fun p _ => ?_⟩).sub fun _ h => h.1))
    ((bnd_aa.mul (bnd₁ (bnd_pow 64 0))).of_le fun p _ => ?_)
  · change 64 * p.1.κ ≤ 64 * (p.1.κ + 1); omega
  · split_ifs
    · exact Nat.zero_le _
    · exact le_rfl

/-- An object whose parts are computed. -/
theorem Lin.mk {X Y Z : Type*} {A : Layout X} {B : Layout Y} {g : Z → Y} {F : X → Z} {dom : X → Prop} {ℓ N : X → ℕ}
    {k : ℕ} (h : Lin A B (fun x => g (F x)) dom ℓ N k) : Lin A (B.comap g) F dom ℓ N k := h

theorem lin_box_q (hκ : Has A .nat Raw.κ) (hQ : Has A .nat Raw.Q) :
    Lin A .nat (fun X => X.box.q) Raw.IsValid Raw.κ Raw.sz 2 := by
  have h : Lin A .nat (fun X => Nat.size (2 ^ 59 * X.κ * X.Q) - 1) Raw.IsValid Raw.κ Raw.sz 1 :=
    lin_q hκ hQ (2 ^ 59)
  exact h.up 1 (fun _ _ => by omega) (by omega)

theorem lin_box_lists (hn : Has A .nat Raw.n) (hκ : Has A .nat Raw.κ)
    (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hu : Has A Layout.nat.list fun X => tab X.D X.u) (hg : Has A Layout.nat.list fun X => tab X.D X.lga)
    (ha : Has A Layout.nat.list fun X => tab X.D X.aa) :
    Lin A (Layout.int.list.prod (Layout.int.list.prod Layout.int.list)) (fun X => (X.box.lo, X.box.hi, X.box.c))
      Raw.IsValid Raw.κ Raw.sz 2 := by
  have hD := lin_D (k := 0) hn hE (N := Raw.sz)
  have h3 : Lin A Layout.int.list (fun X => X.box.lo) Raw.IsValid Raw.κ Raw.sz 1 :=
    lin_tab hD ((lin_hi hκ hu hg).neg bnd_hi) D_le_sz
  have h4 : Lin A Layout.int.list (fun X => X.box.hi) Raw.IsValid Raw.κ Raw.sz 1 :=
    lin_tab hD (lin_hi hκ hu hg) D_le_sz
  have h5 : Lin A Layout.int.list (fun X => X.box.c) Raw.IsValid Raw.κ Raw.sz 1 :=
    lin_tab hD (lin_cost hn hκ hE ha) D_le_sz
  exact (h3.pair (h4.pair h5)).up 1 (fun _ _ => by omega) (by omega)

/-- The box problem. -/
theorem lin_box (hn : Has A .nat Raw.n) (hκ : Has A .nat Raw.κ) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hQ : Has A .nat Raw.Q)
    (hr : Has A (Layout.nat.prod .bool).list.list fun X => tab X.D X.row)
    (hu : Has A Layout.nat.list fun X => tab X.D X.u) (hg : Has A Layout.nat.list fun X => tab X.D X.lga)
    (ha : Has A Layout.nat.list fun X => tab X.D X.aa) (hV : Has A Layout.nat.list fun X => tab (2 * X.n) X.lgV) :
    Lin A BoxInput.layout Raw.box Raw.IsValid Raw.κ Raw.sz 2 := by
  have h1 : Lin A .nat (fun X => X.box.ell) Raw.IsValid Raw.κ Raw.sz 2 := hκ.lin
  have h2 : Lin A SparseRows.layout (fun X => X.box.rows) Raw.IsValid Raw.κ Raw.sz 2 := lin_mrow hn hE hr hu hg hV
  have h3 : Lin A .nat (fun X => X.box.cols) Raw.IsValid Raw.κ Raw.sz 2 := lin_2n hn
  exact Lin.mk (h1.pair ((lin_box_q hκ hQ).pair (h2.pair (h3.pair (lin_box_lists hn hκ hE hu hg ha)))))

end SplitProgram

end MinCostFlowRandomizedNearLinear
