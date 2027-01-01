module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Network

/-!
# Programs for the numbers of the split network (for Lemma 8.7)

The weights inside of the candidates and the numbers `L(C)`, each with its time budget.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

variable {A : Layout Raw} {Y : Type} {B : Layout Y} {k : ℕ}

/-! ### The numbers `L(C)` -/

namespace Raw.IsValid

variable {X : Raw}

theorem κ_ge (h : X.IsValid) : 32 ≤ X.κ := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.κ_ge

theorem lengths (h : X.IsValid) : X.w.length = X.m ∧ X.cand.length = X.n ∧ X.νL.length = X.n ∧ X.νR.length = X.n := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact ⟨hA.w_length, hA.cand_length, hA.νL_length, hA.νR_length⟩

theorem τ_le (h : X.IsValid) : X.τ ≤ 2 ^ (3 * X.κ) := by
  obtain ⟨H, S, hA⟩ := h.agrees
  rw [hA.τ_eq, hA.κ_eq]; exact SplitData.τ_le hA.hH hA.hS

theorem cw_le (h : X.IsValid) {e : ℕ} (he : e < X.m) : X.cw e ≤ 2 ^ X.κ ∧ X.w.getD e 0 ≤ 2 ^ X.κ := by
  obtain ⟨H, S, hA⟩ := h.agrees
  have h1 : H.w ⟨e, he⟩ ≤ 2 ^ H.κ :=
    (Finset.single_le_sum (f := H.w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
      (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (SplitData.W_le hA.hH))
  rw [hA.w_eq, ← hA.κ_eq] at h1
  refine ⟨?_, h1⟩
  unfold Raw.cw
  split_ifs
  · exact h1
  · exact Nat.zero_le _

theorem nu_le (h : X.IsValid) {v : ℕ} (hv : v < X.n) : X.nuL v + X.nuR v ≤ 2 ^ X.κ := by
  obtain ⟨H, S, hA⟩ := h.agrees
  have h1 := SplitData.ν_le hA.hH hA.hS ⟨v, hv⟩
  unfold SplitData.ν at h1
  rw [hA.νL_eq, hA.νR_eq, ← hA.κ_eq] at h1
  exact h1

theorem val_le (h : X.IsValid) {r : ℕ} (hr : r < X.D) : X.val r ≤ 2 ^ (4 * X.κ) := by
  have h2 : 2 ^ X.κ ≤ 2 ^ (4 * X.κ) := Nat.pow_le_pow_right two_pos (by omega)
  unfold Raw.D at hr
  unfold Raw.val
  split_ifs with h1 h3 h4
  · calc X.τ * X.cw r ≤ 2 ^ (3 * X.κ) * 2 ^ X.κ := Nat.mul_le_mul h.τ_le (h.cw_le h1).1
      _ = _ := by rw [← pow_add]; congr 1; ring
  · exact Nat.zero_le _
  · have := h.nu_le (v := r - (X.m + 2 * X.n)) (by omega); omega
  · have := h.nu_le (v := r - (X.m + 3 * X.n)) (by omega); omega

theorem length_row_le (h : X.IsValid) {r : ℕ} (hr : r < X.D) : (X.row r).length ≤ 2 * (X.κ + 1) := by
  obtain ⟨H, S, hA⟩ := h.agrees
  have := hA.length_row_le hr; omega

theorem col_lt (h : X.IsValid) {r : ℕ} (hr : r < X.D) : ∀ a ∈ X.row r, a.1 < 2 * X.n := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.col_lt hr

theorem length_absRow_le (h : X.IsValid) {r : ℕ} (hr : r < X.D) : (X.absRow r).length ≤ 2 * (X.κ + 1) := by
  unfold Raw.absRow; rw [List.length_map]; exact h.length_row_le hr

theorem colAbs_lt (h : X.IsValid) {r : ℕ} (hr : r < X.D) : ∀ a ∈ X.absRow r, a.1 < 2 * X.n := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact h.col_lt hr b hb

theorem Q_le (h : X.IsValid) : X.Q ≤ 2 ^ (5 * X.κ + 1) := by
  obtain ⟨H, S, hA⟩ := h.agrees
  have h1 := CutGraph.R_le hA.hH
  rw [← hA.Q_eq, ← hA.κ_eq] at h1; omega

end Raw.IsValid

theorem bnd_pow (c d : ℕ) : Bnd Raw.IsValid Raw.κ fun X => 2 ^ (c * X.κ + d) :=
  .pow (c + d) fun X _ => by
    have : d ≤ d * (X.κ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [Nat.add_mul]; have : c * X.κ ≤ c * (X.κ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _); omega

theorem bnd_τ : Bnd Raw.IsValid Raw.κ Raw.τ := (bnd_pow 3 0).of_le fun _ h => h.τ_le

theorem bnd_cw : Bnd (dm Raw.m) κ₁ fun p => p.1.cw p.2 :=
  (bnd₁ (bnd_pow 1 0)).of_le fun p h => by have := (h.1.cw_le h.2).1; rw [one_mul, add_zero]; exact this

theorem bnd_nu : Bnd (dm Raw.n) κ₁ fun p => p.1.nuL p.2 + p.1.nuR p.2 :=
  (bnd₁ (bnd_pow 1 0)).of_le fun p h => by have := h.1.nu_le h.2; rw [one_mul, add_zero]; exact this

theorem bnd_Q : Bnd Raw.IsValid Raw.κ Raw.Q := (bnd_pow 5 1).of_le fun _ h => h.Q_le

/-- The weights inside of the candidates. -/
theorem lin_cw (hE : Has A (Layout.nat.prod .nat).list Raw.edges) (hw : Has A Layout.nat.list Raw.w)
    (hc : Has A Layout.nat.list Raw.cand) :
    Lin A Layout.nat.list (fun X => tab X.m X.cw) Raw.IsValid Raw.κ Raw.sz 1 := by
  have hs := lin_ends (k := 1) hE (N := fun _ => 0) (dom := dm Raw.m) fun p hp => hp.2
  refine lin_tab (lin_m hE) (Lin.dite (p := fun p : Raw × ℕ => p.1.cnd (p.1.src p.2) = p.1.cnd (p.1.tgt p.2)) ?_
    ((hw.up.lin.get 0 Lin.arg fun p hp => ?_).sub fun _ h => h.1) (Lin.natConst 0)) fun X => by have := sz_le X; omega
  · refine Lin.eq (hc.up.lin.get 0 hs.fst fun p hp => ?_) (hc.up.lin.get 0 hs.snd fun p hp => ?_)
    · rw [hp.1.lengths.2.1]; exact (hp.1.src_lt hp.2).1
    · rw [hp.1.lengths.2.1]; exact (hp.1.src_lt hp.2).2
  · rw [hp.1.lengths.1]; exact hp.2

/-- Branches on the kind of a row. -/
theorem lin_kinds (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    {f₁ f₂ f₃ f₄ : Raw → ℕ → Y}
    (h₁ : Lin (A.prod .nat) B (fun p => f₁ p.1 p.2) (dm Raw.m) κ₁ (fun _ => 0) (k + 1))
    (h₂ : Lin (A.prod .nat) B (fun p => f₂ p.1 p.2) (dm fun X => 2 * X.n) κ₁ (fun _ => 0) (k + 1))
    (h₃ : Lin (A.prod .nat) B (fun p => f₃ p.1 p.2) (dm Raw.n) κ₁ (fun _ => 0) (k + 1))
    (h₄ : Lin (A.prod .nat) B (fun p => f₄ p.1 p.2) (dm Raw.n) κ₁ (fun _ => 0) (k + 1)) :
    Lin (A.prod .nat) B (fun p => if p.2 < p.1.m then f₁ p.1 p.2 else if p.2 < p.1.m + 2 * p.1.n then
      f₂ p.1 (p.2 - p.1.m) else if p.2 < p.1.m + 3 * p.1.n then f₃ p.1 (p.2 - (p.1.m + 2 * p.1.n)) else
      f₄ p.1 (p.2 - (p.1.m + 3 * p.1.n))) (dm Raw.D) κ₁ (fun _ => 0) (k + 1) := by
  have hm' : ∀ {dom N}, Lin (A.prod .nat) .nat (fun p => p.1.m) dom κ₁ N (k + 1) := hE.up.lin.length
  have hmc : ∀ c : ℕ, Lin (A.prod .nat) .nat (fun p => p.1.m + c * p.1.n) (dm Raw.D) κ₁ (fun _ => 0) (k + 1) :=
    fun c => hm'.add ((Lin.natConst c).mul hn.up.lin (.const c) (bnd₁ bnd_n)) (bnd₁ bnd_m)
      ((Bnd.const c).mul (bnd₁ bnd_n))
  have hsub : ∀ c : ℕ, c ≤ 3 → Lin (A.prod .nat) .nat (fun p => p.2 - (p.1.m + c * p.1.n)) (dm Raw.D) κ₁
      (fun _ => 0) (k + 1) := fun c hc =>
    Lin.arg.tsub (hmc c) bnd_ix ((bnd₁ bnd_D).of_le fun p _ => by
      have : c * p.1.n ≤ 4 * p.1.n := Nat.mul_le_mul_right _ (by omega)
      unfold Raw.D; omega)
  have hcomp : ∀ {f : Raw → ℕ → Y} {n : Raw → ℕ} {i : Raw × ℕ → ℕ} {dom : Raw × ℕ → Prop},
      Lin (A.prod .nat) B (fun p => f p.1 p.2) (dm n) κ₁ (fun _ => 0) (k + 1) →
      Lin (A.prod .nat) .nat i dom κ₁ (fun _ => 0) (k + 1) → (∀ p, dom p → p.1.IsValid ∧ i p < n p.1) →
      Lin (A.prod .nat) B (fun p => f p.1 (i p)) dom κ₁ (fun _ => 0) (k + 1) := fun {f n i dom} hf hi h =>
    Lin.comp (F := fun p : Raw × ℕ => (p.1, i p)) hf ((Lin.id (A := A.prod .nat)).fst.pair hi) h 1
      (fun p _ => by change p.1.κ ≤ 1 * (p.1.κ + 1); omega) fun _ _ => Nat.zero_le _
  have hlt : ∀ c : ℕ, Lin (A.prod .nat) .bool (fun p => decide (p.2 < p.1.m + c * p.1.n)) (dm Raw.D) κ₁
      (fun _ => 0) (k + 1) := fun c => Lin.lt Lin.arg (hmc c)
  refine Lin.dite (p := fun p : Raw × ℕ => p.2 < p.1.m) (Lin.lt Lin.arg hm') (h₁.sub fun p hp => ⟨hp.1.1, hp.2⟩)
    (Lin.dite (p := fun p : Raw × ℕ => p.2 < p.1.m + 2 * p.1.n) ((hlt 2).sub fun _ h => h.1)
      (hcomp h₂ ((Lin.arg.tsub hm' bnd_ix (bnd₁ bnd_m)).sub fun _ h => h.1.1) fun p hp => ⟨hp.1.1.1, ?_⟩)
    (Lin.dite (p := fun p : Raw × ℕ => p.2 < p.1.m + 3 * p.1.n) ((hlt 3).sub fun _ h => h.1.1)
      (hcomp h₃ ((hsub 2 (by omega)).sub fun _ h => h.1.1.1) fun p hp => ⟨hp.1.1.1.1, ?_⟩)
      (hcomp h₄ ((hsub 3 (by omega)).sub fun _ h => h.1.1.1) fun p hp => ⟨hp.1.1.1.1, ?_⟩)))
  · have := hp.1.2; have := hp.2; omega
  · have := hp.1.2; have := hp.2; omega
  · have h1 := hp.2; have h2 := hp.1.1.1.2; unfold Raw.D at h2; omega

/-- What the rows contribute to the numbers `L(C)`. -/
theorem lin_val (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges) (hτ : Has A .nat Raw.τ)
    (hL : Has A Layout.nat.list Raw.νL) (hR : Has A Layout.nat.list Raw.νR)
    (hcw : Has A Layout.nat.list fun X => tab X.m X.cw) :
    Lin A Layout.nat.list (fun X => tab X.D X.val) Raw.IsValid Raw.κ Raw.sz 1 := by
  refine lin_tab (lin_D hn hE) (lin_kinds hn hE (f₁ := fun X r => X.τ * X.cw r) (f₂ := fun _ _ => 0) (f₃ := Raw.nuL)
    (f₄ := Raw.nuR) ?_ (Lin.natConst 0) ?_ ?_) D_le_sz
  · exact hτ.up.lin.mul (hcw.up.rd 0 Lin.arg fun _ h => h.2) (bnd₁ bnd_τ) bnd_cw
  · exact hL.up.lin.get 0 Lin.arg fun p hp => by rw [hp.1.lengths.2.2.1]; exact hp.2
  · exact hR.up.lin.get 0 Lin.arg fun p hp => by rw [hp.1.lengths.2.2.2]; exact hp.2

/-- The rows without signs. -/
theorem lin_absRow (hr : Has A (Layout.nat.prod .bool).list.list fun X => tab X.D X.row) :
    Lin (A.prod .nat) (Layout.nat.prod .bool).list (fun p => p.1.absRow p.2) (dm Raw.D) κ₁ (fun _ => 0) 2 :=
  absorb₀ (N := κ₁) (k := 1) (Lin.map' (l := fun p : Raw × ℕ => p.1.row p.2) (C := Layout.nat.prod .bool)
    (f := fun q => (q.2.1, false)) (hr.up.rd [] Lin.arg fun _ h => h.2)
    (Lin.arg.fst.pair (Lin.boolConst false)) 2 fun p hp => hp.1.length_row_le hp.2) 1 (fun _ _ => by omega) le_rfl

theorem bnd_csum {n D G : Raw → ℕ} {rows : Raw → ℕ → List (ℕ × Bool)} {g : Raw → ℕ → ℤ} (hD : Bnd Raw.IsValid Raw.κ D)
    (hG : Bnd Raw.IsValid Raw.κ G) (hb : ∀ X, X.IsValid → ∀ r < D X, (rows X r).length ≤ 2 * (X.κ + 1))
    (h : ∀ X, X.IsValid → ∀ r < D X, (g X r).natAbs ≤ G X) :
    Bnd (dm n) κ₁ fun p => (csum (D p.1) (rows p.1) (g p.1) p.2).natAbs :=
  (bnd₁ (hD.mul (((Bnd.const 2).mul (Bnd.self.add (.const 1))).mul hG))).of_le fun _p hp =>
    natAbs_csum_le _ _ _ (hb _ hp.1) (h _ hp.1)

theorem bnd_L : Bnd (dm fun X => 2 * X.n) κ₁ fun p => p.1.L p.2 :=
  bnd_csum (g := fun X r => (X.val r : ℤ)) bnd_D (bnd_pow 4 0) (fun _ h _ => h.length_absRow_le) fun _ h _ hr => by
    rw [Int.natAbs_natCast]; exact h.val_le hr

theorem map_tab {Y Z : Type*} (n : ℕ) (f : ℕ → Y) (g : Y → Z) : (tab n f).map g = tab n fun i => g (f i) :=
  List.map_map ..

/-- The absolute values of a table. -/
theorem lin_natAbs {n : Raw → ℕ} {f : Raw → ℕ → ℤ}
    (h : Lin A Layout.int.list (fun X => tab (n X) (f X)) Raw.IsValid Raw.κ Raw.sz (k + 1))
    (hN : ∀ X, n X ≤ 4 * (X.sz + 1)) (hb : Bnd (dm n) κ₁ fun p => (f p.1 p.2).natAbs) :
    Lin A Layout.nat.list (fun X => tab (n X) fun i => (f X i).natAbs) Raw.IsValid Raw.κ Raw.sz (k + 1) := by
  obtain ⟨K, hK⟩ := hb
  refine (h.map' (C := .nat) (f := fun p => p.2.natAbs) (Lin.arg.toNat ⟨K, fun p hp => ?_⟩) 4 fun X _ => ?_).congr (fun _ h => h)
    fun X _ => (map_tab _ _ _).symm
  · obtain ⟨i, hi, e⟩ := mem_tab.1 hp.2
    have := hK (p.1, i) ⟨hp.1, hi⟩
    change p.2.natAbs < _
    rw [← e]; exact this
  · rw [length_tab]; exact hN X

/-- The numbers `L(C)`. -/
theorem lin_L (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hr : Has A (Layout.nat.prod .bool).list.list fun X => tab X.D X.row)
    (hv : Has A Layout.nat.list fun X => tab X.D X.val) :
    Lin A Layout.nat.list (fun X => tab (2 * X.n) X.L) Raw.IsValid Raw.κ Raw.sz 3 := by
  have hG : ∀ X : Raw, X.IsValid → ∀ r < X.D, ((X.val r : ℕ) : ℤ).natAbs ≤ 2 ^ (4 * X.κ + 0) := fun X h r hr => by
    rw [Int.natAbs_natCast]; exact h.val_le hr
  refine lin_natAbs (Lin.csums (ℓ := Raw.κ) (k := 1) (g := fun X r => (X.val r : ℤ)) (lin_2n hn) (lin_D hn hE) (lin_absRow hr)
    ((hv.up.rd 0 Lin.arg fun _ h => h.2).ofNat ((bnd₁ (bnd_pow 4 0)).of_le fun p hp => hp.1.val_le hp.2)) 4
    (fun X _ => two_n_le_sz X) (fun X _ => D_le_sz X) (fun X h r hr => ?_) bnd_D (fun X h r hr => h.colAbs_lt hr)
    ((Bnd.const 2).mul bnd_n) (bnd_pow 4 0) hG) two_n_le_sz bnd_L
  have := h.length_absRow_le hr; omega

end SplitProgram

end MinCostFlowRandomizedNearLinear
