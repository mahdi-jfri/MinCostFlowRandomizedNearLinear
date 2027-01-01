module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.FlowProgram

/-!
# Programs for the repair (for Lemma 8.7)

The numbers `d_T(v)`, the greedy amounts, and the output, each with its time budget.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

variable {A : Layout Raw} {Y : Type} {B : Layout Y} {k : ℕ} {F : BoxInput → List ℤ}

/-! ### The greedy amounts -/

theorem Raw.IsValid.top_lt {X : Raw} (h : X.IsValid) {v : ℕ} (hv : v < X.n) : X.top v < 2 * X.n :=
  h.path_lt hv (Agrees.top_mem v)

theorem Raw.IsValid.length_drow_le {X : Raw} (h : X.IsValid) (e : ℕ) : (X.drow e).length ≤ 2 * (X.κ + 1) := by
  have := h.κ_ge
  unfold Raw.drow
  split_ifs <;> simp

theorem Raw.IsValid.drow_lt {X : Raw} (h : X.IsValid) {e : ℕ} (he : e < X.m) : ∀ a ∈ X.drow e, a.1 < X.n := by
  have h1 := h.src_lt he
  unfold Raw.drow
  split_ifs
  · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl)
    exacts [h1.1, h1.2]

theorem Raw.IsValid.cw_abs {X : Raw} (h : X.IsValid) {e : ℕ} (he : e < X.m) :
    ((X.cw e : ℕ) : ℤ).natAbs ≤ 2 ^ (1 * X.κ + 0) := by
  rw [Int.natAbs_natCast, one_mul]; exact (h.cw_le he).1

theorem bnd_dT : Bnd (dm Raw.n) κ₁ fun p => p.1.dT p.2 :=
  bnd_csum (g := fun X e => (X.cw e : ℤ)) bnd_m (bnd_pow 1 0) (fun _ h e _ => h.length_drow_le e) fun _ h _ => h.cw_abs

/-- The numbers `d_T(v)`. -/
theorem lin_dT (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hT : Has A Layout.nat.list fun X => tab X.n X.top) (hcw : Has A Layout.nat.list fun X => tab X.m X.cw) :
    Lin A Layout.nat.list (fun X => tab X.n X.dT) Raw.IsValid Raw.κ Raw.sz 2 := by
  have hs := lin_ends (k := 1) hE (N := fun _ => 0) (dom := dm Raw.m) fun p hp => hp.2
  have h1 : Lin (A.prod .nat) (Layout.nat.prod .bool).list (fun p => p.1.drow p.2) (dm Raw.m) κ₁ (fun _ => 0) 1 := by
    refine Lin.dite (p := fun p : Raw × ℕ => p.1.top (p.1.src p.2) = p.1.top (p.1.tgt p.2))
      (Lin.eq (F := fun p : Raw × ℕ => p.1.top (p.1.src p.2)) (G := fun p : Raw × ℕ => p.1.top (p.1.tgt p.2))
        (hT.up.rd 0 hs.fst fun p hp => (hp.1.src_lt hp.2).1) (hT.up.rd 0 hs.snd fun p hp => (hp.1.src_lt hp.2).2))
      Lin.nil (Lin.sub ?_ fun _ h => h.1)
    exact (Lin.singleton (hs.fst.pair (Lin.boolConst false))).append (Lin.singleton (hs.snd.pair (Lin.boolConst false))) 2
      fun _ _ => by simp
  have hN : ∀ X : Raw, X.n ≤ 4 * (X.sz + 1) := fun X => by have := sz_le X; omega
  have hM : ∀ X : Raw, X.m ≤ 4 * (X.sz + 1) := fun X => by have := sz_le X; omega
  exact lin_natAbs (Lin.csums (ℓ := Raw.κ) (k := 0) (g := fun X e => (X.cw e : ℤ)) hn.lin (lin_m hE) h1
    ((hcw.up.rd 0 Lin.arg fun _ h => h.2).ofNat bnd_cw) 4 (fun X _ => hN X) (fun X _ => hM X)
    (fun X h r _ => by have := h.length_drow_le r; omega) bnd_m (fun X h r hr => h.drow_lt hr) bnd_n (bnd_pow 1 0)
    fun _ h _ => h.cw_abs) hN bnd_dT

theorem Raw.IsValid.bb_le {X : Raw} (h : X.IsValid) {v : ℕ} (hv : v < X.n) : X.bb v ≤ 2 ^ (75 * X.κ + 0) := by
  obtain ⟨H, S, hA⟩ := h.agrees
  have h1 := h.nu_le hv
  have h2 : X.dT v ≤ 2 ^ X.κ := by
    have h3 := hA.dT_eq ⟨v, hv⟩
    have h4 := (SplitData.dT_le hA.hS ⟨v, hv⟩).trans (SplitData.ν_le hA.hH hA.hS ⟨v, hv⟩)
    rw [← h3, ← hA.κ_eq] at h4; exact h4
  have h5 : X.τ * X.dT v ≤ 2 ^ (4 * X.κ) :=
    (Nat.mul_le_mul h.τ_le h2).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  have h6 : 2 ^ X.κ ≤ 2 ^ (4 * X.κ) := Nat.pow_le_pow_right two_pos (by omega)
  calc X.bb v ≤ 2 ^ (4 * X.κ + 1) * 2 ^ (64 * X.κ) :=
        Nat.mul_le_mul (by rw [pow_succ]; omega) (Nat.pow_le_pow_right two_pos (by omega))
    _ = 2 ^ (4 * X.κ + 1 + 64 * X.κ) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by have := h.κ_ge; omega)

theorem bnd_bb : Bnd (dm Raw.n) κ₁ fun p => p.1.bb p.2 := (bnd₁ (bnd_pow 75 0)).of_le fun _ h => h.1.bb_le h.2

theorem lin_nu (hL : Has A Layout.nat.list Raw.νL) (hR : Has A Layout.nat.list Raw.νR) {N : Raw × ℕ → ℕ} :
    Lin (A.prod .nat) .nat (fun p => p.1.nuL p.2) (dm Raw.n) κ₁ N k ∧
      Lin (A.prod .nat) .nat (fun p => p.1.nuR p.2) (dm Raw.n) κ₁ N k :=
  ⟨hL.up.lin.get 0 Lin.arg fun p hp => by rw [hp.1.lengths.2.2.1]; exact hp.2,
    hR.up.lin.get 0 Lin.arg fun p hp => by rw [hp.1.lengths.2.2.2]; exact hp.2⟩

/-- The bounds for the greedy amounts. -/
theorem lin_bb (hκ : Has A .nat Raw.κ) (hτ : Has A .nat Raw.τ)
    (hL : Has A Layout.nat.list Raw.νL) (hR : Has A Layout.nat.list Raw.νR)
    (hd : Has A Layout.nat.list fun X => tab X.n X.dT) :
    Lin (A.prod .nat) .nat (fun p => p.1.bb p.2) (dm Raw.n) κ₁ (fun _ => 0) 1 := by
  have h1 := lin_nu (k := 1) hL hR (N := fun _ => 0)
  have hbL : Bnd (dm Raw.n) κ₁ fun p => p.1.nuL p.2 := bnd_nu.of_le fun _ _ => Nat.le_add_right _ _
  have hbR : Bnd (dm Raw.n) κ₁ fun p => p.1.nuR p.2 := bnd_nu.of_le fun _ _ => Nat.le_add_left _ _
  have hb2 : Bnd (dm Raw.n) κ₁ fun p => p.1.τ * p.1.dT p.2 := (bnd₁ bnd_τ).mul bnd_dT
  exact Lin.shiftLeft ((hτ.up.lin.mul (hd.up.rd 0 Lin.arg fun _ h => h.2) (bnd₁ bnd_τ) bnd_dT).add
    (h1.1.add h1.2 hbL hbR) hb2 bnd_nu) ((lin_64 hκ).tsub (Lin.natConst 7) bnd_64 (.const 7)) (hb2.add bnd_nu)
    ⟨64, fun p _ => by change 64 * p.1.κ - 7 ≤ 64 * (p.1.κ + 1); omega⟩

/-- **The greedy amounts.** -/
theorem lin_t (hF : Solves F) (hn : Has A .nat Raw.n) (hκ : Has A .nat Raw.κ) (hτ : Has A .nat Raw.τ)
    (hL : Has A Layout.nat.list Raw.νL) (hR : Has A Layout.nat.list Raw.νR)
    (hT : Has A Layout.nat.list fun X => tab X.n X.top) (hd : Has A Layout.nat.list fun X => tab X.n X.dT)
    (hx : Has A Layout.int.list fun X => tab (2 * X.n) (X.ex F)) :
    Lin A Layout.int.list (fun X => tab X.n (X.t F)) Raw.IsValid Raw.κ Raw.sz 1 := by
  obtain ⟨K, hK⟩ := bnd_ex hF
  have hb : Bnd (dm Raw.n) κ₁ fun p => (p.1.ex F (p.1.top p.2)).natAbs :=
    ⟨K, fun p h => hK (p.1, p.1.top p.2) ⟨h.1, h.1.top_lt h.2⟩⟩
  have hY : Bnd Raw.IsValid Raw.κ fun X => 2 ^ (K * (X.κ + 1)) := .pow K fun _ _ => le_rfl
  have htop : Lin (A.prod .nat) .nat (fun p => p.1.top p.2) (dm Raw.n) κ₁ (fun _ => 0) 1 :=
    hT.up.rd 0 Lin.arg fun _ h => h.2
  exact Lin.greedied (ℓ := Raw.κ) (x := fun X c => -X.ex F c) hn.lin htop (lin_bb hκ hτ hL hR hd)
    ((hx.up.rd 0 htop fun p h => h.1.top_lt h.2).neg hb) 1 (fun X _ => by have := sz_le X; omega) bnd_n (bnd_pow 75 0) hY
    (fun X h v hv => h.bb_le hv) fun X h v hv => by
      rw [Int.natAbs_neg]; exact (hK (X, X.top v) ⟨h, h.top_lt hv⟩).le

theorem Raw.IsValid.t_le {X : Raw} (h : X.IsValid) {v : ℕ} (hv : v < X.n) : (X.t F v).natAbs ≤ 2 ^ (75 * X.κ + 0) :=
  (greedy_le hv).trans (h.bb_le hv)

theorem bnd_t : Bnd (dm Raw.n) κ₁ fun p => (p.1.t F p.2).natAbs := (bnd₁ (bnd_pow 75 0)).of_le fun _ h => h.1.t_le h.2

theorem Raw.IsValid.length_leaf_le {X : Raw} (h : X.IsValid) (v : ℕ) :
    ((X.path v).map fun c => (c, false)).length ≤ 2 * (X.κ + 1) := by
  rw [List.length_map]; have := h.length_path_le v; omega

theorem bnd_ts : Bnd (dm fun X => 2 * X.n) κ₁ fun p => (p.1.ts F p.2).natAbs :=
  bnd_csum (g := fun X => X.t F) (rows := fun X v => (X.path v).map fun c => (c, false)) bnd_n (bnd_pow 75 0)
    (fun _ h v _ => h.length_leaf_le v) fun _ h _ => h.t_le

/-- What the vertices of the nodes send. -/
theorem lin_ts (hn : Has A .nat Raw.n) (hP : Has A Layout.nat.list.list fun X => tab X.n X.path)
    (ht : Has A Layout.int.list fun X => tab X.n (X.t F)) :
    Lin A Layout.int.list (fun X => tab (2 * X.n) (X.ts F)) Raw.IsValid Raw.κ Raw.sz 3 := by
  have h1 : Lin (A.prod .nat) (Layout.nat.prod .bool).list (fun p => (p.1.path p.2).map fun c => (c, false)) (dm Raw.n) κ₁
      (fun _ => 0) 2 :=
    absorb₀ (N := κ₁) (k := 1) (Lin.map' (l := fun p : Raw × ℕ => p.1.path p.2) (C := Layout.nat.prod .bool)
      (f := fun q => (q.2, false)) (hP.up.rd [] Lin.arg fun _ h => h.2)
      (Lin.arg.pair (Lin.boolConst false)) 1 fun p hp => by
        have := hp.1.length_path_le p.2; change _ ≤ 1 * (p.1.κ + 1); omega) 1 (fun _ _ => by omega) le_rfl
  exact Lin.csums (ℓ := Raw.κ) (k := 1) (g := fun X => X.t F) (rows := fun X v => (X.path v).map fun c => (c, false))
    (lin_2n hn) hn.lin h1 (ht.up.rd 0 Lin.arg fun _ h => h.2) 4 (fun X _ => two_n_le_sz X)
    (fun X _ => by have := sz_le X; omega) (fun X h r _ => by have := h.length_leaf_le r; omega) bnd_n
    (fun X h v hv a ha => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      exact h.path_lt hv hc) ((Bnd.const 2).mul bnd_n) (bnd_pow 75 0) fun _ h _ => h.t_le

/-! ### The output -/

/-- Row `m + c n + v` for a small `c`. -/
theorem lin_shift (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges) {n : Raw → ℕ}
    (c : ℕ) (h : ∀ p, dm n p → p.1.m + c * p.1.n + p.2 < p.1.D) :
    Lin (A.prod .nat) .nat (fun p => p.1.m + c * p.1.n + p.2) (dm n) κ₁ (fun _ => 0) 1 := by
  have h1 : Bnd (dm n) κ₁ fun p => c * p.1.n := (Bnd.const c).mul (bnd₁ bnd_n)
  exact (Lin.add hE.up.lin.length ((Lin.natConst c).mul hn.up.lin (.const c) (bnd₁ bnd_n)) (bnd₁ bnd_m) h1).add Lin.arg
    ((bnd₁ bnd_m).add h1) ((bnd₁ bnd_D).of_le fun p hp => by have := h p hp; omega)

/-- The links of the output. -/
theorem lin_outLinks (hF : Solves F) (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hpar : Has A Layout.nat.list fun X => tab (2 * X.n) X.par)
    (hG : Has A Layout.int.list fun X => tab X.D (X.G F))
    (hx : Has A Layout.int.list fun X => tab (2 * X.n) (X.ex F))
    (hts : Has A Layout.int.list fun X => tab (2 * X.n) (X.ts F)) :
    Lin A (Layout.nat.prod (Layout.nat.prod .int)).list (fun X => X.outLinks F) Raw.IsValid Raw.κ Raw.sz 1 := by
  have h0 : ∀ p, dm (fun X => 2 * X.n) p → p.1.m + 0 * p.1.n + p.2 < p.1.D := fun p h => by
    have := h.2; unfold Raw.D; dsimp only at this; omega
  have hg : Lin (A.prod .nat) .int (fun p => p.1.G F (p.1.m + 0 * p.1.n + p.2)) (dm fun X => 2 * X.n) κ₁ (fun _ => 0) 1 :=
    hG.up.rd 0 (lin_shift hn hE 0 h0) h0
  have hgb : Bnd (dm fun X => 2 * X.n) κ₁ fun p => (p.1.G F (p.1.m + 0 * p.1.n + p.2)).natAbs :=
    (bnd₁ (bnd_pow 74 0)).of_le fun p h => h.1.G_le hF (h0 p h)
  have h1 : Lin (A.prod .nat) .int (fun p => p.1.linkAmount F p.2) (dm fun X => 2 * X.n) κ₁ (fun _ => 0) 1 :=
    (hg.isub ((hx.up.rd 0 Lin.arg fun _ h => h.2).iadd (hts.up.rd 0 Lin.arg fun _ h => h.2) (bnd_ex hF) bnd_ts) hgb
      (((bnd_ex hF).add bnd_ts).of_le fun _ _ => Int.natAbs_add_le _ _)).congr (fun _ h => h) fun p _ => by
        unfold Raw.linkAmount; rw [zero_mul, add_zero]
  have hp : Lin (A.prod .nat) .nat (fun p => p.1.par p.2) (dm fun X => 2 * X.n) κ₁ (fun _ => 0) 1 :=
    hpar.up.rd 0 Lin.arg fun _ h => h.2
  have h2 : Lin (A.prod .nat) (Layout.nat.prod (Layout.nat.prod .int)).option (fun p => if p.1.par p.2 = p.2 then none else
      some (p.2, p.1.par p.2, p.1.linkAmount F p.2)) (dm fun X => 2 * X.n) κ₁ (fun _ => 0) 1 :=
    Lin.dite (p := fun p : Raw × ℕ => p.1.par p.2 = p.2) (Lin.eq (F := fun p : Raw × ℕ => p.1.par p.2) hp Lin.arg)
      Lin.none (Lin.some ((Lin.arg.pair (hp.pair h1)).sub fun _ h => h.1))
  exact Lin.filterMap' (ℓ := Raw.κ) (f := fun p : Raw × ℕ => if p.1.par p.2 = p.2 then none else
    some (p.2, p.1.par p.2, p.1.linkAmount F p.2)) ((lin_2n hn).range 4 fun X _ => two_n_le_sz X)
    (h2.sub fun p h => ⟨h.1, List.mem_range.1 h.2⟩) 4 fun X _ => by rw [List.length_range]; exact two_n_le_sz X

/-- The spokes of the output. -/
theorem lin_spokes (hF : Solves F) (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hL : Has A Layout.nat.list Raw.νL) (hR : Has A Layout.nat.list Raw.νR)
    (hG : Has A Layout.int.list fun X => tab X.D (X.G F)) (ht : Has A Layout.int.list fun X => tab X.n (X.t F)) :
    Lin A (Layout.int.list.prod Layout.int.list) (fun X => (tab X.n (X.leftAmount F), tab X.n (X.rightAmount F)))
      Raw.IsValid Raw.κ Raw.sz 1 := by
  have h0 : ∀ c ≤ 3, ∀ p, dm Raw.n p → p.1.m + c * p.1.n + p.2 < p.1.D := fun c hc p h => by
    have := h.2; have : c * p.1.n ≤ 3 * p.1.n := Nat.mul_le_mul_right _ hc
    unfold Raw.D; omega
  have hg : ∀ c ≤ 3, Lin (A.prod .nat) .int (fun p => p.1.G F (p.1.m + c * p.1.n + p.2)) (dm Raw.n) κ₁ (fun _ => 0) 1 :=
    fun c hc => hG.up.rd 0 (lin_shift hn hE c (h0 c hc)) (h0 c hc)
  have hgb : ∀ c ≤ 3, Bnd (dm Raw.n) κ₁ fun p => (p.1.G F (p.1.m + c * p.1.n + p.2)).natAbs := fun c hc =>
    (bnd₁ (bnd_pow 74 0)).of_le fun p h => h.1.G_le hF (h0 c hc p h)
  have h1 := lin_nu (k := 1) hL hR (N := fun _ => 0)
  have ht' : Lin (A.prod .nat) .int (fun p => p.1.t F p.2) (dm Raw.n) κ₁ (fun _ => 0) 1 :=
    ht.up.rd 0 Lin.arg fun _ h => h.2
  have h2 : Lin (A.prod .nat) .int (fun p => if p.1.nuL p.2 < p.1.nuR p.2 then 0 else p.1.t F p.2) (dm Raw.n) κ₁
      (fun _ => 0) 1 := Lin.dite (p := fun p : Raw × ℕ => p.1.nuL p.2 < p.1.nuR p.2) (Lin.lt h1.1 h1.2) (Lin.intConst 0)
    (ht'.sub fun _ h => h.1)
  have h3 : Lin (A.prod .nat) .int (fun p => if p.1.nuL p.2 < p.1.nuR p.2 then p.1.t F p.2 else 0) (dm Raw.n) κ₁
      (fun _ => 0) 1 := Lin.dite (p := fun p : Raw × ℕ => p.1.nuL p.2 < p.1.nuR p.2) (Lin.lt h1.1 h1.2)
    (ht'.sub fun _ h => h.1) (Lin.intConst 0)
  have hb2 : Bnd (dm Raw.n) κ₁ fun p => (if p.1.nuL p.2 < p.1.nuR p.2 then 0 else p.1.t F p.2).natAbs :=
    (bnd_t (F := F)).of_le fun p _ => by split_ifs <;> simp
  have hb3 : Bnd (dm Raw.n) κ₁ fun p => (if p.1.nuL p.2 < p.1.nuR p.2 then p.1.t F p.2 else 0).natAbs :=
    (bnd_t (F := F)).of_le fun p _ => by split_ifs <;> simp
  have hN : ∀ X : Raw, X.n ≤ 4 * (X.sz + 1) := fun X => by have := sz_le X; omega
  exact (lin_tab hn.lin ((hg 2 (by omega)).isub h2 (hgb 2 (by omega)) hb2) hN).pair
    (lin_tab hn.lin (h3.isub (hg 3 le_rfl) hb3 (hgb 3 le_rfl)) hN)

/-- How the output is stored. -/
abbrev outLayout : Layout (List ℤ × List (ℕ × ℕ × ℤ) × List ℤ × List ℤ × List Bool) :=
  Layout.int.list.prod ((Layout.nat.prod (Layout.nat.prod .int)).list.prod (Layout.int.list.prod
    (Layout.int.list.prod Layout.bool.list)))

/-- The output. -/
theorem lin_output (hF : Solves F) (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hL : Has A Layout.nat.list Raw.νL) (hR : Has A Layout.nat.list Raw.νR)
    (hpar : Has A Layout.nat.list fun X => tab (2 * X.n) X.par)
    (hG : Has A Layout.int.list fun X => tab X.D (X.G F))
    (hx : Has A Layout.int.list fun X => tab (2 * X.n) (X.ex F))
    (hl : Has A Layout.bool.list fun X => tab (2 * X.n) (X.low F))
    (ht : Has A Layout.int.list fun X => tab X.n (X.t F))
    (hts : Has A Layout.int.list fun X => tab (2 * X.n) (X.ts F)) :
    Lin A outLayout (fun X => X.output F) Raw.IsValid Raw.κ Raw.sz 1 := by
  have h1 : Lin A Layout.int.list (fun X => tab X.m (X.G F)) Raw.IsValid Raw.κ Raw.sz 1 :=
    lin_tab (lin_m hE) (hG.up.rd 0 Lin.arg fun p h => by have := h.2; unfold Raw.D; omega) fun X => by
      have := sz_le X; omega
  have h2 := lin_spokes hF hn hE hL hR hG ht
  exact h1.pair ((lin_outLinks hF hn hE hpar hG hx hts).pair (h2.fst.pair (h2.snd.pair hl.lin)))

end SplitProgram

end MinCostFlowRandomizedNearLinear
