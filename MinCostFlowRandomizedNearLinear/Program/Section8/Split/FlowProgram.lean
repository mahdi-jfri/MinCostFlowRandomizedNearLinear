module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.BoxProgram
public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Result

/-!
# Programs for the rough flow and the low nodes (for Lemma 8.7)

`F` is the solution of the box problem by Lemma 7.1. The tables here are made after the box problem was
solved.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

variable {A : Layout Raw} {Y : Type} {B : Layout Y} {k : ℕ} {F : BoxInput → List ℤ}

/-! ### The rough flow and the excesses -/

theorem Raw.IsValid.G_le {X : Raw} (h : X.IsValid) (hF : Solves F) {r : ℕ} (hr : r < X.D) :
    (X.G F r).natAbs ≤ 2 ^ (74 * X.κ + 0) := by
  obtain ⟨H, S, hA⟩ := h.agrees
  calc (X.G F r).natAbs ≤ X.u r * 2 ^ (64 * X.κ) := hA.G_le hF hr
    _ ≤ 2 ^ (10 * X.κ) * 2 ^ (64 * X.κ) := Nat.mul_le_mul_right _ (h.u_le hr)
    _ = _ := by rw [← pow_add]; congr 1; ring

theorem bnd_G (hF : Solves F) : Bnd (dm Raw.D) κ₁ fun p => (p.1.G F p.2).natAbs :=
  (bnd₁ (bnd_pow 74 0)).of_le fun _ h => h.1.G_le hF h.2

/-- The rough flow. -/
theorem lin_G (hF : Solves F) (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (ha : Has A Layout.nat.list fun X => tab X.D X.aa) (hB : Has A Layout.int.list fun X => F X.box) :
    Lin A Layout.int.list (fun X => tab X.D (X.G F)) Raw.IsValid Raw.κ Raw.sz 1 := by
  have h1 : ∀ {N}, Lin (A.prod .nat) .nat (fun p => p.1.aa p.2) (dm Raw.D) κ₁ N 1 := ha.up.rd 0 Lin.arg fun _ h => h.2
  let dom : Raw × ℕ → Prop := fun p => dm Raw.D p ∧ ¬p.1.aa p.2 = 0
  have h2 : Lin (A.prod .nat) .int (fun p => (F p.1.box).getD p.2 0) dom κ₁ (fun _ => 0) 1 :=
    hB.up.lin.get 0 Lin.arg fun p hp => by
      obtain ⟨H, S, hA⟩ := hp.1.1.agrees
      rw [(hF _ hA.box_isValid).1]
      exact hp.1.2.trans_eq Agrees.box_rows_length.symm
  have hb : Bnd dom κ₁ fun p => ((F p.1.box).getD p.2 0).natAbs :=
    ((bnd_G hF).mono fun _ h => h.1).of_le fun p hp => by
      unfold Raw.G
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp.2)
  refine lin_tab (lin_D hn hE) ((Lin.dite (p := fun p : Raw × ℕ => p.1.aa p.2 = 0)
    (Lin.eq (F := fun p : Raw × ℕ => p.1.aa p.2) h1 (Lin.natConst 0)) (Lin.intConst 0)
    (Lin.imul ((h1.sub fun _ h => h.1).ofNat (bnd_aa.mono fun _ h => h.1)) h2
      ((bnd_aa.mono fun _ h => h.1).of_le fun _ _ => (Int.natAbs_natCast _).le) hb)).congr (fun _ h => h)
    fun p _ => ?_) D_le_sz
  unfold Raw.G
  by_cases h : p.1.aa p.2 = 0
  · rw [ite_eq_left h, h, Nat.cast_zero, zero_mul]
  · rw [ite_eq_right h]

theorem bnd_ex (hF : Solves F) : Bnd (dm fun X => 2 * X.n) κ₁ fun p => (p.1.ex F p.2).natAbs :=
  bnd_csum (g := fun X => X.G F) bnd_D (bnd_pow 74 0) (fun _ h _ => h.length_row_le) fun _ h _ => h.G_le hF

/-- The excesses. -/
theorem lin_ex (hF : Solves F) (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hr : Has A (Layout.nat.prod .bool).list.list fun X => tab X.D X.row)
    (hG : Has A Layout.int.list fun X => tab X.D (X.G F)) :
    Lin A Layout.int.list (fun X => tab (2 * X.n) (X.ex F)) Raw.IsValid Raw.κ Raw.sz 2 :=
  Lin.csums (ℓ := Raw.κ) (k := 0) (g := fun X => X.G F) (lin_2n hn) (lin_D hn hE) (hr.up.rd [] Lin.arg fun _ h => h.2)
    (hG.up.rd 0 Lin.arg fun _ h => h.2) 4
    (fun X _ => two_n_le_sz X) (fun X _ => D_le_sz X) (fun X h r hr => by have := h.length_row_le hr; omega) bnd_D
    (fun X h r hr => h.col_lt hr) ((Bnd.const 2).mul bnd_n) (bnd_pow 74 0) fun _ h _ => h.G_le hF

/-! ### The open arcs -/

/-- `2` to the power of a stored exponent. -/
theorem Lin.two_pow {Y : Type} {A : Layout Y} {dom : Y → Prop} {ℓ N e : Y → ℕ} (h : Lin A .nat e dom ℓ N (k + 1)) (K : ℕ)
    (hK : ∀ y, dom y → e y ≤ K * (ℓ y + 1)) : Lin A .nat (fun y => 2 ^ e y) dom ℓ N (k + 1) :=
  ((Lin.natConst 1).shiftLeft h (.const 1) ⟨K, hK⟩).congr (fun _ h => h) fun _ _ => (Nat.one_mul _).symm

/-- Whether an amount can grow. -/
theorem lin_isOpen {Y : Type} {A : Layout Y} {dom : Y → Prop} {X : Y → Raw} {g : Y → ℤ} {u : Y → ℕ} {N : Y → ℕ}
    (hκ : Has A .nat fun y => (X y).κ) (hg : Lin A .int g dom (fun y => (X y).κ) N 1)
    (hu : Lin A .nat u dom (fun y => (X y).κ) N 1) (hgb : Bnd dom (fun y => (X y).κ) fun y => (g y).natAbs)
    (hub : Bnd dom (fun y => (X y).κ) u) :
    Lin A .bool (fun y => (X y).isOpen (g y) (u y)) dom (fun y => (X y).κ) N 1 := by
  have h64 : Lin A .nat (fun y => 64 * (X y).κ) dom (fun y => (X y).κ) N 1 :=
    (Lin.natConst 64).mul hκ.lin (.const 64) .self
  have hb64 : Bnd dom (fun y => (X y).κ) fun y => 64 * (X y).κ := (Bnd.const 64).mul .self
  have h1 : Bnd dom (fun y => (X y).κ) fun y => u y * 2 ^ (64 * (X y).κ) := hub.mul (.pow 64 fun _ _ => by omega)
  have h2 : Bnd dom (fun y => (X y).κ) fun y => 2 ^ (64 * (X y).κ - 3) := .pow 64 fun _ _ => by omega
  have h3 : Lin A .nat (fun y => 2 ^ (64 * (X y).κ - 3)) dom (fun y => (X y).κ) N 1 :=
    (h64.tsub (Lin.natConst 3) hb64 (.const 3)).two_pow 64 fun _ _ => by omega
  exact (Lin.ilt ((hu.shiftLeft h64 hub ⟨64, fun _ _ => by omega⟩).ofNat h1) (hg.iadd (h3.ofNat h2) hgb
    (h2.of_le fun _ _ => (Int.natAbs_natCast _).le)) (h1.of_le fun _ _ => (Int.natAbs_natCast _).le)
    ((hgb.add h2).of_le fun y _ => (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_natCast]))).not

theorem mn_le (X : Raw) : X.m + 2 * X.n ≤ X.D := by unfold Raw.D; omega

/-- The two ends of an edge or a link. -/
theorem lin_linkEnds (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hpar : Has A Layout.nat.list fun X => tab (2 * X.n) X.par) :
    Lin (A.prod .nat) (Layout.nat.prod .nat) (fun p => p.1.ends p.2) (dm fun X => X.m + 2 * X.n) κ₁ (fun _ => 0) 1 := by
  have hm' : ∀ {dom N}, Lin (A.prod .nat) .nat (fun p => p.1.m) dom κ₁ N 1 := hE.up.lin.length
  have h1 : Lin (A.prod .nat) .nat (fun p => p.2 - p.1.m) (dm fun X => X.m + 2 * X.n) κ₁ (fun _ => 0) 1 :=
    (Lin.arg.tsub hm' bnd_ix (bnd₁ bnd_m)).sub fun p h => ⟨h.1, h.2.trans_le (mn_le _)⟩
  refine Lin.dite (p := fun p : Raw × ℕ => p.2 < p.1.m) (Lin.lt Lin.arg hm') (lin_ends hE fun _ h => h.2)
    ((h1.sub fun _ h => h.1).pair (hpar.up.rd 0 (h1.sub fun _ h => h.1) fun p hp => ?_))
  have h2 := hp.1.2; have h3 := hp.2
  change p.2 < p.1.m + 2 * p.1.n at h2
  omega

/-- The open directions of an edge or a link. -/
theorem lin_arcs (hF : Solves F) (hκ : Has A .nat Raw.κ)
    (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hpar : Has A Layout.nat.list fun X => tab (2 * X.n) X.par) (hu : Has A Layout.nat.list fun X => tab X.D X.u)
    (hG : Has A Layout.int.list fun X => tab X.D (X.G F)) :
    Lin (A.prod .nat) (Layout.nat.prod .nat).list (fun p => p.1.arcs F p.2) (dm fun X => X.m + 2 * X.n) κ₁
      (fun _ => 0) 1 := by
  have hd : ∀ p, dm (fun X => X.m + 2 * X.n) p → dm Raw.D p := fun p h => ⟨h.1, h.2.trans_le (mn_le _)⟩
  have hg : Lin (A.prod .nat) .int (fun p => p.1.G F p.2) (dm fun X => X.m + 2 * X.n) κ₁ (fun _ => 0) 1 :=
    hG.up.rd 0 Lin.arg fun p h => (hd p h).2
  have hu' : Lin (A.prod .nat) .nat (fun p => p.1.u p.2) (dm fun X => X.m + 2 * X.n) κ₁ (fun _ => 0) 1 :=
    hu.up.rd 0 Lin.arg fun p h => (hd p h).2
  have hgb := (bnd_G hF).mono hd
  have he := lin_linkEnds hE hpar
  refine Lin.append (((lin_isOpen (X := fun p : Raw × ℕ => p.1) hκ.up hg hu' hgb (bnd_u.mono hd)).ite
    ((Lin.singleton he).sub fun _ h => h.1) Lin.nil))
    (((lin_isOpen (X := fun p : Raw × ℕ => p.1) hκ.up (hg.neg hgb) hu' (hgb.of_le fun _ _ => (Int.natAbs_neg _).le)
      (bnd_u.mono hd)).ite ((Lin.singleton (he.snd.pair he.fst)).sub fun _ h => h.1) Lin.nil)) 2 fun p _ => ?_
  split_ifs <;> simp

theorem length_arcs_le (X : Raw) (r : ℕ) : (X.arcs F r).length ≤ 2 := by
  unfold Raw.arcs
  rw [List.length_append]
  split_ifs <;> simp

theorem Raw.IsValid.adj_lt {X : Raw} (h : X.IsValid) {a b : ℕ} (hb : b ∈ X.adj F a) : b < 2 * X.n := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.adj_lt hb

/-- The open arcs at every node. -/
theorem lin_adj (hF : Solves F) (hn : Has A .nat Raw.n) (hκ : Has A .nat Raw.κ)
    (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hpar : Has A Layout.nat.list fun X => tab (2 * X.n) X.par) (hu : Has A Layout.nat.list fun X => tab X.D X.u)
    (hG : Has A Layout.int.list fun X => tab X.D (X.G F)) :
    Lin A Layout.nat.list.list (fun X => tab (2 * X.n) (X.adj F)) Raw.IsValid Raw.κ Raw.sz 1 := by
  have h1 : Lin A .nat (fun X => X.m + 2 * X.n) Raw.IsValid Raw.κ Raw.sz 1 :=
    (lin_m hE).add (lin_2n hn) bnd_m ((Bnd.const 2).mul bnd_n)
  have hlen : ∀ X : Raw, (tab (X.m + 2 * X.n) (X.arcs F)).flatten.length ≤ (X.m + 2 * X.n) * 2 := fun X => by
    refine (length_flatten_le _ 2 fun a ha => ?_).trans (by rw [length_tab])
    obtain ⟨r, -, rfl⟩ := mem_tab.1 ha
    exact length_arcs_le _ _
  have h2 : Lin A (Layout.nat.prod .nat).list (fun X => (tab (X.m + 2 * X.n) (X.arcs F)).flatten) Raw.IsValid Raw.κ
      Raw.sz 1 :=
    (lin_tab h1 (lin_arcs hF hκ hE hpar hu hG) fun X => (mn_le X).trans (D_le_sz X)).flatten 9 fun X _ => by
      have := hlen X; have := sz_le X; rw [length_tab]; omega
  refine (h2.groups ((lin_2n hn).range 4 fun X _ => two_n_le_sz X) 8 (fun X _ => ?_) (fun X _ => ?_)
    (((bnd_m.add ((Bnd.const 2).mul bnd_n)).mul (.const 2)).of_le fun X _ => hlen X) ?_).congr (fun _ h => h) fun X _ => rfl
  · have := hlen X; have := sz_le X; omega
  · rw [List.length_range]; have := two_n_le_sz X; omega
  · refine (((Bnd.const 2).mul bnd_n).lift (p := Prod.fst) fun _ h => h.1).of_le fun q hq => ?_
    obtain ⟨l, hl, h3⟩ := List.mem_flatten.1 hq.2
    obtain ⟨r, hr, rfl⟩ := mem_tab.1 hl
    obtain ⟨H, S, hA⟩ := hq.1.agrees
    have h4 := hA.ends_lt hr
    rcases mem_arcs.1 (show (q.2.1, q.2.2) ∈ q.1.arcs F r from h3) with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h4
    · exact h4.1.le
    · exact h4.2.le

/-- The vertices with an open left spoke. -/
theorem lin_starts (hF : Solves F) (hn : Has A .nat Raw.n) (hκ : Has A .nat Raw.κ)
    (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hu : Has A Layout.nat.list fun X => tab X.D X.u) (hG : Has A Layout.int.list fun X => tab X.D (X.G F)) :
    Lin A Layout.nat.list (fun X => X.starts F) Raw.IsValid Raw.κ Raw.sz 1 := by
  let dom : Raw × ℕ → Prop := fun p => p.1.IsValid ∧ p.2 ∈ List.range p.1.n
  have hd : ∀ p, dom p → p.1.m + 2 * p.1.n + p.2 < p.1.D := fun p h => by
    have := List.mem_range.1 h.2; unfold Raw.D; omega
  have h2n : Bnd dom κ₁ fun p => 2 * p.1.n := (Bnd.const 2).mul (bnd_n.lift fun _ h => h.1)
  have hbm : Bnd dom κ₁ fun p => p.1.m := bnd_m.lift fun _ h => h.1
  have hi : Lin (A.prod .nat) .nat (fun p => p.1.m + 2 * p.1.n + p.2) dom κ₁ (fun _ => 0) 1 :=
    (Lin.add hE.up.lin.length ((Lin.natConst 2).mul hn.up.lin (.const 2) (bnd_n.lift fun _ h => h.1)) hbm h2n).add Lin.arg
      (hbm.add h2n) ((bnd_n.lift (p := Prod.fst) fun _ h => h.1).of_le fun p h => (List.mem_range.1 h.2).le)
  have h1 : Lin (A.prod .nat) .bool (fun p => p.1.isOpen (p.1.G F (p.1.m + 2 * p.1.n + p.2))
      (p.1.u (p.1.m + 2 * p.1.n + p.2))) dom κ₁ (fun _ => 0) 1 :=
    lin_isOpen (X := fun p : Raw × ℕ => p.1) hκ.up (hG.up.rd 0 hi hd) (hu.up.rd 0 hi hd)
      ((bnd_pow 74 0).lift (p := Prod.fst) (fun _ h => h.1) |>.of_le fun p h => h.1.G_le hF (hd p h))
      ((bnd_pow 10 0).lift (p := Prod.fst) (fun _ h => h.1) |>.of_le fun p h => h.1.u_le (hd p h))
  exact (hn.lin.range 1 fun X _ => by have := sz_le X; omega).filter h1 1 fun X _ => by
    rw [List.length_range]; have := sz_le X; omega

/-- **The search.** -/
theorem lin_low (hn : Has A .nat Raw.n) (hadj : Has A Layout.nat.list.list fun X => tab (2 * X.n) (X.adj F))
    (hst : Has A Layout.nat.list fun X => X.starts F) :
    Lin A Layout.bool.list (fun X => tab (2 * X.n) (X.low F)) Raw.IsValid Raw.κ Raw.sz 1 := by
  have hsl : ∀ X : Raw, ∀ c ∈ X.starts F, c < X.n := fun X c hc => List.mem_range.1 (List.mem_filter.1 hc).1
  refine Lin.searched (ℓ := Raw.κ) (lin_2n hn) hadj.lin hst.lin 8 (fun X _ => ?_) (fun X _ => ?_) (fun X _ => ?_)
    ((Bnd.const 2).mul bnd_n) (fun X h c _ d hd => h.adj_lt hd) fun X _ c hc => by have := hsl X c hc; omega
  · have := two_n_le_sz X; omega
  · have h1 := sum_length_bucket_le (tab (X.m + 2 * X.n) (X.arcs F)).flatten (List.nodup_range (n := 2 * X.n))
    have h2 : (tab (X.m + 2 * X.n) (X.arcs F)).flatten.length ≤ (X.m + 2 * X.n) * 2 := by
      refine (length_flatten_le _ 2 fun a ha => ?_).trans (by rw [length_tab])
      obtain ⟨r, -, rfl⟩ := mem_tab.1 ha
      exact length_arcs_le _ _
    have h3 := sz_le X
    refine (h1.trans h2).trans ?_
    omega
  · have h1 : (X.starts F).length ≤ X.n := (List.length_filter_le _ _).trans List.length_range.le
    have h3 := sz_le X; omega

end SplitProgram

end MinCostFlowRandomizedNearLinear
