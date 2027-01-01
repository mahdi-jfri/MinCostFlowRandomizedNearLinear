module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Nodes
public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Box

/-!
# Programs for the rows of the split network (for Lemma 8.7)

The rows of the incidence matrix, the numbers `L(C)`, the capacities, and the box problem, each with its
time budget.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

/-- The entries below `n` of a table. -/
abbrev dm (n : Raw → ℕ) : Raw × ℕ → Prop := fun p => p.1.IsValid ∧ p.2 < n p.1

/-- The parameter `κ` of an entry of a table. -/
abbrev κ₁ : Raw × ℕ → ℕ := fun p => p.1.κ

variable {A : Layout Raw} {Y : Type} {B : Layout Y} {k : ℕ}

/-- A table whose entries have small budgets. -/
theorem lin_tab {n : Raw → ℕ} {f : Raw → ℕ → Y} (hn : Lin A .nat n Raw.IsValid Raw.κ Raw.sz k)
    (hf : Lin (A.prod .nat) B (fun p => f p.1 p.2) (dm n) κ₁ (fun _ => 0) k)
    (hN : ∀ X, n X ≤ 4 * (X.sz + 1)) : Lin A B.list (fun X => tab (n X) (f X)) Raw.IsValid Raw.κ Raw.sz k :=
  Lin.table' (ℓ := Raw.κ) hn hf 4 fun X _ => hN X

theorem bnd₁ {n : Raw → ℕ} {f : Raw → ℕ} (h : Bnd Raw.IsValid Raw.κ f) : Bnd (dm n) κ₁ fun p => f p.1 :=
  h.lift fun _ h => h.1

/-- A bound for the absolute value of a sum of a column. -/
theorem natAbs_csum_le {D : ℕ} {rows : ℕ → List (ℕ × Bool)} {g : ℕ → ℤ} (c b G : ℕ)
    (hb : ∀ r < D, (rows r).length ≤ b) (hG : ∀ r < D, (g r).natAbs ≤ G) :
    (csum D rows g c).natAbs ≤ D * (b * G) := by
  have habs : ∀ (l : List ℤ) (G : ℕ), (∀ a ∈ l, a.natAbs ≤ G) → l.sum.natAbs ≤ l.length * G := fun l G h => by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons, List.length_cons, Nat.add_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
      have h3 := Int.natAbs_add_le a l.sum
      omega
  unfold csum
  refine (habs _ (b * G) fun a ha => ?_).trans (by rw [List.length_map, List.length_range])
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
  have hr := List.mem_range.1 hr
  refine (habs _ G fun a ha => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
    rw [natAbs_signed]; exact hG r hr
  · rw [List.length_map]; exact (List.length_filter_le _ _).trans (hb r hr)

/-- A budget `O(ℓ)` counts as one more factor. -/
theorem absorb₀ {Y Z : Type*} {A : Layout Y} {B : Layout Z} {F : Y → Z} {dom : Y → Prop} {ℓ N : Y → ℕ} {k k' : ℕ}
    (h : Lin A B F dom ℓ N k) (K : ℕ) (hN : ∀ y, dom y → N y ≤ K * (ℓ y + 1)) (hk : k + 1 ≤ k') :
    Lin A B F dom ℓ (fun _ => 0) k' :=
  (h.absorb (N' := fun _ => 0) K hN).small hk

/-! ### The number of rows -/

theorem sz_le (X : Raw) : X.n ≤ X.sz ∧ X.m ≤ X.sz := by unfold Raw.sz; omega

theorem D_le_sz (X : Raw) : X.D ≤ 4 * (X.sz + 1) := by unfold Raw.D Raw.sz; omega

theorem two_n_le_sz (X : Raw) : 2 * X.n ≤ 4 * (X.sz + 1) := by unfold Raw.sz; omega

theorem bnd_D : Bnd Raw.IsValid Raw.κ Raw.D := bnd_of 1 fun X h => by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.D_le.trans (Nat.pow_le_pow_right two_pos (by omega))

theorem bnd_m : Bnd Raw.IsValid Raw.κ Raw.m := bnd_D.of_le fun X _ => by unfold Raw.D; omega

theorem bnd_ix : Bnd (dm Raw.D) κ₁ fun p => p.2 := (bnd₁ bnd_D).of_le fun _ h => h.2.le

theorem lin_m (hE : Has A (Layout.nat.prod .nat).list Raw.edges) {N : Raw → ℕ} :
    Lin A .nat Raw.m Raw.IsValid Raw.κ N k := hE.lin.length

theorem lin_D (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges) {N : Raw → ℕ} :
    Lin A .nat Raw.D Raw.IsValid Raw.κ N (k + 1) :=
  (lin_m hE).add ((Lin.natConst 4).mul hn.lin (.const 4) bnd_n) bnd_m ((Bnd.const 4).mul bnd_n)

/-! ### The rows -/

/-- `diff` for lists of length `O(ℓ)`. -/
theorem lin_diff {Y : Type} {A : Layout Y} {dom : Y → Prop} {ℓ : Y → ℕ} {l l' : Y → List ℕ} (neg : Bool)
    (hl : Lin A Layout.nat.list l dom ℓ (fun _ => 0) 1) (hl' : Lin A Layout.nat.list l' dom ℓ (fun _ => 0) 1)
    (hlen : ∀ y, dom y → (l y).length ≤ ℓ y) (hlen' : ∀ y, dom y → (l' y).length ≤ ℓ y) :
    Lin A (Layout.nat.prod .bool).list (fun y => Raw.diff (l y) (l' y) neg) dom ℓ (fun _ => 0) 3 := by
  have h1 : Lin (A.prod .nat) .bool
      (fun p => decide (((l' p.1).filter fun c' => decide (c' = p.2)).length = 0))
      (fun p => dom p.1 ∧ p.2 ∈ l p.1) (fun p => ℓ p.1) (fun _ => 0) 2 := by
    refine Lin.eq (Lin.length (B := .nat) ?_) (Lin.natConst 0)
    refine Lin.absorb (N := fun p => ℓ p.1) (Lin.filter (f := fun q : (Y × ℕ) × ℕ => decide (q.2 = q.1.2))
      ((hl'.lift₀ fun _ h => h.1).small le_rfl) (Lin.arg.eq Has.arg.up.lin) 1 fun p hp => ?_) 1 fun _ _ => by omega
    have := hlen' p.1 hp.1; omega
  have h2 := Lin.filter (N := ℓ) (hl.small (by omega)) h1 1 fun y hy => by have := hlen y hy; omega
  refine Lin.absorb (N := ℓ) (h2.map' (C := Layout.nat.prod .bool) (f := fun q => (q.2, neg))
    (Lin.arg.pair (Lin.boolConst neg)) 1 fun y hy => ?_) 1 fun _ _ => by omega
  exact (List.length_filter_le _ _).trans (by have := hlen y hy; omega)

theorem Raw.IsValid.src_lt {X : Raw} (h : X.IsValid) {e : ℕ} (he : e < X.m) : X.src e < X.n ∧ X.tgt e < X.n := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact ⟨hA.src_lt he, hA.tgt_lt he⟩

theorem lin_ends (hE : Has A (Layout.nat.prod .nat).list Raw.edges) {dom : Raw × ℕ → Prop} {N : Raw × ℕ → ℕ}
    (h : ∀ p, dom p → p.2 < p.1.m) :
    Lin (A.prod .nat) (Layout.nat.prod .nat) (fun p => (p.1.src p.2, p.1.tgt p.2)) dom κ₁ N k :=
  hE.up.lin.get (0, 0) Lin.arg h

/-- The rows of the incidence matrix. -/
theorem lin_rows (hn : Has A .nat Raw.n) (hE : Has A (Layout.nat.prod .nat).list Raw.edges)
    (hP : Has A Layout.nat.list.list fun X => tab X.n X.path) :
    Lin A (Layout.nat.prod .bool).list.list (fun X => tab X.D X.row) Raw.IsValid Raw.κ Raw.sz 4 := by
  have hn' : ∀ {dom N}, Lin (A.prod .nat) .nat (fun p => p.1.n) dom κ₁ N 1 := hn.up.lin
  have hm' : ∀ {dom N}, Lin (A.prod .nat) .nat (fun p => p.1.m) dom κ₁ N 1 := hE.up.lin.length
  have hpath : ∀ {dom : Raw × ℕ → Prop} {i : Raw × ℕ → ℕ}, Lin (A.prod .nat) .nat i dom κ₁ (fun _ => 0) 1 →
      (∀ p, dom p → i p < p.1.n) →
      Lin (A.prod .nat) Layout.nat.list (fun p => p.1.path (i p)) dom κ₁ (fun _ => 0) 1 := fun hi h =>
    hP.up.rd [] hi h
  have hneg : ∀ {dom : Raw × ℕ → Prop} {i : Raw × ℕ → ℕ}, Lin (A.prod .nat) .nat i dom κ₁ (fun _ => 0) 1 →
      (∀ p, dom p → p.1.IsValid ∧ i p < p.1.n) →
      Lin (A.prod .nat) (Layout.nat.prod .bool).list (fun p => (p.1.path (i p)).map fun c => (c, true)) dom κ₁
        (fun _ => 0) 4 := fun {dom i} hi h => by
    refine absorb₀ (N := κ₁) (k := 1) (Lin.map' (C := Layout.nat.prod .bool) (f := fun q => (q.2, true))
      ((hpath hi fun p hp => (h p hp).2).small le_rfl) (Lin.arg.pair (Lin.boolConst true)) 1
      fun p hp => ?_) 1 (fun _ _ => by omega) (by omega)
    have := (h p hp).1.length_path_le (i p); change _ ≤ 1 * (p.1.κ + 1); omega
  have hmc : ∀ c : ℕ, Lin (A.prod .nat) .nat (fun p => p.1.m + c * p.1.n) (dm Raw.D) κ₁ (fun _ => 0) 1 := fun c =>
    hm'.add ((Lin.natConst c).mul hn' (.const c) (bnd₁ bnd_n)) (bnd₁ bnd_m) ((Bnd.const c).mul (bnd₁ bnd_n))
  refine lin_tab (lin_D hn hE) ?_ D_le_sz
  have hsub : ∀ c : ℕ, c ≤ 3 → ∀ {dom : Raw × ℕ → Prop}, (∀ p, dom p → dm Raw.D p) →
      Lin (A.prod .nat) .nat (fun p => p.2 - (p.1.m + c * p.1.n)) dom κ₁ (fun _ => 0) 1 := fun c hc {dom} h =>
    (Lin.arg.tsub (hmc c) bnd_ix ((bnd₁ bnd_D).of_le fun p _ => by
      have : c * p.1.n ≤ 4 * p.1.n := Nat.mul_le_mul_right _ (by omega)
      unfold Raw.D; omega)).sub h
  have hone : ∀ {l : Raw × ℕ → List (ℕ × Bool)} {dom : Raw × ℕ → Prop},
      Lin (A.prod .nat) (Layout.nat.prod .bool).list l dom κ₁ (fun _ => 0) 1 →
      Lin (A.prod .nat) (Layout.nat.prod .bool).list l dom κ₁ (fun _ => 0) 4 := fun h => h.small (by omega)
  have hlt : ∀ c : ℕ, Lin (A.prod .nat) .bool (fun p => decide (p.2 < p.1.m + c * p.1.n)) (dm Raw.D) κ₁
      (fun _ => 0) 4 := fun c => (Lin.lt Lin.arg (hmc c)).small (by omega)
  refine Lin.dite (p := fun p : Raw × ℕ => p.2 < p.1.m) ((Lin.lt Lin.arg hm').small (k := 1) (by omega)) ?_ (Lin.dite
    (p := fun p : Raw × ℕ => p.2 < p.1.m + 2 * p.1.n) ((hlt 2).sub fun _ h => h.1) ?_
    (Lin.dite (p := fun p : Raw × ℕ => p.2 < p.1.m + 3 * p.1.n) ((hlt 3).sub fun _ h => h.1.1) ?_ ?_))
  · let dom : Raw × ℕ → Prop := fun p => dm Raw.D p ∧ p.2 < p.1.m
    have hs := lin_ends (k := 1) hE (N := fun _ => 0) (dom := dom) fun p hp => hp.2
    have h1 := hpath hs.fst fun p hp => (hp.1.1.src_lt hp.2).1
    have h2 := hpath hs.snd fun p hp => (hp.1.1.src_lt hp.2).2
    have hl1 : ∀ p, dom p → (p.1.path (p.1.src p.2)).length ≤ κ₁ p := fun p hp => hp.1.1.length_path_le _
    have hl2 : ∀ p, dom p → (p.1.path (p.1.tgt p.2)).length ≤ κ₁ p := fun p hp => hp.1.1.length_path_le _
    have hd : ∀ (l l' : List ℕ) (neg : Bool), (Raw.diff l l' neg).length ≤ l.length := fun l l' neg => by
      unfold Raw.diff; rw [List.length_map]; exact List.length_filter_le _ _
    refine absorb₀ (N := κ₁) (Lin.append ((lin_diff false h1 h2 hl1 hl2).small le_rfl)
      ((lin_diff true h2 h1 hl2 hl1).small le_rfl) 2 fun p hp => ?_) 1 (fun _ _ => by omega) (by omega)
    have := hd (p.1.path (p.1.src p.2)) (p.1.path (p.1.tgt p.2)) false
    have := hd (p.1.path (p.1.tgt p.2)) (p.1.path (p.1.src p.2)) true
    have := hl1 p hp
    have := hl2 p hp
    omega
  · refine hone (Lin.singleton (Lin.pair ?_ (Lin.boolConst false)))
    exact (Lin.arg.tsub hm' bnd_ix (bnd₁ bnd_m)).sub fun _ h => h.1.1
  · refine hneg (hsub 2 (by omega) fun _ h => h.1.1.1) fun p hp => ⟨hp.1.1.1.1, ?_⟩
    have := hp.1.2; have := hp.2; omega
  · refine hneg (hsub 3 (by omega) fun _ h => h.1.1.1) fun p hp => ⟨hp.1.1.1.1, ?_⟩
    have h1 := hp.2; have h2 := hp.1.1.1.2; unfold Raw.D at h2; omega

end SplitProgram

end MinCostFlowRandomizedNearLinear
