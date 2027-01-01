module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Paths

/-!
# Programs for the nodes of the split network (for Lemma 8.7)

The tables that say which nodes contain a vertex, each with its time budget. A hypothesis `Has A C T` says
that the table `T` is stored in the layout `A`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

namespace Has

variable {X Y Z W : Type*} {A : Layout X} {B : Layout Y} {C : Layout Z}

/-- A stored object is still stored next to another one. -/
theorem up {F : X → Z} (h : Has A C F) : Has (A.prod B) C fun p => F p.1 := by
  obtain ⟨ix, h⟩ := h
  exact ⟨fun i => Fin.castAdd B.words (ix i), fun x v s hs => h x.1 _ s hs.1⟩

theorem fst {F : X → Y × Z} (h : Has A (B.prod C) F) : Has A B fun x => (F x).1 := by
  obtain ⟨ix, h⟩ := h
  exact ⟨fun i => ix (Fin.castAdd C.words i), fun x v s hs => (h x v s hs).1⟩

theorem snd {F : X → Y × Z} (h : Has A (B.prod C) F) : Has A C fun x => (F x).2 := by
  obtain ⟨ix, h⟩ := h
  exact ⟨fun i => ix (Fin.natAdd B.words i), fun x v s hs => (h x v s hs).2⟩

/-- Read a stored table. -/
theorem rd {n : X → ℕ} {f : X → ℕ → Y} (h : Has A B.list fun x => tab (n x) (f x)) (y₀ : Y) {i : X → ℕ}
    {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} (hi : Lin A .nat i dom ℓ N k) (hlt : ∀ x, dom x → i x < n x) :
    Lin A B (fun x => f x (i x)) dom ℓ N k :=
  Lin.read y₀ h.lin hi hlt

/-- Read a stored table of tables. -/
theorem rd₂ {n n' : X → ℕ} {f : X → ℕ → ℕ → Y}
    (h : Has A B.list.list fun x => tab (n x) fun a => tab (n' x) (f x a)) (y₀ : Y) {i j : X → ℕ}
    {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ} (hi : Lin A .nat i dom ℓ N k) (hj : Lin A .nat j dom ℓ N k)
    (hlt : ∀ x, dom x → i x < n x) (hlt' : ∀ x, dom x → j x < n' x) :
    Lin A B (fun x => f x (i x) (j x)) dom ℓ N k :=
  Lin.read (f := fun x => f x (i x)) y₀ (Lin.read (f := fun x a => tab (n' x) (f x a)) [] h.lin hi hlt) hj hlt'

end Has

/-- Whether a list has more than `c` entries. -/
theorem Lin.longer (c : ℕ) {X Y : Type*} {A : Layout X} {B : Layout Y} {l : X → List Y} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ}
    (hl : Lin A B.list l dom ℓ N k) : Lin A .bool (fun x => decide (c < (l x).length)) dom ℓ N k :=
  (Lin.natConst c).lt hl.length

theorem bnd_of {Y : Type*} {dom : Y → Prop} {ℓ f : Y → ℕ} (c : ℕ) (h : ∀ y, dom y → f y ≤ 2 ^ (c * (ℓ y + 1))) :
    Bnd dom ℓ f :=
  (Bnd.pow (e := fun y => c * (ℓ y + 1)) c fun _ _ => le_rfl).of_le h

/-- The groups of a list by a key. -/
theorem group_map {Y : Type*} (l : List Y) (k : Y → ℕ) (q : ℕ) :
    ((l.map fun u => (k u, u)).filter fun a => decide (a.1 = q)).map Prod.snd =
      l.filter fun u => decide (k u = q) := by
  rw [List.filter_map, List.map_map]
  exact List.map_id _

/-- The groups of a table by a key. -/
theorem group_tab {Y : Type*} (n : ℕ) (k : ℕ → ℕ) (g : ℕ → Y) (q : ℕ) :
    ((tab n fun u => (k u, g u)).filter fun a => decide (a.1 = q)).map Prod.snd =
      ((List.range n).filter fun u => decide (k u = q)).map g := by
  unfold tab
  rw [List.filter_map, List.map_map]
  rfl

theorem sum_range_const (n c : ℕ) : ((List.range n).map fun _ => c + 1).sum = n * (c + 1) := by
  rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

/-- The size of the graph. -/
def Raw.sz (X : Raw) : ℕ := X.n + X.m

theorem Raw.IsValid.agrees {X : Raw} (h : X.IsValid) :
    ∃ (H : CutGraph (Fin X.n) (Fin X.m)) (S : SplitData (Fin X.n)), Agrees X H S := by
  obtain ⟨n, m, H, S, hA⟩ := h
  obtain rfl := hA.n_eq
  obtain rfl := hA.m_eq
  exact ⟨H, S, hA⟩

theorem Raw.IsValid.n_le {X : Raw} (h : X.IsValid) : X.n ≤ 2 ^ X.κ := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.n_le

variable {A : Layout Raw}

/-! ### One level -/

/-- The table of `refine`: sort the vertices by class and block. -/
theorem lin_refine {Y : Type} {A : Layout Y} {dom : Y → Prop} {X : Y → Raw} {c p : Y → List ℕ} {N : Y → ℕ}
    (hn : Has A .nat fun y => (X y).n) (hκ : Has A .nat fun y => (X y).κ) (hc : Has A Layout.nat.list c)
    (hp : Has A Layout.nat.list p) (hV : ∀ y, dom y → (X y).n ≤ 2 ^ (X y).κ) (hN : ∀ y, dom y → (X y).n ≤ N y)
    (hcl : ∀ y, dom y → (c y).length = (X y).n) (hpl : ∀ y, dom y → (p y).length = (X y).n)
    (hcv : ∀ y, dom y → ∀ v < (X y).n, (c y).getD v 0 < (X y).n)
    (hpv : ∀ y, dom y → ∀ v < (X y).n, (p y).getD v 0 < (X y).n) :
    Lin A Layout.nat.list (fun y => tab (X y).n ((X y).refine (c y) (p y))) dom (fun y => (X y).κ) N 1 := by
  let dom' : Y × ℕ → Prop := fun q => dom q.1 ∧ q.2 < (X q.1).n
  have hcb : ∀ q, dom' q → (c q.1).getD q.2 0 ≤ 2 ^ (1 * ((X q.1).κ + 1)) := fun q hq =>
    ((hcv _ hq.1 _ hq.2).le.trans (hV _ hq.1)).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hpb : ∀ q, dom' q → (p q.1).getD q.2 0 ≤ 2 ^ (1 * ((X q.1).κ + 1)) := fun q hq =>
    ((hpv _ hq.1 _ hq.2).le.trans (hV _ hq.1)).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hkb : ∀ q, dom' q → (X q.1).key (c q.1) (p q.1) q.2 ≤ 2 ^ (3 * ((X q.1).κ + 1)) := fun q hq => by
    have h1 := hcb q hq
    have h2 := hpb q hq
    unfold Raw.key
    have h3 : 2 ^ (X q.1).κ ≤ 2 ^ (1 * ((X q.1).κ + 1)) := Nat.pow_le_pow_right two_pos (by omega)
    have h4 := Nat.mul_le_mul h1 h3
    rw [← pow_add] at h4
    have h5 : 2 ^ (1 * ((X q.1).κ + 1)) ≤ 2 ^ (1 * ((X q.1).κ + 1) + 1 * ((X q.1).κ + 1)) :=
      Nat.pow_le_pow_right two_pos (by omega)
    have h6 : 2 ^ (3 * ((X q.1).κ + 1)) = 2 ^ (1 * ((X q.1).κ + 1) + 1 * ((X q.1).κ + 1)) * 2 ^ ((X q.1).κ + 1) := by
      rw [← pow_add]; congr 1; ring
    have h7 : 2 ≤ 2 ^ ((X q.1).κ + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := (X q.1).κ); omega
    rw [h6]
    generalize 2 ^ (1 * ((X q.1).κ + 1) + 1 * ((X q.1).κ + 1)) = a at *
    have := Nat.mul_le_mul_left a h7
    omega
  -- the keys
  have h1 : Lin (A.prod .nat) .nat (fun q => (X q.1).key (c q.1) (p q.1) q.2) dom' (fun q => (X q.1).κ)
      (fun _ => 0) 1 :=
    ((hc.up.lin.get 0 Lin.arg fun q hq => by rw [hcl _ hq.1]; exact hq.2).shiftLeft hκ.up.lin
      (bnd_of 1 hcb) ⟨1, fun _ _ => by omega⟩).add
      (hp.up.lin.get 0 Lin.arg fun q hq => by rw [hpl _ hq.1]; exact hq.2)
      ((bnd_of 3 hkb).of_le fun q _ => Nat.le_add_right _ _) (bnd_of 1 hpb)
  have h2 := Lin.table' (f := fun y v => ((X y).key (c y) (p y) v, v)) (N := N) (ℓ := fun y => (X y).κ) hn.lin (h1.pair Lin.arg) 1
    fun y hy => by have := hN y hy; omega
  have h3 := Lin.table' (f := fun y v => (X y).key (c y) (p y) v) (N := N) (ℓ := fun y => (X y).κ) hn.lin h1 1
    fun y hy => by have := hN y hy; omega
  have h4 := h2.groups h3 1 (fun y hy => by rw [length_tab]; have := hN y hy; omega)
    (fun y hy => by rw [length_tab]; have := hN y hy; omega)
    ((bnd_of 1 fun y hy => (hV y hy).trans (Nat.pow_le_pow_right two_pos (by omega))).of_le
      fun y _ => (length_tab _ _).le)
    (bnd_of 3 fun q hq => by
      obtain ⟨v, hv, e⟩ := mem_tab.1 hq.2
      rw [← e]
      exact hkb (q.1, v) ⟨hq.1, hv⟩)
  have h5 : ∀ y v, (((tab (X y).n fun v => ((X y).key (c y) (p y) v, v)).filter fun a =>
      decide (a.1 = (X y).key (c y) (p y) v)).map Prod.snd) = (List.range (X y).n).filter fun u =>
        decide ((X y).key (c y) (p y) u = (X y).key (c y) (p y) v) := fun y v => by
    rw [group_tab]; exact List.map_id _
  refine (h4.map' (f := fun q => q.2.getD 0 0) (Lin.arg.get 0 (Lin.natConst 0) fun q hq => ?_) 1
    fun y hy => ?_).congr (fun _ h => h) fun y _ => ?_
  · obtain ⟨k, hk, e⟩ := List.mem_map.1 hq.2
    obtain ⟨v, hv, rfl⟩ := mem_tab.1 hk
    rw [← e]
    rw [h5]
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hv, decide_eq_true rfl⟩)
  · unfold bucket
    rw [List.length_map, length_tab]; have := hN y hy; omega
  · unfold bucket
    rw [List.map_map]
    conv_rhs => unfold tab
    rw [List.map_map]
    refine List.map_congr_left fun v _ => ?_
    exact congrArg (List.getD · 0 0) (h5 y v).symm

/-! ### All levels -/

theorem length_leadsOf {X : Raw} (ps : List (List ℕ)) : (X.leadsOf ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (· + 1) ih

theorem headD_eq {Y : Type*} (l : List Y) (d y₀ : Y) :
    l.headD d = if 0 < l.length then l.getD 0 y₀ else d := by cases l <;> rfl

theorem IsValid.parts_lt {X : Raw} (h : X.IsValid) {q ps : List (List ℕ)} (e : X.parts = q ++ ps) :
    ∀ p ∈ ps, ∀ v < X.n, p.getD v 0 < X.n := by
  obtain ⟨H, S, hA⟩ := h.agrees
  intro p hp v _
  exact Agrees.getD_lt (hA.part_lt p (e ▸ List.mem_append_right _ hp)) hA v

/-- The tables of the least vertices of the nodes. -/
theorem lin_leads (hn : Has A .nat Raw.n) (hκ : Has A .nat Raw.κ) (hp : Has A Layout.nat.list.list Raw.parts)
    (hc : Has A Layout.nat.list Raw.cand) :
    Lin A Layout.nat.list.list (fun X => X.leadsOf X.parts) Raw.IsValid Raw.κ Raw.sz 3 := by
  let f : Raw × List (List ℕ) × List ℕ → List (List ℕ) := fun p =>
    [tab p.1.n (p.1.refine (p.2.1.headD p.1.cand) p.2.2)] ++ p.2.1
  let dom' : Raw × List (List ℕ) × List ℕ → Prop := fun p => p.1.IsValid ∧
    ∃ q ps, p.1.parts = q ++ p.2.2 :: ps ∧ p.2.1 = p.1.leadsOf ps
  have hfold : ∀ (X : Raw) (l : List (List ℕ)), l.foldl (fun s y => f (X, s, y)) [] = X.leadsOf l.reverse := fun X l => by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l p ih =>
      rw [List.foldl_append, ih, List.reverse_append]; rfl
  have hlen : ∀ {X : Raw}, X.IsValid → ∀ {q ps}, X.parts = q ++ ps → ps.length ≤ X.κ := fun {X} h {q ps} e => by
    obtain ⟨H, S, hA⟩ := h.agrees
    have h1 := hA.hS.i_range.2
    have h2 := congrArg List.length e
    rw [List.length_append, hA.parts_length] at h2
    rw [hA.κ_eq]; omega
  have hstep : Lin (A.prod (Layout.nat.list.list.prod Layout.nat.list)) Layout.nat.list.list f dom'
      (fun p => p.1.κ) (fun p => p.1.sz) 2 := by
    have h1 : Lin (A.prod (Layout.nat.list.list.prod Layout.nat.list)) Layout.nat.list
        (fun p => p.2.1.headD p.1.cand) dom' (fun p => p.1.κ)
        (fun p => (p.1.sz + 1) * (p.1.κ + 1)) 1 :=
      (Lin.dite (p := fun p => 0 < p.2.1.length) (Lin.longer 0 Has.arg.fst.lin)
        (Has.arg.fst.lin.get [] (Lin.natConst 0) fun _ h => h.2) hc.up.lin).congr (fun _ h => h)
        fun p _ => headD_eq _ _ _
    refine Lin.pull (Lin.bring h1 ?_)
    refine Lin.append (Lin.singleton ?_) Has.arg.fst.left.lin 1 fun p hp => ?_
    · have hn' := (hn.up (B := Layout.nat.list.list.prod Layout.nat.list)).left
        (A' := Layout.nat.list.comap fun p => p.2.1.headD p.1.cand)
      have hκ' := (hκ.up (B := Layout.nat.list.list.prod Layout.nat.list)).left
        (A' := Layout.nat.list.comap fun p => p.2.1.headD p.1.cand)
      have hp' := (Has.arg (A := A) (B := Layout.nat.list.list.prod Layout.nat.list)).snd.left
        (A' := Layout.nat.list.comap fun p => p.2.1.headD p.1.cand)
      refine lin_refine (dom := dom') (X := fun p => p.1) (c := fun p => p.2.1.headD p.1.cand) (p := fun p => p.2.2)
        hn' hκ' Has.here.right hp' (fun p hp => hp.1.n_le) (fun p _ => ?_) ?_ ?_ ?_ ?_
      · have h1 : p.1.sz + 1 ≤ (p.1.sz + 1) * (p.1.κ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        unfold Raw.sz at *; omega
      · rintro ⟨X, acc, p⟩ ⟨hX, q, ps, e, h⟩
        change acc = X.leadsOf ps at h
        subst h
        obtain ⟨H, S, hA⟩ := Raw.IsValid.agrees hX
        cases ps with
        | nil => exact hA.cand_length
        | cons _ _ => exact length_tab _ _
      · rintro ⟨X, acc, p⟩ ⟨hX, q, ps, e, -⟩
        obtain ⟨H, S, hA⟩ := Raw.IsValid.agrees hX
        exact hA.part_length p (e ▸ List.mem_append_right _ List.mem_cons_self)
      · rintro ⟨X, acc, p⟩ ⟨hX, q, ps, e, h⟩ v hv
        change acc = X.leadsOf ps at h
        subst h
        obtain ⟨H, S, hA⟩ := Raw.IsValid.agrees hX
        cases ps with
        | nil => exact Agrees.getD_lt hA.cand_lt hA v
        | cons p' ps =>
          have h2 := (Raw.leadsOf_spec hA.n_le (p' :: ps) fun p'' h => IsValid.parts_lt hX (q := q) e p''
            (List.mem_cons_of_mem _ h)).2 (List.cons_ne_nil _ _) v hv
          exact h2.1
      · rintro ⟨X, acc, p⟩ ⟨hX, q, ps, e, -⟩ v hv
        exact IsValid.parts_lt hX e p List.mem_cons_self v hv
    · obtain ⟨hX, q, ps, e, h⟩ := hp
      rw [h, length_leadsOf]
      have := hlen hX e
      have h1 : p.1.κ + 1 ≤ (p.1.sz + 1) * (p.1.κ + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      simp only [List.length_cons, List.length_nil] at this ⊢
      omega
  refine Lin.pull ((Lin.fold (s₀ := fun _ => []) (l := fun X => X.parts.reverse) Lin.nil
    (hp.lin.reverse 1 fun X hX => ?_) hstep (fun X s => (X.κ - s.length) * (X.sz + 1)) 0 1 ?_ ?_).congr
    (fun _ h => h) fun X _ => by rw [hfold, List.reverse_reverse])
  · have h1 : X.parts.length ≤ X.κ := hlen hX (q := []) rfl
    change X.parts.length ≤ 1 * ((X.sz + 1) * (X.κ + 1) + 1)
    have h2 : 1 * (X.κ + 1) ≤ (X.sz + 1) * (X.κ + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · intro X hX p y q e
    have e' : X.parts = q.reverse ++ y :: p.reverse := by
      have := congrArg List.reverse e
      rwa [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.append_assoc] at this
    dsimp only
    rw [hfold]
    refine ⟨⟨hX, _, _, e', rfl⟩, ?_⟩
    have h1 := hlen hX e'
    have h2 : (f (X, X.leadsOf p.reverse, y)).length = (X.leadsOf p.reverse).length + 1 := by
      change (_ :: _ : List _).length = _; rfl
    rw [h2, length_leadsOf]
    rw [List.length_cons] at h1
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    have h3 : X.κ - p.reverse.length = d + 1 := by omega
    have h4 : X.κ - (p.reverse.length + 1) = d := by omega
    rw [h3, h4]
    have : (d + 1) * (X.sz + 1) = d * (X.sz + 1) + (X.sz + 1) := by ring
    omega
  · intro X hX
    have h1 : (X.κ - 0) * (X.sz + 1) ≤ (X.sz + 1) * (X.κ + 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    change (X.κ - 0) * (X.sz + 1) + 0 * _ ≤ _
    omega

/-! ### The numbers of the nodes -/

namespace Raw.IsValid

variable {X : Raw}

theorem parts_length_le (h : X.IsValid) : X.parts.length ≤ X.κ := by
  obtain ⟨H, S, hA⟩ := h.agrees
  have h1 := hA.hS.i_range.2
  rw [hA.parts_length, hA.κ_eq]; exact h1

theorem lead_lt (hX : X.IsValid) {a v : ℕ} (ha : a < X.parts.length) (hv : v < X.n) : X.lead a v < X.n := by
  obtain ⟨H, S, hA⟩ := hX.agrees
  exact hA.lead_lt ha hv

theorem length_row (_h : X.IsValid) {a : ℕ} (ha : a < X.parts.length) :
    ((X.leadsOf X.parts).getD a []).length = X.n := by
  rw [Raw.leadsOf_getD _ ha]
  cases h1 : X.parts.drop a with
  | nil =>
    have := congrArg List.length h1
    rw [List.length_drop, List.length_nil] at this; omega
  | cons p ps => exact length_tab _ _

theorem length_path_le (h : X.IsValid) (v : ℕ) : (X.path v).length ≤ X.κ := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.path_length_le v

theorem path_lt (h : X.IsValid) {v x : ℕ} (hv : v < X.n) (hx : x ∈ X.path v) : x < 2 * X.n := by
  obtain ⟨H, S, hA⟩ := h.agrees
  exact hA.path_lt hv hx

end Raw.IsValid

theorem bnd_n : Bnd Raw.IsValid Raw.κ Raw.n :=
  bnd_of 1 fun _ h => h.n_le.trans (Nat.pow_le_pow_right two_pos (by omega))

theorem bnd_parts : Bnd Raw.IsValid Raw.κ fun X => X.parts.length := Bnd.self.of_le fun _ h => h.parts_length_le

/-- The number `newId a v` for all levels and vertices. -/
theorem lin_newIds (hn : Has A .nat Raw.n) (hp : Has A Layout.nat.list.list Raw.parts)
    (hL : Has A Layout.nat.list.list fun X => X.leadsOf X.parts) :
    Lin A Layout.nat.list.list (fun X => tab (X.parts.length - 1) fun a => tab X.n (X.newId a)) Raw.IsValid Raw.κ
      Raw.sz 2 := by
  let dom' : Raw × ℕ → Prop := fun p => p.1.IsValid ∧ p.2 < p.1.parts.length - 1
  -- one level
  have h1 : Lin (A.prod .nat) Layout.nat.list (fun p => tab p.1.n (p.1.newId p.2)) dom' (fun p => p.1.κ)
      (fun p => p.1.sz) 1 := by
    have hb1 : Bnd dom' (fun p => p.1.κ) fun p => p.2 :=
      (Bnd.self.lift (p := Prod.fst) (dom := Raw.IsValid) (ℓ := Raw.κ) fun _ h => h.1).of_le fun p hp => by
        have := hp.1.parts_length_le; have := hp.2; omega
    have ha : Lin (A.prod .nat) Layout.nat.list (fun p => (p.1.leadsOf p.1.parts).getD p.2 []) dom'
        (fun p => p.1.κ) (fun p => p.1.sz) 1 := hL.up.lin.get [] Lin.arg fun p hp => by
      rw [length_leadsOf]; have := hp.2; omega
    have hb : Lin (A.prod .nat) Layout.nat.list (fun p => (p.1.leadsOf p.1.parts).getD (p.2 + 1) []) dom'
        (fun p => p.1.κ) (fun p => p.1.sz) 1 :=
      hL.up.lin.get [] (Lin.arg.add (Lin.natConst 1) hb1 (.const 1)) fun p hp => by
        rw [length_leadsOf]; have := hp.2; omega
    refine Lin.bring (ha.pair hb) ?_
    generalize hA' : both (A.prod .nat) ((Layout.nat.list.prod Layout.nat.list).comap fun p : Raw × ℕ =>
      ((p.1.leadsOf p.1.parts).getD p.2 [], (p.1.leadsOf p.1.parts).getD (p.2 + 1) [])) = A'
    have hn' : Has A' .nat fun p => p.1.n := by rw [← hA']; exact hn.up.left
    have hT : Has A' (Layout.nat.list.prod Layout.nat.list) fun p =>
      ((p.1.leadsOf p.1.parts).getD p.2 [], (p.1.leadsOf p.1.parts).getD (p.2 + 1) []) := by
      rw [← hA']; exact Has.here.right
    let heads : Raw × ℕ → List ℕ := fun p => (List.range p.1.n).filter fun u => decide (p.1.lead p.2 u = u)
    have hbn : Bnd dom' (fun p => p.1.κ) fun p => p.1.n := bnd_n.lift fun _ h => h.1
    have hhl : ∀ p, (heads p).length ≤ p.1.n := fun p =>
      (List.length_filter_le _ _).trans (List.length_range.le)
    have h2 : Lin A' Layout.nat.list heads dom' (fun p => p.1.κ) (fun p => p.1.sz) 1 := by
      refine (hn'.lin.range 1 fun p _ => ?_).filter (f := fun q => decide (q.1.1.lead q.1.2 q.2 = q.2))
        (Lin.eq (F := fun q : (Raw × ℕ) × ℕ => q.1.1.lead q.1.2 q.2) (hT.fst.up.lin.get 0 Lin.arg fun q hq => ?_) Lin.arg) 1 fun p _ => ?_
      · unfold Raw.sz; omega
      · rw [hq.1.1.length_row (by have := hq.1.2; omega)]; exact List.mem_range.1 hq.2
      · rw [List.length_range]; unfold Raw.sz; omega
    have h3 := h2.map' (f := fun q : (Raw × ℕ) × ℕ => (q.1.1.lead (q.1.2 + 1) q.2, q.2))
      ((hT.snd.up.lin.get 0 Lin.arg fun q hq => by
        rw [hq.1.1.length_row (by have := hq.1.2; omega)]
        exact List.mem_range.1 (List.mem_filter.1 hq.2).1).pair Lin.arg) 1 fun p _ => by
          have := hhl p; unfold Raw.sz; omega
    have h4 := h3.groups (hT.snd.lin (k := 1)) 1 (fun p _ => by
        rw [List.length_map]; have := hhl p; unfold Raw.sz; omega) (fun p hp => by
        rw [hp.1.length_row (by have := hp.2; omega)]; unfold Raw.sz; omega)
      (hbn.of_le fun p _ => by rw [List.length_map]; exact hhl p)
      ((bnd_n.lift (p := fun q : (Raw × ℕ) × ℕ × ℕ => q.1.1) fun _ h => h.1.1).of_le fun q hq => by
        obtain ⟨u, hu, e⟩ := List.mem_map.1 hq.2
        rw [← e]
        have h9 : q.1.2 < q.1.1.parts.length - 1 := hq.1.2
        exact (hq.1.1.lead_lt (a := q.1.2 + 1) (by omega) (List.mem_range.1 (List.mem_filter.1 hu).1)).le)
    refine (h4.map' (C := .nat) (f := fun q => if 1 < q.2.length then q.1.1.n + q.2.getD 1 0 else 0)
      (Lin.dite (p := fun q => 1 < q.2.length) (Lin.longer 1 Lin.arg)
        (hn'.up.lin.add (Lin.arg.get 0 (Lin.natConst 1) fun q hq => hq.2)
          (hbn.lift fun _ h => h.1.1) ((hbn.lift (p := Prod.fst) fun _ h => h.1.1).of_le fun q hq => ?_))
        (Lin.natConst 0)) 1 fun p hp => ?_).congr (fun _ h => h) fun p hp => ?_
    · obtain ⟨v, hv, e⟩ := List.mem_map.1 hq.1.2
      have h5 : q.2.getD 1 0 ∈ q.2 := by rw [getD_of_lt hq.2]; exact List.getElem_mem _
      rw [← e] at h5
      obtain ⟨a, ha, h6⟩ := List.mem_map.1 h5
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_filter.1 ha).1
      rw [← e, ← h6]
      exact (List.mem_range.1 (List.mem_filter.1 hu).1).le
    · unfold bucket
      rw [List.length_map, hp.1.length_row (by have := hp.2; omega)]; unfold Raw.sz; omega
    · have h5 : (p.1.leadsOf p.1.parts).getD (p.2 + 1) [] = tab p.1.n (p.1.lead (p.2 + 1)) := by
        refine List.ext_getElem ?_ fun i h6 h7 => ?_
        · rw [length_tab]; exact hp.1.length_row (by have := hp.2; omega)
        · rw [length_tab] at h7
          rw [← getD_of_lt (d := 0), ← getD_of_lt (d := 0), getD_tab _ _ h7]; rfl
      unfold bucket
      rw [h5]
      unfold tab
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun v _ => ?_
      exact (congrArg (fun l : List ℕ => if 1 < l.length then p.1.n + l.getD 1 0 else 0)
        (group_map (heads p) (fun u => p.1.lead (p.2 + 1) u) (p.1.lead (p.2 + 1) v))).symm
  refine Lin.pull ((Lin.table (N' := fun p => p.1.sz) (ℓ := Raw.κ) ((hp.lin.length.tsub (Lin.natConst 1) bnd_parts (.const 1)))
    h1 1 (fun X hX => ?_) fun X hX => ?_))
  · have h1 := hX.parts_length_le
    have h2 : 1 * (X.κ + 1) ≤ (X.sz + 1) * (X.κ + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine (sum_range_const _ X.sz).trans_le ?_
    rw [Nat.mul_comm, one_mul]
    have h1 := hX.parts_length_le
    exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_succ _)

/-- The nodes above every vertex. -/
theorem lin_path (hn : Has A .nat Raw.n) (hp : Has A Layout.nat.list.list Raw.parts)
    (hI : Has A Layout.nat.list.list fun X => tab (X.parts.length - 1) fun a => tab X.n (X.newId a)) :
    Lin A Layout.nat.list.list (fun X => tab X.n X.path) Raw.IsValid Raw.κ Raw.sz 2 := by
  let dom' : Raw × ℕ → Prop := fun p => p.1.IsValid ∧ p.2 < p.1.n
  have h1 : Lin (A.prod .nat) Layout.nat.list
      (fun p => tab (p.1.parts.length - 1) fun a => p.1.newId a p.2) dom' (fun p => p.1.κ) (fun p => p.1.κ) 1 := by
    refine Lin.table' (ℓ := fun p : Raw × ℕ => p.1.κ) (hp.up.lin.length.tsub (Lin.natConst 1)
      (bnd_parts.lift fun _ h => h.1) (.const 1)) (f := fun p a => p.1.newId a p.2) ?_ 1 fun p hp => ?_
    · exact Has.rd₂ (f := fun q : (Raw × ℕ) × ℕ => q.1.1.newId) hI.up.up 0 Lin.arg (Has.arg.up.lin)
        (fun q hq => hq.2) fun q hq => hq.1.2
    · have := hp.1.parts_length_le; omega
  have hlen : ∀ p, dom' p → ((tab (p.1.parts.length - 1) fun a => p.1.newId a p.2).filter fun x =>
      decide (0 < x)).length ≤ p.1.κ := fun p hp => (List.length_filter_le _ _).trans (by
    rw [length_tab]; have := hp.1.parts_length_le; omega)
  have h2 : Lin (A.prod .nat) Layout.nat.list (fun p => p.1.path p.2) dom' (fun p => p.1.κ) (fun p => p.1.κ) 1 := by
    refine Lin.append (l := fun p : Raw × ℕ => [p.2]) (Lin.singleton Lin.arg) (h1.filter (f := fun q => decide (0 < q.2))
      ((Lin.natConst 0).lt Lin.arg) 1 fun p hp => ?_) 1 fun p hp => ?_
    · rw [length_tab]; have := hp.1.parts_length_le; omega
    · have := hlen p hp
      rw [List.length_singleton]; omega
  exact Lin.table' (ℓ := Raw.κ) hn.lin (h2.absorb 1 fun p _ => by omega) 1 fun X _ => by unfold Raw.sz; omega

/-! ### The tops and the parents -/

theorem bnd_path : Bnd (fun p : Raw × ℕ => p.1.IsValid ∧ p.2 < p.1.n) (fun p => p.1.κ) fun p => (p.1.path p.2).length :=
  (Bnd.self.lift (dom := Raw.IsValid) (ℓ := Raw.κ) (p := Prod.fst) fun _ h => h.1).of_le fun p h =>
    h.1.length_path_le p.2

theorem Raw.path_length_pos (X : Raw) (v : ℕ) : 0 < (X.path v).length := Nat.succ_pos _

/-- The tops. -/
theorem lin_top (hn : Has A .nat Raw.n) (hP : Has A Layout.nat.list.list fun X => tab X.n X.path) :
    Lin A Layout.nat.list (fun X => tab X.n X.top) Raw.IsValid Raw.κ Raw.sz 2 := by
  have h1 : Lin (A.prod .nat) Layout.nat.list (fun p => p.1.path p.2) (fun p => p.1.IsValid ∧ p.2 < p.1.n)
      (fun p => p.1.κ) (fun _ => 0) 2 := hP.up.rd [] Lin.arg fun p hp => hp.2
  refine Lin.table' (ℓ := Raw.κ) hn.lin (h1.get 0 (h1.length.tsub (Lin.natConst 1) bnd_path (.const 1)) fun p _ => ?_) 1
    fun X _ => by unfold Raw.sz; omega
  have := p.1.path_length_pos p.2; omega

theorem lin_2n (hn : Has A .nat Raw.n) {N : Raw → ℕ} {k : ℕ} :
    Lin A .nat (fun X => 2 * X.n) Raw.IsValid Raw.κ N (k + 1) :=
  (Lin.natConst 2).mul hn.lin (.const 2) bnd_n

/-- The parents, once for every vertex. -/
theorem lin_parents (hn : Has A .nat Raw.n) (hP : Has A Layout.nat.list.list fun X => tab X.n X.path) :
    Lin A Layout.nat.list.list (fun X => tab (2 * X.n) X.parents) Raw.IsValid Raw.κ Raw.sz 2 := by
  let dom' : Raw × ℕ → Prop := fun p => p.1.IsValid ∧ p.2 < p.1.n
  let N' : Raw → ℕ := fun X => (X.sz + 1) * (X.κ + 1)
  have hN' : ∀ X : Raw, 2 * X.n ≤ 2 * (N' X + 1) := fun X => by
    have : X.sz + 1 ≤ N' X := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold Raw.sz at this; omega
  have h1 : Lin (A.prod .nat) (Layout.nat.prod .nat).list (fun p => p.1.links p.2) dom' (fun p => p.1.κ)
      (fun p => p.1.κ) 1 := by
    have hp : ∀ {k}, Lin ((A.prod .nat).prod .nat) Layout.nat.list (fun q => q.1.1.path q.1.2)
        (fun q => dom' q.1 ∧ q.2 < (q.1.1.path q.1.2).length - 1) (fun q => q.1.1.κ) (fun _ => 0) k :=
      hP.up.up.rd [] Has.arg.up.lin fun p hp => hp.1.2
    have hb : Bnd (fun q : (Raw × ℕ) × ℕ => dom' q.1 ∧ q.2 < (q.1.1.path q.1.2).length - 1) (fun q => q.1.1.κ)
        fun q => q.2 := (bnd_path.lift (p := Prod.fst) fun _ h => h.1).of_le fun q hq => by
      have := hq.2; omega
    refine Lin.table' (ℓ := fun p : Raw × ℕ => p.1.κ) (f := fun p t => ((p.1.path p.2).getD t 0, (p.1.path p.2).getD (t + 1) 0))
      ((Lin.length (hP.up.rd [] Lin.arg fun p hp => hp.2)).tsub (Lin.natConst 1) bnd_path (.const 1)) ?_ 1 fun p hp => ?_
    · refine (hp.get 0 Lin.arg fun q hq => ?_).pair (hp.get 0 (Lin.arg.add (Lin.natConst 1) hb (.const 1)) fun q hq => ?_)
      · have := hq.2; omega
      · have := hq.2; omega
    · have := hp.1.length_path_le p.2; omega
  have hlen : ∀ X, X.IsValid → (tab X.n X.links).flatten.length ≤ N' X := fun X hX => by
    refine (length_flatten_le _ X.κ fun a ha => ?_).trans ?_
    · obtain ⟨v, hv, rfl⟩ := mem_tab.1 ha
      unfold Raw.links
      rw [length_tab]; have := hX.length_path_le v; omega
    · rw [length_tab]; exact Nat.mul_le_mul (by unfold Raw.sz; omega) (Nat.le_succ _)
  have h2 : Lin A (Layout.nat.prod .nat).list (fun X => (tab X.n X.links).flatten) Raw.IsValid Raw.κ N' 1 := by
    refine Lin.flatten (Lin.table (ℓ := Raw.κ) (N' := fun p => p.1.κ) hn.lin h1 1 (fun X _ => ?_) fun X hX => ?_) 2
      fun X hX => ?_
    · have := hN' X; omega
    · refine (sum_range_const _ X.κ).trans_le ?_
      have : X.n * (X.κ + 1) ≤ N' X := Nat.mul_le_mul_right _ (by unfold Raw.sz; omega)
      omega
    · rw [length_tab]
      have := hN' X; have := hlen X hX; omega
  have hbN : Bnd Raw.IsValid Raw.κ fun X => X.n * X.κ := bnd_n.mul .self
  refine Lin.pull ((h2.groups ((lin_2n hn).range 2 fun X _ => hN' X) 2 (fun X hX => ?_) (fun X _ => ?_)
    (hbN.of_le fun X hX => ?_) ?_).congr (fun _ h => h) fun X _ => ?_)
  · have := hlen X hX; omega
  · rw [List.length_range]; exact hN' X
  · refine (length_flatten_le _ X.κ fun a ha => ?_).trans (by rw [length_tab])
    obtain ⟨v, hv, rfl⟩ := mem_tab.1 ha
    unfold Raw.links
    rw [length_tab]; have := hX.length_path_le v; omega
  · refine (((Bnd.const 2).mul bnd_n).lift (p := Prod.fst) fun _ h => h.1).of_le fun q hq => ?_
    obtain ⟨l, hl, h3⟩ := List.mem_flatten.1 hq.2
    obtain ⟨v, hv, rfl⟩ := mem_tab.1 hl
    obtain ⟨t, ht, e⟩ := mem_tab.1 h3
    rw [← e]
    have h4 : (q.1.path v).getD t 0 ∈ q.1.path v := by
      rw [getD_of_lt (show t < (q.1.path v).length by omega)]; exact List.getElem_mem _
    exact (hq.1.path_lt hv h4).le
  · rfl

/-- The parents. -/
theorem lin_par (hn : Has A .nat Raw.n) (hQ : Has A Layout.nat.list.list fun X => tab (2 * X.n) X.parents) :
    Lin A Layout.nat.list (fun X => tab (2 * X.n) X.par) Raw.IsValid Raw.κ Raw.sz 1 := by
  have h1 : ∀ {dom' : Raw × ℕ → Prop}, (∀ p, dom' p → p.2 < 2 * p.1.n) →
      Lin (A.prod .nat) Layout.nat.list (fun p => p.1.parents p.2) dom' (fun p => p.1.κ) (fun _ => 0) 1 :=
    fun h => hQ.up.rd [] Lin.arg fun p hp => h p hp
  refine Lin.table' (ℓ := Raw.κ) (lin_2n hn) ((Lin.dite (p := fun p => 0 < (p.1.parents p.2).length)
    (F := fun p => (p.1.parents p.2).getD 0 0) (G := fun p => p.2)
    (Lin.longer 0 (h1 fun _ h => h.2)) ((h1 fun _ h => h.1.2).get 0 (Lin.natConst 0) fun _ h => h.2)
    Lin.arg).congr (fun _ h => h) fun p _ => ?_) 2 fun X _ => by unfold Raw.sz; omega
  unfold Raw.par
  cases p.1.parents p.2 <;> simp

end SplitProgram

end MinCostFlowRandomizedNearLinear
