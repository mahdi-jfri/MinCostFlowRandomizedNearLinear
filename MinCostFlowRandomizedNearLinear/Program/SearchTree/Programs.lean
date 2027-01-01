module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Nodes

/-!
# Helpers for search trees: the programs

`TreeLog A B F dom size` says that `F` can be computed in `O(size)` word operations on words of `Ω(size)`
bits.
Here `size` is the height of the tree. A walk in the tree is a loop with a stack. The way back up adds one to
heights, so it needs a bound on the heights in the stack. This bound is not part of the program. It is passed
as a number that takes no register (`Layout.treeGhost`).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V X Y Z : Type*}

/-- A number that is used in the proof only. It takes no register. -/
def Layout.treeGhost : Layout ℕ where
  words := 0
  Holds _ _ _ := True
  mono _ _ := trivial

/-- `F` can be computed in `O(size)` word operations on words of `Ω(size)` bits. -/
abbrev TreeLog (A : Layout X) (B : Layout Y) (F : X → Y) (dom : X → Prop) (size : X → ℕ) : Prop :=
  Computes A B F dom size size

section Rules

variable {A : Layout X} {B : Layout Y} {C : Layout Z} {dom : X → Prop} {size : X → ℕ}

theorem TreeFast.sub {F : X → Y} {dom' : X → Prop} (h : TreeFast A B F dom size) (hdom : ∀ x, dom' x →
    dom x) :
    TreeFast A B F dom' size :=
  h.mono hdom fun _ _ => rfl

theorem TreeFast.log {F : X → Y} (h : TreeFast A B F dom size) : TreeLog A B F dom size :=
  h.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => Nat.zero_le _

theorem TreeFast.ghost (F : X → ℕ) : TreeFast A .treeGhost F dom size :=
  Computes.rewire size (B := .treeGhost) Fin.elim0 fun _ _ _ _ _ => trivial

/-- Fewer inputs. -/
theorem TreeLog.mono {F F' : X → Y} {dom' : X → Prop} (h : TreeLog A B F dom size)
    (hdom : ∀ x, dom' x → dom x) (hF : ∀ x, dom' x → F' x = F x) : TreeLog A B F' dom' size :=
  h.weaken 1 hdom hF (fun _ _ => by omega) fun _ _ => by omega

/-- Compute `F` first, and use its result in `G`. -/
theorem TreeLog.bind {F : X → Y} {G : X × Y → Z} {dom' : X × Y → Prop} (hF : TreeLog A B F dom size)
    (hG : TreeLog (A.prod B) C G dom' fun x => size x.1) (hdom : ∀ x, dom x → dom' (x, F x)) :
    TreeLog A C (fun x => G (x, F x)) dom size :=
  (Computes.bind hF hG hdom).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun x _ => by change size x + size x ≤ _; omega

/-- A function of the first input only. -/
theorem TreeFast.lift {F : X → Z} {dom' : X × Y → Prop} (hF : TreeFast A C F dom size)
    (h : ∀ y, dom' y → dom y.1) : TreeFast (A.prod B) C (fun y => F y.1) dom' fun y => size y.1 :=
  Computes.comp (F := Prod.fst) hF (TreeFast.id (A.prod B) dom' fun y => size y.1).fst h fun _ _ => le_rfl

theorem TreeLog.ite {c : X → Bool} {F G : X → Y} (hc : TreeFast A .bool c dom size)
    (hF : TreeLog A B F (fun x => dom x ∧ c x = true) size)
    (hG : TreeLog A B G (fun x => dom x ∧ c x = false) size) :
    TreeLog A B (fun x => if c x then F x else G x) dom size :=
  (Computes.ite hc.log hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

end Rules

variable {A : Layout X} {B : Layout V} {dom : X → Prop} {size : X → ℕ}

theorem AvlTree.size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

namespace AvlTree

theorem Avl.left_le {t : AvlTree V} (ht : t.Avl) : t.left.ht ≤ t.ht := by
  cases t with
  | nil => exact le_rfl
  | node l h k v r =>
    have := ht.2.2.1
    change l.ht ≤ h
    omega

theorem Avl.right_le {t : AvlTree V} (ht : t.Avl) : t.right.ht ≤ t.ht := by
  cases t with
  | nil => exact le_rfl
  | node l h k v r =>
    have := ht.2.2.1
    change r.ht ≤ h
    omega

theorem isNil_of_lt {t : AvlTree V} {n : ℕ} (h : n < t.ht) : t.isNil = false := by
  cases t with
  | nil => exact absurd h (Nat.not_lt_zero n)
  | node => rfl

end AvlTree

/-! ## Balancing one node -/

variable [Inhabited V]

/-- Build a node with the right height. -/
theorem TreeFast.mk {l r : X → AvlTree V} {k : X → ℕ} {v : X → V} (c : ℕ) (hl : TreeFast A B.avlTree l
    dom size)
    (hk : TreeFast A .nat k dom size) (hv : TreeFast A B v dom size) (hr : TreeFast A B.avlTree r dom size)
    (h1 : ∀ x, dom x → (l x).ht ≤ size x + c) (h2 : ∀ x, dom x → (r x).ht ≤ size x + c) :
    TreeFast A B.avlTree (fun x => AvlTree.mk (l x) (k x) (v x) (r x)) dom size := by
  refine TreeFast.node hl (TreeFast.add (c + 1) ((hl.ht.lt hr.ht).ite (hr.ht.sub fun _ h => h.1)
    (hl.ht.sub fun _ h => h.1)) (natConst 1) fun x hx => ?_) hk hv hr
  have g1 := h1 x hx
  have g2 := h2 x hx
  have g3 := AvlTree.size_le_self (if decide ((l x).ht < (r x).ht) then (r x).ht else (l x).ht)
  have g4 : (if decide ((l x).ht < (r x).ht) then (r x).ht else (l x).ht) ≤ size x + c := by
    split_ifs <;> assumption
  have g5 := AvlTree.size_le_self 1
  have g6 : (c + 1) * (size x + 1) = c * size x + (size x + c + 1) := by ring
  omega

theorem TreeFast.rotR {l r : X → AvlTree V} {k : X → ℕ} {v : X → V} (hl : TreeFast A B.avlTree l dom size)
    (hk : TreeFast A .nat k dom size) (hv : TreeFast A B v dom size) (hr : TreeFast A B.avlTree r dom
        size) (c : ℕ)
    (h0 : ∀ x, dom x → (l x).isNil = false) (ha : ∀ x, dom x → (l x).Avl)
    (h1 : ∀ x, dom x → (l x).ht ≤ size x + c) (h2 : ∀ x, dom x → (r x).ht ≤ size x + c) :
    TreeFast A B.avlTree (fun x => AvlTree.rotR (l x) (k x) (v x) (r x)) dom size := by
  have b1 : ∀ x, dom x → (l x).left.ht ≤ size x + c := fun x hx => (ha x hx).left_le.trans (h1 x hx)
  have b2 : ∀ x, dom x → (l x).right.ht ≤ size x + c := fun x hx => (ha x hx).right_le.trans (h1 x hx)
  have b3 : ∀ x, dom x → (l x).right.left.ht ≤ size x + c := fun x hx =>
    (ha x hx).right.left_le.trans (b2 x hx)
  have b4 : ∀ x, dom x → (l x).right.right.ht ≤ size x + c := fun x hx =>
    (ha x hx).right.right_le.trans (b2 x hx)
  have m1 : ∀ (a b : AvlTree V) (k : ℕ) (v : V) (n : ℕ), a.ht ≤ n + c → b.ht ≤ n + c →
      (AvlTree.mk a k v b).ht ≤ n + (c + 1) := fun a b k v n h h' => by rw [AvlTree.ht_mk]; omega
  refine (hl.left.ht.lt hl.right.ht).ite ?_ ?_
  · have e : ∀ x, (dom x ∧ decide ((l x).left.ht < (l x).right.ht) = true) → dom x := fun _ h => h.1
    refine TreeFast.mk (c + 1)
      (TreeFast.mk c (hl.left.sub e) (hl.key.sub e) ((hl.val h0).sub e) (hl.right.left.sub e)
        (fun x hx => b1 x hx.1) fun x hx => b3 x hx.1)
      (hl.right.key.sub e)
      ((hl.right.sub e).val fun x hx => AvlTree.isNil_of_lt (of_decide_eq_true hx.2))
      (TreeFast.mk c (hl.right.right.sub e) (hk.sub e) (hv.sub e) (hr.sub e)
        (fun x hx => b4 x hx.1) fun x hx => h2 x hx.1) ?_ ?_
    · exact fun x hx => m1 _ _ _ _ _ (b1 x hx.1) (b3 x hx.1)
    · exact fun x hx => m1 _ _ _ _ _ (b4 x hx.1) (h2 x hx.1)
  · have e : ∀ x, (dom x ∧ decide ((l x).left.ht < (l x).right.ht) = false) → dom x := fun _ h => h.1
    refine TreeFast.mk (c + 1) (hl.left.sub e) (hl.key.sub e) ((hl.val h0).sub e)
      (TreeFast.mk c (hl.right.sub e) (hk.sub e) (hv.sub e) (hr.sub e)
        (fun x hx => b2 x hx.1) fun x hx => h2 x hx.1) ?_ ?_
    · exact fun x hx => (b1 x hx.1).trans (by omega)
    · exact fun x hx => m1 _ _ _ _ _ (b2 x hx.1) (h2 x hx.1)

theorem TreeFast.rotL {l r : X → AvlTree V} {k : X → ℕ} {v : X → V} (hl : TreeFast A B.avlTree l dom size)
    (hk : TreeFast A .nat k dom size) (hv : TreeFast A B v dom size) (hr : TreeFast A B.avlTree r dom
        size) (c : ℕ)
    (h0 : ∀ x, dom x → (r x).isNil = false) (ha : ∀ x, dom x → (r x).Avl)
    (h1 : ∀ x, dom x → (l x).ht ≤ size x + c) (h2 : ∀ x, dom x → (r x).ht ≤ size x + c) :
    TreeFast A B.avlTree (fun x => AvlTree.rotL (l x) (k x) (v x) (r x)) dom size := by
  have b1 : ∀ x, dom x → (r x).left.ht ≤ size x + c := fun x hx => (ha x hx).left_le.trans (h2 x hx)
  have b2 : ∀ x, dom x → (r x).right.ht ≤ size x + c := fun x hx => (ha x hx).right_le.trans (h2 x hx)
  have b3 : ∀ x, dom x → (r x).left.left.ht ≤ size x + c := fun x hx =>
    (ha x hx).left.left_le.trans (b1 x hx)
  have b4 : ∀ x, dom x → (r x).left.right.ht ≤ size x + c := fun x hx =>
    (ha x hx).left.right_le.trans (b1 x hx)
  have m1 : ∀ (a b : AvlTree V) (k : ℕ) (v : V) (n : ℕ), a.ht ≤ n + c → b.ht ≤ n + c →
      (AvlTree.mk a k v b).ht ≤ n + (c + 1) := fun a b k v n h h' => by rw [AvlTree.ht_mk]; omega
  refine (hr.right.ht.lt hr.left.ht).ite ?_ ?_
  · have e : ∀ x, (dom x ∧ decide ((r x).right.ht < (r x).left.ht) = true) → dom x := fun _ h => h.1
    refine TreeFast.mk (c + 1)
      (TreeFast.mk c (hl.sub e) (hk.sub e) (hv.sub e) (hr.left.left.sub e)
        (fun x hx => h1 x hx.1) fun x hx => b3 x hx.1)
      (hr.left.key.sub e)
      ((hr.left.sub e).val fun x hx => AvlTree.isNil_of_lt (of_decide_eq_true hx.2))
      (TreeFast.mk c (hr.left.right.sub e) (hr.key.sub e) ((hr.val h0).sub e) (hr.right.sub e)
        (fun x hx => b4 x hx.1) fun x hx => b2 x hx.1) ?_ ?_
    · exact fun x hx => m1 _ _ _ _ _ (h1 x hx.1) (b3 x hx.1)
    · exact fun x hx => m1 _ _ _ _ _ (b4 x hx.1) (b2 x hx.1)
  · have e : ∀ x, (dom x ∧ decide ((r x).right.ht < (r x).left.ht) = false) → dom x := fun _ h => h.1
    refine TreeFast.mk (c + 1)
      (TreeFast.mk c (hl.sub e) (hk.sub e) (hv.sub e) (hr.left.sub e)
        (fun x hx => h1 x hx.1) fun x hx => b1 x hx.1)
      (hr.key.sub e) ((hr.val h0).sub e) (hr.right.sub e) ?_ ?_
    · exact fun x hx => m1 _ _ _ _ _ (h1 x hx.1) (b1 x hx.1)
    · exact fun x hx => (b2 x hx.1).trans (by omega)

theorem TreeFast.balance {l r : X → AvlTree V} {k : X → ℕ} {v : X → V} (hl : TreeFast A B.avlTree l dom size)
    (hk : TreeFast A .nat k dom size) (hv : TreeFast A B v dom size) (hr : TreeFast A B.avlTree r dom
        size) (c : ℕ)
    (h1 : ∀ x, dom x → (l x).Avl ∧ (l x).ht ≤ size x + c)
    (h2 : ∀ x, dom x → (r x).Avl ∧ (r x).ht ≤ size x + c) :
    TreeFast A B.avlTree (fun x => AvlTree.balance (l x) (k x) (v x) (r x)) dom size := by
  have hsucc : ∀ {t : X → AvlTree V}, TreeFast A B.avlTree t dom size →
      (∀ x, dom x → (t x).Avl ∧ (t x).ht ≤ size x + c) → TreeFast A .nat (fun x => (t x).ht + 1) dom size :=
    fun {t} ht h => TreeFast.add (c + 1) ht.ht (natConst 1) fun x hx => by
      have g1 := (h x hx).2
      have g2 := AvlTree.size_le_self (t x).ht
      have g3 := AvlTree.size_le_self 1
      have g4 : (c + 1) * (size x + 1) = c * size x + (size x + c + 1) := by ring
      omega
  refine ((hsucc hr h2).lt hl.ht).ite ?_ (TreeFast.ite (((hsucc hl h1).lt hr.ht).sub fun _ h => h.1) ?_ ?_)
  · have e : ∀ x, (dom x ∧ decide ((r x).ht + 1 < (l x).ht) = true) → dom x := fun _ h => h.1
    exact TreeFast.rotR (hl.sub e) (hk.sub e) (hv.sub e) (hr.sub e) c
      (fun x hx => AvlTree.isNil_of_lt (of_decide_eq_true hx.2)) (fun x hx => (h1 x hx.1).1)
      (fun x hx => (h1 x hx.1).2) fun x hx => (h2 x hx.1).2
  · exact TreeFast.rotL (hl.sub fun _ h => h.1.1) (hk.sub fun _ h => h.1.1) (hv.sub fun _ h => h.1.1)
      (hr.sub fun _ h => h.1.1) c
      (fun x hx => AvlTree.isNil_of_lt (of_decide_eq_true hx.2)) (fun x hx => (h2 x hx.1.1).1)
      (fun x hx => (h1 x hx.1.1).2) fun x hx => (h2 x hx.1.1).2
  · exact TreeFast.mk c (hl.sub fun _ h => h.1.1) (hk.sub fun _ h => h.1.1) (hv.sub fun _ h => h.1.1)
      (hr.sub fun _ h => h.1.1) (fun x hx => (h1 x hx.1.1).2) fun x hx => (h2 x hx.1.1).2

/-! ## The way back up -/

/-- The stack `s` and the tree `t` fit together, and the whole tree has height at most `N + 1`. -/
def AvlTree.Fits (N : ℕ) (s t : AvlTree V) : Prop :=
  ∃ H, s.Ctx H ∧ t.Avl ∧ t.ht ≤ H + 1 ∧ H ≤ t.ht + 1 ∧ s.top H ≤ N

/-- One step up. -/
def AvlTree.upStep (x : ℕ × AvlTree V × AvlTree V) : AvlTree V × AvlTree V :=
  (x.2.1.left, if decide (x.2.1.ht = 0) then AvlTree.balance x.2.2 x.2.1.key x.2.1.val x.2.1.right
    else AvlTree.balance x.2.1.right x.2.1.key x.2.1.val x.2.2)

omit [Inhabited V] in
theorem AvlTree.Fits.bounds {N : ℕ} {s t : AvlTree V} (h : AvlTree.Fits N s t) (hs : s.isNil = false) :
    (t.Avl ∧ t.ht ≤ N + 1) ∧ s.right.Avl ∧ s.right.ht ≤ N + 1 := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  have h6 := AvlTree.len_add_le_top s H
  cases s with
  | nil => simp [AvlTree.isNil] at hs
  | node s d k v r =>
    obtain ⟨g1, g2, g3, -⟩ := h1
    simp only [AvlTree.len] at h6
    exact ⟨⟨h2, by omega⟩, g1, by change r.ht ≤ N + 1; omega⟩

theorem AvlTree.Fits.step {N : ℕ} {s t : AvlTree V} (h : AvlTree.Fits N s t) (hs : s.isNil = false) :
    AvlTree.Fits N (AvlTree.upStep (N, s, t)).1 (AvlTree.upStep (N, s, t)).2 := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  cases s with
  | nil => simp [AvlTree.isNil] at hs
  | node s d k v r =>
    obtain ⟨g1, g2, g3, g4⟩ := h1
    obtain ⟨-, e2, e3, e4⟩ := AvlTree.step_spec d k v h2 g1 h3 h4 g2 g3
    exact ⟨_, g4, e2, e3, e4, h5⟩

theorem AvlTree.computes_zip : Computes (Layout.treeGhost.prod (B.avlTree.prod B.avlTree))
    (B.avlTree.prod B.avlTree)
    (fun x => (AvlTree.nil, AvlTree.zip x.2.1 x.2.2)) (fun x => AvlTree.Fits x.1 x.2.1 x.2.2) (fun x => x.1)
    (fun x => x.2.1.len + 1) := by
  refine Computes.loop (go := fun x => !x.2.1.isNil) (f := AvlTree.upStep) (t := fun _ => 0)
    (TreeFast.id _ _ _).snd.fst.isNil.not ?_ ?_ ?_ ?_
  · have hid := TreeFast.id (Layout.treeGhost.prod (B.avlTree.prod B.avlTree))
      (fun x => AvlTree.Fits x.1 x.2.1 x.2.2 ∧ (!x.2.1.isNil) = true) fun x => x.1
    have hs := hid.snd.fst
    have ht := hid.snd.snd
    have hn : ∀ x : ℕ × AvlTree V × AvlTree V, (AvlTree.Fits x.1 x.2.1 x.2.2 ∧ (!x.2.1.isNil) = true) →
        x.2.1.isNil = false := fun x hx => by simpa using hx.2
    refine hs.left.pair ((hs.ht.eq (TreeFast.natConst 0)).ite ?_ ?_)
    · exact TreeFast.balance (ht.sub fun _ h => h.1) (hs.key.sub fun _ h => h.1)
        ((hs.val hn).sub fun _ h => h.1) (hs.right.sub fun _ h => h.1) 1
        (fun x hx => (hx.1.1.bounds (hn x hx.1)).1) fun x hx => (hx.1.1.bounds (hn x hx.1)).2
    · exact TreeFast.balance (hs.right.sub fun _ h => h.1) (hs.key.sub fun _ h => h.1)
        ((hs.val hn).sub fun _ h => h.1) (ht.sub fun _ h => h.1) 1
        (fun x hx => (hx.1.1.bounds (hn x hx.1)).2) fun x hx => (hx.1.1.bounds (hn x hx.1)).1
  · exact fun x hx hg => ⟨AvlTree.Fits.step hx (by simpa using hg), le_rfl⟩
  · rintro ⟨N, s, t⟩ - hg
    cases s with
    | nil => exact ⟨rfl, le_rfl⟩
    | node => simp [AvlTree.isNil] at hg
  · rintro ⟨N, s, t⟩ - hg
    cases s with
    | nil => simp [AvlTree.isNil] at hg
    | node s d k v r =>
      refine ⟨rfl, ?_⟩
      change 0 + 1 + (s.len + 1) ≤ s.len + 1 + 1
      omega

theorem TreeLog.zip {s t : X → AvlTree V} (hs : TreeFast A B.avlTree s dom size) (ht : TreeFast A
    B.avlTree t dom size)
    (h : ∀ x, dom x → AvlTree.Fits (size x) (s x) (t x)) :
    TreeLog A B.avlTree (fun x => AvlTree.zip (s x) (t x)) dom size := by
  have h1 := Computes.comp (F := fun x => (size x, s x, t x)) (AvlTree.computes_zip (B := B))
    ((TreeFast.ghost size).pair (hs.pair ht)) h fun _ _ => le_rfl
  have h2 := Computes.comp (B := B.avlTree.prod B.avlTree) (C := B.avlTree) (G := Prod.snd)
    (dom' := fun _ => True) (size' := fun _ => 0) (TreeFast.id _ _ _).snd h1 (fun _ _ => trivial)
    fun _ _ => Nat.zero_le _
  refine h2.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => ?_
  obtain ⟨H, -, -, -, -, h5⟩ := h x hx
  have := AvlTree.len_add_le_top (s x) H
  dsimp only
  omega

/-! ## The way down -/

omit [Inhabited V] in
/-- The number of nodes on a longest way down. -/
def AvlTree.depth : AvlTree V → ℕ
  | nil => 0
  | node l _ _ _ r => max l.depth r.depth + 1

omit [Inhabited V] in
theorem AvlTree.Avl.depth_le {t : AvlTree V} (ht : t.Avl) : t.depth ≤ t.ht := by
  induction t with
  | nil => exact le_rfl
  | node l h k v r ihl ihr =>
    obtain ⟨h1, h2, h3, -, -⟩ := ht
    have := ihl h1
    have := ihr h2
    simp only [AvlTree.depth, AvlTree.ht_node]
    omega

/-- One step down to the key `x.1`. -/
def AvlTree.downStep (x : ℕ × AvlTree V × AvlTree V) : AvlTree V × AvlTree V :=
  if decide (x.1 < x.2.2.key) then
    (.node x.2.1 0 x.2.2.key x.2.2.val x.2.2.right, x.2.2.left)
  else (.node x.2.1 1 x.2.2.key x.2.2.val x.2.2.left, x.2.2.right)

theorem AvlTree.computes_descend : Computes (Layout.nat.prod (B.avlTree.prod B.avlTree)) (B.avlTree.prod
    B.avlTree)
    (fun x => AvlTree.descend x.1 x.2.1 x.2.2) (fun _ => True) (fun _ => 0) (fun x => x.2.2.depth + 1) := by
  have hid := fun dom => TreeFast.id (Layout.nat.prod (B.avlTree.prod B.avlTree)) dom fun _ => 0
  refine Computes.loop (go := fun x => !x.2.2.isNil && !decide (x.2.2.key = x.1)) (f := AvlTree.downStep)
    (t := fun _ => 0) ?_ ?_ ?_ ?_ ?_
  · exact (hid _).snd.snd.isNil.not.and ((hid _).snd.snd.key.eq (hid _).fst).not
  · refine ((hid _).fst.lt (hid _).snd.snd.key).ite ?_ ?_
    · refine (TreeFast.node (hid _).snd.fst (TreeFast.natConst 0) (hid _).snd.snd.key ((hid _).snd.snd.val ?_)
        (hid _).snd.snd.right).pair (hid _).snd.snd.left
      rintro x ⟨⟨-, h⟩, -⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.1
    · refine (TreeFast.node (hid _).snd.fst (TreeFast.natConst 1) (hid _).snd.snd.key ((hid _).snd.snd.val ?_)
        (hid _).snd.snd.left).pair (hid _).snd.snd.right
      rintro x ⟨⟨-, h⟩, -⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.1
  · exact fun _ _ _ => ⟨trivial, le_rfl⟩
  · rintro ⟨x, s, t⟩ - hg
    cases t with
    | nil => exact ⟨rfl, le_rfl⟩
    | node l h k v r =>
      have hk : k = x := by
        by_contra h
        simp [AvlTree.isNil, AvlTree.key, h] at hg
      subst hk
      exact ⟨by simp [AvlTree.descend], Nat.succ_le_succ (Nat.zero_le _)⟩
  · rintro ⟨x, s, t⟩ - hg
    cases t with
    | nil => simp [AvlTree.isNil] at hg
    | node l h k v r =>
      have hk : ¬k = x := by
        intro h
        simp [AvlTree.isNil, AvlTree.key, h] at hg
      simp only [AvlTree.downStep, decide_eq_true_eq]
      simp only [AvlTree.descend, AvlTree.key, AvlTree.val, AvlTree.left, AvlTree.right, AvlTree.depth]
      by_cases h1 : x < k
      · simp only [h1, ite_true]
        exact ⟨trivial, by omega⟩
      · have h2 : k < x := by omega
        simp only [h1, h2, ite_true, ite_false]
        exact ⟨trivial, by omega⟩

theorem TreeLog.descend {k : X → ℕ} {t : X → AvlTree V} (hk : TreeFast A .nat k dom size)
    (ht : TreeFast A B.avlTree t dom size) (h : ∀ x, dom x → (t x).Avl ∧ (t x).ht ≤ size x) :
    TreeLog A (B.avlTree.prod B.avlTree) (fun x => AvlTree.descend (k x) .nil (t x)) dom size := by
  have h1 := Computes.comp (F := fun x => (k x, AvlTree.nil, t x)) (AvlTree.computes_descend (B := B))
    (hk.pair (TreeFast.nil.pair ht)) (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  refine h1.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => ?_
  have := (h x hx).1.depth_le
  have := (h x hx).2
  dsimp only
  omega

theorem AvlTree.computes_descendMin : Computes (Layout.unit.prod (B.avlTree.prod B.avlTree))
    (B.avlTree.prod B.avlTree)
    (fun x => AvlTree.descendMin x.2.1 x.2.2) (fun _ => True) (fun _ => 0) (fun x => x.2.2.depth + 1) := by
  have hid := fun dom => TreeFast.id (Layout.unit.prod (B.avlTree.prod B.avlTree)) dom fun _ => 0
  refine Computes.loop (go := fun x => !x.2.2.isNil && !x.2.2.left.isNil)
    (f := fun x => (.node x.2.1 0 x.2.2.key x.2.2.val x.2.2.right, x.2.2.left))
    (t := fun _ => 0) ?_ ?_ ?_ ?_ ?_
  · exact (hid _).snd.snd.isNil.not.and (hid _).snd.snd.left.isNil.not
  · refine (TreeFast.node (hid _).snd.fst (TreeFast.natConst 0) (hid _).snd.snd.key ((hid _).snd.snd.val ?_)
      (hid _).snd.snd.right).pair (hid _).snd.snd.left
    rintro x ⟨-, h⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1
  · exact fun _ _ _ => ⟨trivial, le_rfl⟩
  · rintro ⟨x, s, t⟩ - hg
    cases t with
    | nil => exact ⟨rfl, le_rfl⟩
    | node l h k v r =>
      have hk : l.isNil = true := by simpa [AvlTree.isNil, AvlTree.left] using hg
      exact ⟨by simp [AvlTree.descendMin, hk], Nat.succ_le_succ (Nat.zero_le _)⟩
  · rintro ⟨x, s, t⟩ - hg
    cases t with
    | nil => simp [AvlTree.isNil] at hg
    | node l h k v r =>
      have hk : l.isNil = false := by simpa [AvlTree.isNil, AvlTree.left] using hg
      refine ⟨by simp [AvlTree.descendMin, hk, AvlTree.key, AvlTree.val, AvlTree.left, AvlTree.right], ?_⟩
      change 0 + 1 + (l.depth + 1) ≤ max l.depth r.depth + 1 + 1
      omega

theorem TreeLog.descendMin {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size)
    (h : ∀ x, dom x → (t x).Avl ∧ (t x).ht ≤ size x) :
    TreeLog A (B.avlTree.prod B.avlTree) (fun x => AvlTree.descendMin .nil (t x)) dom size := by
  have hu : TreeFast A .unit (fun _ => ()) dom size :=
    Computes.const (B := .unit) () Fin.elim0 (fun _ => trivial) dom size
  have h1 := Computes.comp (F := fun x => ((), AvlTree.nil, t x)) (AvlTree.computes_descendMin (B := B))
    (hu.pair (TreeFast.nil.pair ht)) (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  refine h1.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => ?_
  have := (h x hx).1.depth_le
  have := (h x hx).2
  dsimp only
  omega

/-! ## The operations -/

theorem TreeLog.insert {t : X → AvlTree V} {k : X → ℕ} {v : X → V} (ht : TreeFast A B.avlTree t dom size)
    (hk : TreeFast A .nat k dom size) (hv : TreeFast A B v dom size)
    (h : ∀ x, dom x → (t x).Avl ∧ (t x).ht ≤ size x) :
    TreeLog A B.avlTree (fun x => AvlTree.insert (t x) (k x) (v x)) dom size := by
  let S := B.avlTree.prod B.avlTree
  let dom' : X × AvlTree V × AvlTree V → Prop := fun y => dom y.1 ∧ y.2 = AvlTree.descend (k y.1) .nil (t y.1)
  have hp : TreeFast (A.prod S) S (fun y => y.2) dom' fun y => size y.1 := (TreeFast.id _ _ _).snd
  refine TreeLog.bind (G := fun y => AvlTree.zip y.2.1 (AvlTree.setRoot y.2.2 (k y.1) (v y.1))) (dom' := dom')
    (TreeLog.descend hk ht h) ?_ fun x hx => ⟨hx, rfl⟩
  refine TreeLog.zip (s := fun y : X × AvlTree V × AvlTree V => y.2.1)
    (t := fun y => AvlTree.setRoot y.2.2 (k y.1) (v y.1)) hp.fst ?_ ?_
  · refine hp.snd.isNil.ite ?_ ?_
    · exact (TreeFast.mk 0 TreeFast.nil (hk.lift fun _ h => h.1.1) (hv.lift fun _ h => h.1.1) TreeFast.nil
        (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _)
    · exact TreeFast.node (hp.snd.left.sub fun _ h => h.1) (hp.snd.ht.sub fun _ h => h.1)
        (hk.lift fun _ h => h.1.1) (hv.lift fun _ h => h.1.1) (hp.snd.right.sub fun _ h => h.1)
  · rintro ⟨x, p⟩ ⟨hx, hp⟩
    dsimp only at hx hp ⊢
    subst hp
    obtain ⟨h1, h2, h3⟩ := AvlTree.descend_ctx (k x) (h x hx).1
    obtain ⟨g1, g2, g3, -⟩ := AvlTree.setRoot_spec (k x) (v x) h1
    exact ⟨_, h2, g1, g2, g3, h3.le.trans (h x hx).2⟩

theorem TreeLog.eraseRoot {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size)
    (h : ∀ x, dom x → (t x).Avl ∧ (t x).ht ≤ size x) :
    TreeLog A B.avlTree (fun x => AvlTree.eraseRoot (t x)) dom size := by
  let S := B.avlTree.prod B.avlTree
  let dom₁ : X → Prop := fun x => dom x ∧ (t x).right.isNil = false
  have hr : ∀ x, dom₁ x → (t x).right.Avl ∧ (t x).right.ht ≤ size x ∧ (t x).right ≠ .nil :=
    fun x hx => ⟨(h x hx.1).1.right, (h x hx.1).1.right_le.trans (h x hx.1).2, fun e => by
      have := hx.2
      rw [e] at this
      simp [AvlTree.isNil] at this⟩
  refine TreeLog.ite ht.right.isNil (ht.left.sub fun _ h => h.1).log ?_
  -- The least key on the right
  let dom₂ : X × AvlTree V × AvlTree V → Prop := fun y => dom₁ y.1 ∧ y.2 = AvlTree.descendMin .nil (t
      y.1).right
  have hp : TreeFast (A.prod S) S (fun y => y.2) dom₂ fun y => size y.1 := (TreeFast.id _ _ _).snd
  refine TreeLog.bind (dom' := dom₂)
    (G := fun y => AvlTree.balance (t y.1).left y.2.2.key y.2.2.val (AvlTree.zip y.2.1 y.2.2.right))
    (TreeLog.descendMin (ht.right.sub fun _ h => h.1) fun x hx => ⟨(hr x hx).1, (hr x hx).2.1⟩) ?_
    fun x hx => ⟨hx, rfl⟩
  -- The right child without its least key
  let dom₃ : (X × AvlTree V × AvlTree V) × AvlTree V → Prop := fun z =>
    dom₂ z.1 ∧ z.2 = AvlTree.zip z.1.2.1 z.1.2.2.right
  have hid := TreeFast.id ((A.prod S).prod B.avlTree) dom₃ fun z => size z.1.1
  have ht₃ : TreeFast ((A.prod S).prod B.avlTree) B.avlTree (fun z => t z.1.1) dom₃ fun z => size z.1.1 :=
    Computes.comp ht hid.fst.fst (fun _ h => h.1.1.1) fun _ _ => le_rfl
  refine TreeLog.bind (dom' := dom₃)
    (G := fun z => AvlTree.balance (t z.1.1).left z.1.2.2.key z.1.2.2.val z.2)
    (TreeLog.zip hp.fst hp.snd.right ?_) (TreeFast.log (TreeFast.balance
      (l := fun z : (X × AvlTree V × AvlTree V) × AvlTree V => (t z.1.1).left) (k := fun z =>
          z.1.2.2.key) (v := fun z => z.1.2.2.val) (r := fun z => z.2) ht₃.left
      hid.fst.snd.snd.key (hid.fst.snd.snd.val ?_) hid.snd 1 ?_ ?_)) fun y hy => ⟨hy, rfl⟩
  · rintro ⟨x, p⟩ ⟨hx, hp⟩
    dsimp only at hx hp ⊢
    subst hp
    obtain ⟨-, g2, g3, g4, g5, -⟩ := AvlTree.zip_descendMin (hr x hx).1 (hr x hx).2.2
    exact ⟨_, g3, g2, by omega, by omega, g4.le.trans (hr x hx).2.1⟩
  · rintro ⟨⟨x, p⟩, r⟩ ⟨⟨hx, hp⟩, -⟩
    obtain ⟨g1, -⟩ := AvlTree.zip_descendMin (hr x hx).1 (hr x hx).2.2
    dsimp only at hp ⊢
    rw [hp]
    generalize (AvlTree.descendMin .nil (t x).right).2 = q at g1 ⊢
    cases q with
    | nil => exact absurd rfl g1
    | node => rfl
  · rintro ⟨⟨x, p⟩, r⟩ ⟨⟨hx, -⟩, -⟩
    exact ⟨(h x hx.1).1.left, ((h x hx.1).1.left_le.trans (h x hx.1).2).trans (Nat.le_succ _)⟩
  · rintro ⟨⟨x, p⟩, r⟩ ⟨⟨hx, hp⟩, hr'⟩
    obtain ⟨-, -, -, -, -, -, g7, g8, -⟩ := AvlTree.zip_descendMin (hr x hx).1 (hr x hx).2.2
    dsimp only at hp hr' ⊢
    rw [hr', hp]
    exact ⟨g7, g8.trans (Nat.succ_le_succ (hr x hx).2.1)⟩

theorem TreeLog.erase {t : X → AvlTree V} {k : X → ℕ} (ht : TreeFast A B.avlTree t dom size)
    (hk : TreeFast A .nat k dom size) (h : ∀ x, dom x → (t x).Avl ∧ (t x).ht ≤ size x) :
    TreeLog A B.avlTree (fun x => AvlTree.erase (t x) (k x)) dom size := by
  let S := B.avlTree.prod B.avlTree
  let dom₁ : X × AvlTree V × AvlTree V → Prop := fun y => dom y.1 ∧ y.2 = AvlTree.descend (k y.1) .nil (t y.1)
  have hp : TreeFast (A.prod S) S (fun y => y.2) dom₁ fun y => size y.1 := (TreeFast.id _ _ _).snd
  refine TreeLog.bind (G := fun y => AvlTree.zip y.2.1 (AvlTree.eraseRoot y.2.2)) (dom' := dom₁)
    (TreeLog.descend hk ht h) ?_ fun x hx => ⟨hx, rfl⟩
  let dom₂ : (X × AvlTree V × AvlTree V) × AvlTree V → Prop := fun z =>
    dom₁ z.1 ∧ z.2 = AvlTree.eraseRoot z.1.2.2
  have hid := TreeFast.id ((A.prod S).prod B.avlTree) dom₂ fun z => size z.1.1
  refine TreeLog.bind (G := fun z => AvlTree.zip z.1.2.1 z.2) (dom' := dom₂) (TreeLog.eraseRoot hp.snd ?_)
    (TreeLog.zip (s := fun z : (X × AvlTree V × AvlTree V) × AvlTree V => z.1.2.1) (t := fun z => z.2)
        hid.fst.snd.fst hid.snd ?_) fun y hy => ⟨hy, rfl⟩
  · rintro ⟨x, p⟩ ⟨hx, hp⟩
    dsimp only at hx hp ⊢
    subst hp
    obtain ⟨h1, h2, h3⟩ := AvlTree.descend_ctx (k x) (h x hx).1
    have := AvlTree.len_add_le_top (AvlTree.descend (k x) .nil (t x)).1 (AvlTree.descend (k x) .nil (t
        x)).2.ht
    have := (h x hx).2
    exact ⟨h1, by omega⟩
  · rintro ⟨⟨x, p⟩, r⟩ ⟨⟨hx, hp⟩, hr⟩
    dsimp only at hp hr ⊢
    subst hr hp
    obtain ⟨h1, h2, h3⟩ := AvlTree.descend_ctx (k x) (h x hx).1
    obtain ⟨g1, g2, g3, -⟩ := AvlTree.eraseRoot_spec h1
    exact ⟨_, h2, g1, g2, g3, h3.le.trans (h x hx).2⟩

theorem TreeFast.rootVal {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) :
    TreeFast A B.option (fun x => (t x).rootVal) dom size :=
  (ht.isNil.ite TreeFast.none (((ht.sub fun _ h => h.1).val fun _ h => h.2).some)).mono (fun _ h => h)
    fun x _ => by cases t x <;> rfl

theorem TreeFast.rootPair {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) :
    TreeFast A (Layout.prod .nat B).option (fun x => (t x).rootPair) dom size :=
  (ht.isNil.ite TreeFast.none (((ht.key.sub fun _ h => h.1).pair
    ((ht.sub fun _ h => h.1).val fun _ h => h.2)).some)).mono (fun _ h => h)
    fun x _ => by cases t x <;> rfl

theorem TreeLog.find {t : X → AvlTree V} {k : X → ℕ} (ht : TreeFast A B.avlTree t dom size)
    (hk : TreeFast A .nat k dom size) (h : ∀ x, dom x → (t x).Avl ∧ (t x).ht ≤ size x) :
    TreeLog A B.option (fun x => (AvlTree.descend (k x) .nil (t x)).2.rootVal) dom size :=
  TreeLog.bind (G := fun y => y.2.2.rootVal) (dom' := fun _ => True) (TreeLog.descend hk ht h)
    (TreeFast.id _ _ _).snd.snd.rootVal.log fun _ _ => trivial

theorem TreeLog.head {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size)
    (h : ∀ x, dom x → (t x).Avl ∧ (t x).ht ≤ size x) :
    TreeLog A (Layout.prod .nat B).option (fun x => (AvlTree.descendMin .nil (t x)).2.rootPair) dom size :=
  TreeLog.bind (G := fun y => y.2.2.rootPair) (dom' := fun _ => True) (TreeLog.descendMin ht h)
    (TreeFast.id _ _ _).snd.snd.rootPair.log fun _ _ => trivial

end MinCostFlowRandomizedNearLinear
