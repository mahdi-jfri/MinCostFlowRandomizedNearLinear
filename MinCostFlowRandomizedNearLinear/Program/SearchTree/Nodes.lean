module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Fast
public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Operations

/-!
# Helpers for search trees: how trees are stored

A tree is stored like a list of length at most one: the empty tree like the empty list, and a node like the
list with one entry, which has the two children, the height, the key and the value. So the rules for lists
allocate and read nodes.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {V X Y : Type*}

/-- A tree in two registers, an address and the number of nodes at this address, which is `0` or `1`. -/
def AvlTree.Stored (B : Layout V) : AvlTree V → (Fin 2 → ℕ) → Memory.State → Prop
  | nil, v, s => v 1 = 0 ∧ v 0 ≤ s.frontier
  | node l h k x r, v, s => v 1 = 1 ∧ v 0 + (6 + B.words) ≤ s.frontier ∧
      l.Stored B (fun i => s.mem (v 0 + i)) s ∧ r.Stored B (fun i => s.mem (v 0 + (2 + i))) s ∧
      s.mem (v 0 + 4) = h ∧ s.mem (v 0 + 5) = k ∧ B.Holds x (fun i => s.mem (v 0 + (6 + i))) s

/-- How a tree is stored. -/
def Layout.avlTree (B : Layout V) : Layout (AvlTree V) where
  words := 2
  Holds := AvlTree.Stored B
  mono {t v s s'} h hs := by
    induction t generalizing v with
    | nil => exact ⟨h.1, h.2.trans hs.frontier_le⟩
    | node l hh k x r ihl ihr =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      have hm : ∀ i < 6 + B.words, s'.mem (v 0 + i) = s.mem (v 0 + i) := fun i hi =>
        hs.mem_eq _ (by omega)
      refine ⟨h1, h2.trans hs.frontier_le, ?_, ?_, (hm 4 (by omega)).trans h5,
        (hm 5 (by omega)).trans h6, ?_⟩
      · have : (fun i : Fin 2 => s'.mem (v 0 + i)) = fun i : Fin 2 => s.mem (v 0 + i) :=
          funext fun i => hm _ (by omega)
        rw [this]
        exact ihl h3
      · have : (fun i : Fin 2 => s'.mem (v 0 + (2 + i))) = fun i : Fin 2 => s.mem (v 0 + (2 + i)) :=
          funext fun i => hm _ (by omega)
        rw [this]
        exact ihr h4
      · have : (fun i : Fin B.words => s'.mem (v 0 + (6 + i))) =
            fun i : Fin B.words => s.mem (v 0 + (6 + i)) := funext fun i => hm _ (by omega)
        rw [this]
        exact B.mono h7 hs

/-- The parts of a node: the children, the height, the key and the value. -/
abbrev AvlTree.Cell (V : Type*) := AvlTree V × AvlTree V × ℕ × ℕ × V

/-- How a node is stored. -/
abbrev Layout.avlCell (B : Layout V) : Layout (AvlTree.Cell V) :=
  B.avlTree.prod (B.avlTree.prod (.prod .nat (.prod .nat B)))

/-- The node at the root, as a list. -/
def AvlTree.cells : AvlTree V → List (AvlTree.Cell V)
  | nil => []
  | node l h k x r => [(l, r, h, k, x)]

theorem AvlTree.holds_iff (B : Layout V) (t : AvlTree V) (v : Fin 2 → ℕ) (s : Memory.State) :
    B.avlTree.Holds t v s ↔ B.avlCell.list.Holds t.cells v s := by
  cases t with
  | nil =>
    refine ⟨fun h => ⟨h.1, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun h => ⟨h.1, ?_⟩⟩
    · change v 0 + 0 * _ ≤ _
      rw [Nat.zero_mul]
      exact h.2
    · have := h.2.1
      change v 0 + 0 * _ ≤ _ at this
      rwa [Nat.zero_mul] at this
  | node l h k x r =>
    have hw : B.avlCell.words = 6 + B.words := by
      change 2 + (2 + (1 + (1 + B.words))) = _
      omega
    have hcell : B.avlCell.Holds (l, r, h, k, x) (fun j => s.mem (v 0 + 0 * B.avlCell.words + j)) s ↔
        l.Stored B (fun i => s.mem (v 0 + i)) s ∧ r.Stored B (fun i => s.mem (v 0 + (2 + i))) s ∧
        s.mem (v 0 + 4) = h ∧ s.mem (v 0 + 5) = k ∧ B.Holds x (fun i => s.mem (v 0 + (6 + i))) s := by
      have e : (fun i : Fin B.words => s.mem (v 0 + (2 + (2 + (1 + (1 + i)))))) =
          fun i : Fin B.words => s.mem (v 0 + (6 + i)) := by
        funext i
        congr 2
        omega
      rw [Nat.zero_mul, Nat.add_zero, ← e]
      exact Iff.rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, fun i hi => ?_⟩
      · change v 0 + 1 * B.avlCell.words ≤ _
        rw [hw, Nat.one_mul]
        exact h2
      · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
        exact hcell.2 h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, hcell.1 (h3 0 Nat.one_pos)⟩
      change v 0 + 1 * B.avlCell.words ≤ _ at h2
      rwa [hw, Nat.one_mul] at h2

/-- A list with one entry. -/
theorem treeFast_singleton (A : Layout X) (size : X → ℕ) :
    TreeFast A A.list (fun x => [x]) (fun _ => True) size := by
  have h0 : Computes A Layout.nat.list (fun _ => List.range 1) (fun _ => True) size fun _ => 0 + 1 :=
    Computes.comp (F := fun _ => 1) (Computes.range fun _ => 0) (TreeFast.natConst 1) (fun _ _ => trivial)
      fun _ _ => Nat.zero_le _
  have h1 : TreeFast A (A.prod Layout.nat.list) (fun x => (x, List.range 1)) (fun _ => True) size :=
    (TreeFast.id A _ size).pair (h0.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
      fun _ _ => le_rfl)
  have h2 := Computes.map (A := A) (B := .nat) (C := A) (f := Prod.fst) (dom := fun _ => True)
    (TreeFast.fst (TreeFast.id _ _ fun _ => 0)) (fun _ => 0) fun _ _ _ _ => le_rfl
  have h3 := Computes.comp h2 h1 (fun _ _ _ _ => trivial) fun _ _ => Nat.zero_le _
  exact h3.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => le_rfl

namespace TreeFast

variable {A : Layout X} {B : Layout V} {dom : X → Prop} {size : X → ℕ}

/-! ## Making and reading nodes -/

theorem nil : TreeFast A B.avlTree (fun _ => AvlTree.nil) dom size :=
  Computes.const (B := B.avlTree) AvlTree.nil (fun _ => 0) (fun _ => ⟨rfl, Nat.zero_le _⟩) dom size

theorem node {l r : X → AvlTree V} {h k : X → ℕ} {v : X → V} (hl : TreeFast A B.avlTree l dom size)
    (hh : TreeFast A .nat h dom size) (hk : TreeFast A .nat k dom size) (hv : TreeFast A B v dom size)
    (hr : TreeFast A B.avlTree r dom size) :
    TreeFast A B.avlTree (fun x => .node (l x) (h x) (k x) (v x) (r x)) dom size := by
  have h1 : ∀ size', TreeFast B.avlCell B.avlTree (fun c => AvlTree.node c.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
      c.2.1)
      (fun _ => True) size' := fun size' =>
    comp (B := B.avlCell.list) (C := B.avlTree)
      (G := fun l => match l with
        | [] => AvlTree.nil
        | c :: _ => AvlTree.node c.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 c.2.1)
      (dom' := fun l => l.length = 1)
      (fun size'' => Computes.rewire size'' _root_.id fun l v s hl hs => by
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
        exact (AvlTree.holds_iff B _ v s).2 hs)
      (treeFast_singleton B.avlCell size') fun _ _ => rfl
  exact comp (F := fun x => (l x, r x, h x, k x, v x)) h1 (hl.pair (hr.pair (hh.pair (hk.pair hv))))
    fun _ _ => trivial

theorem cells {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) :
    TreeFast A B.avlCell.list (fun x => (t x).cells) dom size :=
  comp (B := B.avlTree) (C := B.avlCell.list) (G := AvlTree.cells) (dom' := fun _ => True)
    (fun size' => Computes.rewire size' _root_.id fun t v s _ h => (AvlTree.holds_iff B t v s).1 h) ht
    fun _ _ => trivial

theorem isNil {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) :
    TreeFast A .bool (fun x => (t x).isNil) dom size :=
  ((comp (dom' := fun _ => True) (Computes.length B.avlCell) ht.cells fun _ _ => trivial).eq
    (natConst 0)).mono (fun _ h => h) fun x _ => by cases t x <;> rfl

variable [Inhabited V]

/-- The parts of a node. -/
theorem root {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) (h0 : ∀ x, dom x → (t x).isNil =
    false) :
    TreeFast A B.avlCell (fun x => ((t x).left, (t x).right, (t x).ht, (t x).key, (t x).val)) dom size := by
  refine (comp (F := fun x => ((t x).cells, 0)) (Computes.get B.avlCell (.nil, .nil, 0, 0, default))
    (ht.cells.pair (natConst 0)) fun x hx => ?_).mono (fun _ h => h) fun x hx => ?_
  · have := h0 x hx
    cases h : t x with
    | nil => simp [h, AvlTree.isNil] at this
    | node => simp [AvlTree.cells]
  · have := h0 x hx
    cases h : t x with
    | nil => simp [h, AvlTree.isNil] at this
    | node => rfl

theorem left {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) :
    TreeFast A B.avlTree (fun x => (t x).left) dom size :=
  (ht.isNil.ite nil ((ht.mono (fun _ h => h.1) fun _ _ => rfl).root fun _ h => h.2).fst).mono
    (fun _ h => h) fun x _ => by cases t x <;> rfl

theorem right {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) :
    TreeFast A B.avlTree (fun x => (t x).right) dom size :=
  (ht.isNil.ite nil ((ht.mono (fun _ h => h.1) fun _ _ => rfl).root fun _ h => h.2).snd.fst).mono
    (fun _ h => h) fun x _ => by cases t x <;> rfl

theorem ht {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) :
    TreeFast A .nat (fun x => (t x).ht) dom size :=
  (ht.isNil.ite (natConst 0)
    ((ht.mono (fun _ h => h.1) fun _ _ => rfl).root fun _ h => h.2).snd.snd.fst).mono
    (fun _ h => h) fun x _ => by cases t x <;> rfl

theorem key {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) :
    TreeFast A .nat (fun x => (t x).key) dom size :=
  (ht.isNil.ite (natConst 0)
    ((ht.mono (fun _ h => h.1) fun _ _ => rfl).root fun _ h => h.2).snd.snd.snd.fst).mono
    (fun _ h => h) fun x _ => by cases t x <;> rfl

theorem val {t : X → AvlTree V} (ht : TreeFast A B.avlTree t dom size) (h0 : ∀ x, dom x → (t x).isNil =
    false) :
    TreeFast A B (fun x => (t x).val) dom size :=
  (ht.root h0).snd.snd.snd.snd

/-! ## Optional objects -/

theorem none {C : Layout Y} : TreeFast A C.option (fun _ => none) dom size :=
  Computes.const (B := C.option) Option.none (fun _ => 0)
    (fun s => ⟨rfl, fun y hy => by simp at hy⟩) dom size

theorem some {C : Layout Y} {F : X → Y} (hF : TreeFast A C F dom size) :
    TreeFast A C.option (fun x => some (F x)) dom size := by
  refine comp (B := C.prod .nat) (C := C.option) (F := fun x => (F x, 1))
    (G := fun p => Option.some p.1) (dom' := fun p => p.2 = 1) (fun size' => ?_)
    (hF.pair (natConst 1)) fun _ _ => rfl
  exact Computes.rewire size' (A := C.prod .nat) (B := C.option) _root_.id fun p v s hp h =>
    ⟨h.2.trans hp, fun y hy => by cases hy; exact h.1⟩

end TreeFast
end MinCostFlowRandomizedNearLinear
