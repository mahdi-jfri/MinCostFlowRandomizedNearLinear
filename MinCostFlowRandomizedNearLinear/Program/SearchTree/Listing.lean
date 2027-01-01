module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Programs

/-!
# Helpers for search trees: the program that lists all keys

The program makes the passes of `AvlTree.passes`: in each pass it maps a function over a list of trees
and puts
the results one after the other. The time of all passes is `AvlTree.passCost`, which is linear.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V X Y : Type*} [Inhabited V]

/-- Two short lists, one after the other. -/
theorem TreeFast.append {A : Layout X} {B : Layout Y} {F G : X → List Y} {dom : X → Prop} {size : X → ℕ}
    (hF : TreeFast A B.list F dom size) (hG : TreeFast A B.list G dom size) (K : ℕ)
    (h : ∀ x, dom x → (F x).length + (G x).length ≤ K) :
    TreeFast A B.list (fun x => F x ++ G x) dom size := by
  have h1 := Computes.comp (F := fun x => (F x, G x)) (Computes.append B fun _ => 0) (hF.pair hG)
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  refine h1.weaken (K + 1) (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))) fun x hx => ?_
  have := h x hx
  dsimp only
  omega

theorem treeFast_expand (B : Layout V) (size : ℕ × AvlTree V → ℕ) : TreeFast (Layout.nat.prod B.avlTree)
    B.avlTree.list
    (fun x => AvlTree.expand x.1 x.2) (fun _ => True) size := by
  have hid := fun dom => TreeFast.id (Layout.nat.prod B.avlTree) dom size
  have single : ∀ {dom : ℕ × AvlTree V → Prop} {F : ℕ × AvlTree V → AvlTree V},
      TreeFast (Layout.nat.prod B.avlTree) B.avlTree F dom size →
      TreeFast (Layout.nat.prod B.avlTree) B.avlTree.list (fun x => [F x]) dom size := fun hF =>
    TreeFast.comp (treeFast_singleton B.avlTree) hF fun _ _ => trivial
  refine (hid _).snd.isNil.ite (single (hid _).snd)
    (TreeFast.ite ((hid _).snd.ht.eq (hid _).fst) ?_ (single (hid _).snd))
  let dom : ℕ × AvlTree V → Prop := fun x => (True ∧ x.2.isNil = false) ∧ decide (x.2.ht = x.1) = true
  have ht : TreeFast (Layout.nat.prod B.avlTree) B.avlTree (fun x => x.2) dom size := (hid _).snd
  have hroot : TreeFast (Layout.nat.prod B.avlTree) B.avlTree (fun x => .node .nil 0 x.2.key x.2.val .nil) dom
      size := TreeFast.node TreeFast.nil (TreeFast.natConst 0) ht.key (ht.val fun _ h => h.1.2) TreeFast.nil
  have h2 : TreeFast (Layout.nat.prod B.avlTree) B.avlTree.list
      (fun x => [AvlTree.node .nil 0 x.2.key x.2.val .nil] ++ [x.2.right]) dom size :=
    (single hroot).append (single ht.right) 2 fun _ _ => le_rfl
  exact (single ht.left).append h2 3 fun _ _ => le_rfl

theorem AvlTree.length_expand_le (g : ℕ) (t : AvlTree V) : (expand g t).length ≤ 3 := by
  unfold expand
  split_ifs <;> simp

theorem AvlTree.length_passes_le (g : ℕ) (l : List (AvlTree V)) : (passes g l).length ≤ passCost g l := by
  induction g generalizing l with
  | zero => exact le_rfl
  | succ g ih => exact (ih _).trans (Nat.le_add_left _ _)

/-- One pass. -/
theorem AvlTree.computes_pass (B : Layout V) : Computes (Layout.unit.prod (Layout.nat.prod B.avlTree.list))
    (Layout.nat.prod B.avlTree.list) (fun x => (x.2.1 - 1, x.2.2.flatMap (AvlTree.expand x.2.1)))
    (fun _ => True) (fun x => x.2.1) (fun x => x.2.2.length) := by
  have hid := TreeFast.id (Layout.unit.prod (Layout.nat.prod B.avlTree.list)) (fun _ => True) fun x => x.2.1
  have h1 : Computes (Layout.unit.prod (Layout.nat.prod B.avlTree.list)) .nat (fun x => x.2.1 - 1)
      (fun _ => True) (fun x => x.2.1) (fun x => x.2.2.length) := by
    have h := Computes.comp (F := fun x : Unit × ℕ × List (AvlTree V) => (x.2.1, 1))
      (size := fun x => x.2.1 + 1) (time := fun _ => 0) computes_sub
      ((hid.snd.fst.pair (TreeFast.natConst 1)).weaken 1 (fun _ h => h) (fun _ _ => rfl)
        (fun _ _ => by omega) fun _ _ => Nat.zero_le _) (fun _ _ => trivial)
      fun x _ => Nat.add_le_add (AvlTree.size_le_self _) (AvlTree.size_le_self _)
    exact h.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => Nat.zero_le _
  have h2 := Computes.map (treeFast_expand B fun _ => 0) (fun _ => 0) fun _ _ _ _ => le_rfl
  have h3 := Computes.comp h2 hid.snd (fun _ _ _ _ => trivial) fun _ _ => Nat.zero_le _
  have h4 := Computes.comp (Computes.flatten B.avlTree fun _ => 0) h3 (fun _ _ => trivial)
    fun _ _ => Nat.zero_le _
  have h5 := Computes.pair h1 h4
  refine h5.weaken 6 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) ?_
  rintro ⟨u, g, l⟩ -
  have e1 : (l.map fun _ => 0 + 1).sum = l.length := by simp
  have e2 : (l.map fun y => AvlTree.expand g y).flatten.length ≤ 3 * l.length := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons t l ih =>
      have := AvlTree.length_expand_le g t
      have := ih (by simp)
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      omega
  dsimp only
  rw [e1, List.length_map]
  omega

theorem AvlTree.computes_passes (B : Layout V) : Computes (Layout.unit.prod (Layout.nat.prod B.avlTree.list))
    (Layout.nat.prod B.avlTree.list) (fun x => (0, AvlTree.passes x.2.1 x.2.2)) (fun _ => True)
    (fun x => x.2.1) (fun x => AvlTree.passCost x.2.1 x.2.2 + x.2.1 + 1) := by
  have hgo : TreeFast (Layout.unit.prod (Layout.nat.prod B.avlTree.list)) .bool
      (fun x => decide (0 < x.2.1)) (fun _ => True) fun x => x.2.1 :=
    (TreeFast.natConst 0).lt (TreeFast.id _ _ _).snd.fst
  refine Computes.loop (t := fun x => x.2.2.length) (hgo.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _
      _ => by omega)
    fun _ _ => Nat.zero_le _) ((AvlTree.computes_pass B).weaken 1 (fun _ _ => trivial) (fun _ _ => rfl)
    (fun _ _ => by omega) fun _ _ => by omega) (fun x _ _ => ⟨trivial, Nat.sub_le _ _⟩) ?_ ?_
  · rintro ⟨u, g, l⟩ - hg
    cases g with
    | zero => exact ⟨rfl, le_rfl⟩
    | succ g => simp at hg
  · rintro ⟨u, g, l⟩ - hg
    cases g with
    | zero => simp at hg
    | succ g =>
      refine ⟨rfl, ?_⟩
      change l.length + 1 + (AvlTree.passCost g (l.flatMap (AvlTree.expand (g + 1))) + g + 1) ≤
        l.length + AvlTree.passCost g (l.flatMap (AvlTree.expand (g + 1))) + (g + 1) + 1
      omega

/-- The program that lists all keys. -/
theorem AvlTree.computes_toList (B : Layout V) : Computes B.avlTree (Layout.prod .nat B).list
    AvlTree.toList AvlTree.Avl
    AvlTree.ht fun t => t.toList.length := by
  have hid := TreeFast.id B.avlTree AvlTree.Avl AvlTree.ht
  have hu : TreeFast B.avlTree .unit (fun _ => ()) AvlTree.Avl AvlTree.ht :=
    Computes.const (B := .unit) () Fin.elim0 (fun _ => trivial) _ _
  have h1 := Computes.comp (F := fun t => ((), t.ht, [t])) (AvlTree.computes_passes B)
    (hu.pair (hid.ht.pair (TreeFast.comp (treeFast_singleton B.avlTree) hid fun _ _ => trivial)))
    (fun _ _ => trivial) fun _ _ => le_rfl
  have hroot : TreeFast (Layout.unit.prod B.avlTree) (Layout.prod .nat B).option (fun x => x.2.rootPair)
      (fun _ => True) fun _ => 0 := (TreeFast.id _ _ _).snd.rootPair
  have h2 := Computes.filterMap hroot (fun _ => 0) fun _ _ _ _ => le_rfl
  have h3 := Computes.comp (F := fun p : ℕ × List (AvlTree V) => ((), p.2)) (dom := fun _ => True) h2
    (TreeFast.pair (Computes.const (B := .unit) () Fin.elim0 (fun _ => trivial) _ _)
      (TreeFast.id (Layout.nat.prod B.avlTree.list) _ fun _ => 0).snd) (fun _ _ _ _ => trivial)
    fun _ _ => Nat.zero_le _
  have h4 := Computes.comp h3 h1 (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  refine h4.weaken 20 (fun _ h => h) (fun t ht => (AvlTree.passes_spec t.ht ht le_rfl).1.symm)
    (fun _ _ => by omega) fun t ht => ?_
  have e1 : ((AvlTree.passes t.ht [t]).map fun _ => 0 + 1).sum = (AvlTree.passes t.ht [t]).length := by simp
  have e2 := AvlTree.length_passes_le t.ht [t]
  have e3 := AvlTree.passCost_le ht
  have e4 := (AvlTree.passes_spec t.ht ht le_rfl).2
  dsimp only
  rw [e1]
  omega

end MinCostFlowRandomizedNearLinear
