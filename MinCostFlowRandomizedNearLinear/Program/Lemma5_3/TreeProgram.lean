module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Loops
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Paths

/-!
# Lemma 5.3: the program that reads the tests off one tree
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

theorem length_up_le (par : List (Option ℕ)) : ∀ k o, (up par k o).length ≤ k
  | 0, _ => le_rfl
  | _ + 1, none => Nat.zero_le _
  | k + 1, some _ => Nat.succ_le_succ (length_up_le par k _)

theorem length_nodePath_le (κ : ℕ) (par : List (Option ℕ)) (v : ℕ) : (nodePath κ par v).length ≤ κ + 1 := by
  rw [nodePath_eq]
  exact length_up_le _ _ _

/-- Going up from a leaf takes `O(κ)` word operations. -/
theorem computes_nodePath : Computes ((Layout.nat.prod Layout.nat.option.list).prod .nat) Layout.nat.list
    (fun x => nodePath x.1.1 x.1.2 x.2) (fun _ => True) (fun _ => 0) (fun x => x.1.1 + 1) := by
  let S : Layout (Option ℕ × List ℕ) := Layout.nat.option.prod Layout.nat.chain
  let Y : Type := ((ℕ × List (Option ℕ)) × ℕ) × (Option ℕ × List ℕ) × ℕ
  have hstep : Computes (((Layout.nat.prod Layout.nat.option.list).prod .nat).prod (S.prod .nat)) S
      (fun y : Y => pathStep y.1.1.2 y.2.1) (fun y : Y => True ∧ ∃ _ : List ℕ, True) (fun _ => 0)
      (fun _ => 0) := by
    have h0 := self (A := ((Layout.nat.prod Layout.nat.option.list).prod .nat).prod (S.prod .nat))
      (dom := fun y : Y => True ∧ ∃ _ : List ℕ, True) (size := fun _ => 0) (T := fun _ => 0)
    have hs := fst (snd h0)
    have ho : Computes _ Layout.nat.option (fun y : Y => y.2.1.1) _ _ _ := fst hs
    have hx : Computes _ .nat (fun y : Y => y.2.1.1.getD 0) _ _ _ := getD ho fun _ => natConst 0
    have hp : Computes _ Layout.nat.option.list (fun y : Y => y.1.1.2) _ _ _ := snd (fst (fst h0))
    refine branch (isSome ho) (pair (getDSafe (sub hp fun _ h => h.1) (sub hx fun _ h => h.1)
      fun _ => noneConst) ?_) (sub hs fun _ h => h.1)
    exact sub (app₀ (F := fun y : Y => (y.2.1.1.getD 0, y.2.1.2)) (G := fun y : ℕ × List ℕ => y.1 :: y.2)
      (.push .nat _) (pair hx (snd hs)) fun _ _ => trivial) fun _ h => h.1
  have hloop := foldl (S := S) (B := .nat) (T := fun x : (ℕ × List (Option ℕ)) × ℕ => x.1.1 + 1)
    (l := fun x : (ℕ × List (Option ℕ)) × ℕ => List.range (x.1.1 + 1))
    (s₀ := fun x : (ℕ × List (Option ℕ)) × ℕ => (some x.2, []))
    (f := fun y : Y => pathStep y.1.1.2 y.2.1) (dom := fun _ => True) (size := fun _ => 0)
    (congr (append (range (n := fun x : (ℕ × List (Option ℕ)) × ℕ => x.1.1) (fst (fst self)) 1
      fun x _ => by omega) (single (fst (fst self))) 1 fun x _ => by simp) (fun _ h => h)
      fun x _ => List.range_succ)
    (pair (toSome (snd self)) (fast (.nilChain _ _ _ _))) (fun _ _ _ => True) (fun _ _ l => l.length)
    (sub hstep fun _ _ => ⟨trivial, [], trivial⟩) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => by simp; omega) 1 fun x _ => by simp
  exact finish (l := fun x : (ℕ × List (Option ℕ)) × ℕ => ((List.range (x.1.1 + 1)).foldl
    (fun s _ => pathStep x.1.2 s) (some x.2, [])).2) (snd hloop) 1 fun x _ => by
      have h := length_nodePath_le x.1.1 x.1.2 x.2
      unfold nodePath at h
      rw [List.length_reverse] at h
      omega

/-- The input of `treeTests`. -/
abbrev TreeIn : Type := (ℕ × List ℕ) × List (Option ℕ)

/-- How the input of `treeTests` is stored. -/
abbrev treeIn : Layout TreeIn := (Layout.nat.prod Layout.nat.list).prod Layout.nat.option.list

/-- The number of pairs of a node and a leaf below it, and the number of nodes. -/
def treeWork (x : TreeIn) : ℕ := x.1.2.length * (x.1.1 + 2) + x.2.length

/-- The pairs of a node and a leaf below it. -/
def treePairs (x : TreeIn) : List (ℕ × ℕ) :=
  (List.range x.1.2.length).flatMap fun v => (nodePath x.1.1 x.2 v).map fun a => (a, x.1.2.getD v 0)

theorem length_treePairs (x : TreeIn) : (treePairs x).length ≤ x.1.2.length * (x.1.1 + 1) := by
  rw [treePairs, length_flatMap_eq]
  refine (sum_map_le fun v _ => ?_).trans_eq (by rw [List.length_range])
  rw [List.length_map]
  exact length_nodePath_le _ _ _

theorem computes_treePairs : Computes treeIn (Layout.nat.prod .nat).list treePairs (fun _ => True)
    (fun _ => 0) treeWork := by
  have hw : ∀ x : TreeIn, x.1.2.length * (x.1.1 + 2) = x.1.2.length * (x.1.1 + 1) + x.1.2.length :=
    fun x => by ring
  refine flatMap (B := .nat) (l := fun x : TreeIn => List.range x.1.2.length)
    (f := fun y : TreeIn × ℕ => (nodePath y.1.1.1 y.1.2 y.2).map fun a => (a, y.1.1.2.getD y.2 0))
    (t := fun y => y.1.1.1 + 1) (range (length (snd (fst self))) 1 fun x _ => ?_) ?_ 1 (fun x _ => ?_)
    fun x _ => ?_
  · have := hw x
    unfold treeWork
    omega
  · have h0 := self (A := treeIn.prod .nat) (dom := fun y : TreeIn × ℕ => True ∧ y.2 ∈ List.range y.1.1.2.length)
      (size := fun _ => 0) (T := fun y => y.1.1.1 + 1)
    refine mapCtx (B := .nat) (l := fun y : TreeIn × ℕ => nodePath y.1.1.1 y.1.2 y.2)
      (ctx := fun y : TreeIn × ℕ => y.1.1.2.getD y.2 0)
      (f := fun z : ((TreeIn × ℕ) × ℕ) × ℕ => (z.2, z.1.2)) (t := fun _ => 0)
      (getDSafe (snd (fst (fst h0))) (snd h0) fun _ => natConst 0)
      (app (F := fun y : TreeIn × ℕ => ((y.1.1.1, y.1.2), y.2)) computes_nodePath
        (pair (pair (fst (fst (fst h0))) (snd (fst h0))) (snd h0)) 1 fun y _ =>
          ⟨trivial, Nat.zero_le _, by dsimp only; omega⟩)
      (pair (snd self) (snd (fst self))) 1 fun y _ => ?_
    refine (sum_map_le (c := 1) fun _ _ => le_rfl).trans ?_
    have := length_nodePath_le y.1.1.1 y.1.2 y.2
    omega
  · refine (sum_map_le (c := x.1.1 + 2) fun _ _ => le_rfl).trans ?_
    rw [List.length_range]
    unfold treeWork
    omega
  · have h1 := length_treePairs x
    rw [treePairs, length_flatMap_eq] at h1
    have h2 := hw x
    unfold treeWork
    refine h1.trans ?_
    omega

theorem length_treeTests_le (κ : ℕ) (vs : List ℕ) (par : List (Option ℕ)) :
    (treeTests κ vs par).length ≤ par.length :=
  (List.length_filterMap_le _ _).trans_eq List.length_range

/-- All tests of a tree have together at most `(κ + 1)` entries for each leaf. -/
theorem sum_treeTests_le (κ : ℕ) (vs : List ℕ) (par : List (Option ℕ)) :
    ((treeTests κ vs par).map List.length).sum ≤ vs.length * (κ + 1) := by
  have h : ∀ (l : List ℕ) (c : ℕ → Bool) (g : ℕ → List ℕ),
      ((l.filterMap fun x => if c x then some (g x) else none).map List.length).sum ≤
        (l.map fun x => (g x).length).sum := by
    intro l c g
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.filterMap_cons]
      cases h : c x
      · simp only [Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
        omega
      · simp only [ite_true, List.map_cons, List.sum_cons]
        omega
  refine (h _ (fun x => (par.getD x none).isSome) fun x => (nodeLeaves κ vs par).getD x []).trans ?_
  refine le_trans (le_of_eq ?_) ((sum_values_le (treePairs ((κ, vs), par)) par.length).trans
    (length_treePairs ((κ, vs), par)))
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  rw [nodeLeaves, getD_bucket _ (List.mem_range.mp hx)]
  rfl

/-- The tests of a tree are found in `O(n' κ log n')` word operations. -/
theorem computes_treeTests : Computes treeIn Layout.nat.list.list (fun x => treeTests x.1.1 x.1.2 x.2)
    (fun _ => True) (fun x => Nat.size (treeWork x))
    (fun x => treeWork x * (Nat.size (treeWork x) + 1)) := by
  have hT : ∀ x : TreeIn, treeWork x ≤ treeWork x * (Nat.size (treeWork x) + 1) := fun x =>
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h0 := self (A := treeIn) (dom := fun _ => True) (size := fun x => Nat.size (treeWork x))
    (T := fun x => treeWork x * (Nat.size (treeWork x) + 1))
  have hlen : ∀ x : TreeIn, x.2.length + (treePairs x).length ≤ treeWork x := fun x => by
    have h1 := length_treePairs x
    have h2 : x.1.2.length * (x.1.1 + 2) = x.1.2.length * (x.1.1 + 1) + x.1.2.length := by ring
    unfold treeWork
    omega
  have hpairs : Computes treeIn (Layout.nat.prod .nat).list treePairs (fun _ => True)
      (fun x => Nat.size (treeWork x)) (fun x => treeWork x * (Nat.size (treeWork x) + 1)) :=
    computes_treePairs.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => Nat.zero_le _)
      fun x _ => by have := hT x; omega
  have hleaves : Computes treeIn Layout.nat.list.list (fun x => nodeLeaves x.1.1 x.1.2 x.2) (fun _ => True)
      (fun x => Nat.size (treeWork x)) (fun x => treeWork x * (Nat.size (treeWork x) + 1)) := by
    refine app (F := fun x : TreeIn => (x.2.length, treePairs x)) (computes_bucket .nat)
      (pair (length (snd h0)) hpairs) 1 fun x _ => ⟨trivial, ?_, ?_⟩
    · have := Nat.size_le_size ((Nat.le_add_left _ _).trans (hlen x))
      dsimp only
      omega
    · have h1 := Nat.size_le_size ((Nat.le_add_left _ _).trans (hlen x))
      have h2 := Nat.mul_le_mul (hlen x) (Nat.succ_le_succ h1)
      simp only [Nat.succ_eq_add_one] at h2
      dsimp only
      omega
  refine filterMapCtx (B := .nat) (l := fun x : TreeIn => List.range x.2.length)
    (ctx := fun x : TreeIn => nodeLeaves x.1.1 x.1.2 x.2)
    (f := fun y : (TreeIn × List (List ℕ)) × ℕ =>
      if (y.1.1.2.getD y.2 none).isSome then some (y.1.2.getD y.2 []) else none)
    (t := fun _ => 0) hleaves (range (length (snd h0)) 1 fun x _ => ?_)
    (branch (isSome (getDSafe (snd (fst (fst self))) (snd self) fun _ => noneConst))
      (toSome (getDSafe (snd (fst self)) (snd self) fun _ => nilConst)) noneConst) 1 fun x _ => ?_
  · have h1 := hlen x
    have h2 := hT x
    omega
  · refine (sum_map_le (c := 1) fun _ _ => le_rfl).trans ?_
    rw [List.length_range]
    have h1 := hlen x
    have h2 := hT x
    omega

end TestProgram

end MinCostFlowRandomizedNearLinear
