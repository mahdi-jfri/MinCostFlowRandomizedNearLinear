module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.ComponentProgram
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Estimate
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.TreeProgram

/-!
# Lemma 5.3: the whole program and its running time

"The algorithm of Lemma 8.29 takes `O(m σ κ⁴ Q₀) = O(σ κ^9)` word operations on every component. The sizes
of the components add up to at most `σ`."
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

/-! ## Sums over the components -/

theorem sum_range_getD {Y : Type*} (l : List Y) (d : Y) (g : Y → ℕ) {n : ℕ} (hn : l.length = n) :
    ((List.range n).map fun j => g (l.getD j d)).sum = (l.map g).sum := by
  subst hn
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  have hi : i < l.length := by simpa using h2
  simp [List.getD_eq_getElem?_getD, hi]

/-- The size of the component `c`. -/
def compSize (X : TestInput) (c : ℕ) : ℕ :=
  ((comps X).getD c []).length + ((compEdges X).getD c []).length

theorem sum_map_add (l : List ℕ) (f g : ℕ → ℕ) :
    (l.map fun c => f c + g c).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- "The sizes of the components add up to at most `σ`." -/
theorem sum_compSize_le (X : TestInput) :
    ((List.range X.G.n).map (compSize X)).sum ≤ X.G.n + X.G.m := by
  have h1 := sum_range_getD (comps X) [] List.length (length_comps X)
  have h2 := sum_range_getD (compEdges X) [] List.length (n := X.G.n) (by simp [compEdges])
  have h3 := sum_map_add (List.range X.G.n) (fun c => ((comps X).getD c []).length)
    fun c => ((compEdges X).getD c []).length
  change ((List.range X.G.n).map fun c => _ + _).sum ≤ _
  rw [h3, h1, h2]
  exact Nat.add_le_add (sum_comps_le X) (sum_compEdges_le X)

theorem compSize_le (X : TestInput) {c : ℕ} (hc : c < X.G.n) : compSize X c ≤ X.G.n + X.G.m :=
  (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)).trans (sum_compSize_le X)

/-! ## The call of the program of Lemma 8.29 -/

theorem compEdges_lt (X : TestInput) {c : ℕ} (hc : c < X.G.n) : ∀ e ∈ (compEdges X).getD c [],
    e.1.1 < ((comps X).getD c []).length ∧ e.1.2 < ((comps X).getD c []).length := by
  rw [getD_comps X hc, getD_compEdges X hc]
  exact data_lt X

/-- `m σ κ⁴ Q₀ = 2^44 σ κ^9`. -/
theorem time_cutInput {κ nv : ℕ} {es : List ((ℕ × ℕ) × ℕ)} (hes : ∀ x ∈ es, x.1.1 < nv ∧ x.1.2 < nv) :
    (cutInput κ nv es).rounds * (cutInput κ nv es).size * (cutInput κ nv es).κ ^ 4 *
      (cutInput κ nv es).toCutGraph.Q₀ = 2 ^ 44 * ((nv + es.length) * κ ^ 9) := by
  have hm : (cutInput κ nv es).G.m = es.length := m_cutInput hes
  change 64 * κ * (nv + (cutInput κ nv es).G.m) * κ ^ 4 *
    (1024 * κ ^ 2 * (128 * (64 * κ * (512 * (64 * κ))))) = _
  rw [hm]
  ring

section Tree

variable {tree : CutInput × List Bool → List (Option ℕ)} (htree : IsTreeProgram tree)

include htree

/-- The tree of a component has at most twice as many nodes as the component has vertices. -/
theorem length_tree_le {x : In} (hx : Dom x) {c : ℕ} (hc : c < x.1.G.n)
    (h2 : 1 < ((comps x.1).getD c []).length) :
    (tree (compInput x.1 c, x.2)).length ≤ 2 * ((comps x.1).getD c []).length := by
  have hv : (compInput x.1 c).IsValid := compInput_isValid hx.1 hc (by rwa [getD_comps x.1 hc] at h2)
  obtain ⟨𝓡, h𝓡, hout⟩ := htree _ hv
  obtain ⟨T, hT, num, -, -⟩ := hout x.2 hx.2
  have h1 : T.IsBranching := by
    classical
    obtain ⟨h1, h2⟩ := lemma_8_3 hv.cutGraph h𝓡 rfl
    choose T' hT' using h1
    -- a family of outputs that contains `T`
    let o := outcomeOfBits (compInput x.1 c).toCutGraph x.2
    have h3 := (h2 (Function.update T' o T) fun o' => by
      by_cases h : o' = o
      · subst h
        rw [Function.update_self]
        exact hT
      · rw [Function.update_of_ne h]
        exact hT' o').1 o
    rw [Function.update_self] at h3
    exact h3.1
  have h3 := TestTrees.card_nodes h1
  rw [Fintype.card_congr num, Fintype.card_fin, Fintype.card_fin] at h3
  exact (Nat.le_succ _).trans h3

theorem length_compTests_le {x : In} (hx : Dom x) {c : ℕ} (hc : c < x.1.G.n) :
    (compTests tree x.1 x.2 c).length ≤ 2 * compSize x.1 c := by
  unfold compTests
  split_ifs with h
  · have h1 := length_tree_le htree hx hc (of_decide_eq_true h)
    have h2 := length_treeTests_le (kappa x.1.h) ((comps x.1).getD c []) (tree (compInput x.1 c, x.2))
    unfold compSize
    omega
  · exact Nat.zero_le _

omit htree in
theorem sum_compTests_le (x : In) (c : ℕ) :
    ((compTests tree x.1 x.2 c).map List.length).sum ≤ compSize x.1 c * (kappa x.1.h + 1) := by
  unfold compTests
  split_ifs with h
  · exact (sum_treeTests_le _ _ _).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · exact Nat.zero_le _

theorem length_allTests_le {x : In} (hx : Dom x) : (allTests tree x.1 x.2).length ≤ 2 * workIn x := by
  rw [allTests, length_flatMap_eq]
  refine (sum_map_mono fun c hc => length_compTests_le htree hx (List.mem_range.mp hc)).trans ?_
  have h := sum_map_mul (List.range x.1.G.n) (compSize x.1) 2
  simp only [Nat.mul_comm _ 2] at h
  rw [h]
  exact Nat.mul_le_mul_left _ (sum_compSize_le x.1)

omit htree in
theorem sum_allTests_le {x : In} (hx : Dom x) :
    ((allTests tree x.1 x.2).map List.length).sum ≤ 2 * (workIn x * kappa x.1.h ^ 1) := by
  have h : ∀ l : List ℕ, ((l.flatMap (compTests tree x.1 x.2)).map List.length).sum ≤
      (l.map (compSize x.1)).sum * (kappa x.1.h + 1) := fun l => by
    induction l with
    | nil => simp
    | cons c l ih =>
      have := sum_compTests_le (tree := tree) x c
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.add_mul]
      omega
  refine (h _).trans ((Nat.mul_le_mul_right _ (sum_compSize_le x.1)).trans ?_)
  have h1 := kappa_pos hx
  rw [pow_one, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- What the loop over the components reads. -/
abbrev CompCtx : Type := ℕ × List (List ℕ) × List (List ((ℕ × ℕ) × ℕ))

omit htree in
/-- How it is stored. -/
abbrev compCtx : Layout CompCtx := Layout.nat.prod
  (Layout.nat.list.list.prod ((Layout.nat.prod .nat).prod .nat).list.list)

theorem computes_compTests (hprog : Computes (CutInput.layout.prod .bits) Layout.nat.option.list tree
      (fun x => x.1.IsValid ∧ x.2.length = treeBits x.1) (fun x => x.1.κ)
      (fun x => x.1.rounds * x.1.size * x.1.κ ^ 4 * x.1.toCutGraph.Q₀)) :
    Computes ((inL.prod compCtx).prod .nat) Layout.nat.list.list
      (fun y : (In × CompCtx) × ℕ => if decide (1 < (y.1.2.2.1.getD y.2 []).length) then
        treeTests y.1.2.1 (y.1.2.2.1.getD y.2 []) (tree (cutInput y.1.2.1 (y.1.2.2.1.getD y.2 []).length
          (y.1.2.2.2.getD y.2 []), y.1.1.2)) else [])
      (fun y => (Dom y.1.1 ∧ y.1.2 = (kappa y.1.1.1.h, comps y.1.1.1, compEdges y.1.1.1)) ∧
        y.2 ∈ List.range y.1.1.1.G.n)
      (fun y => bitsIn y.1.1) (fun y => compSize y.1.1.1 y.2 * kappa y.1.1.1.h ^ 9) := by
  let P : (In × CompCtx) × ℕ → Prop := fun y =>
    ((Dom y.1.1 ∧ y.1.2 = (kappa y.1.1.1.h, comps y.1.1.1, compEdges y.1.1.1)) ∧
      y.2 ∈ List.range y.1.1.1.G.n) ∧ decide (1 < (y.1.2.2.1.getD y.2 []).length) = true
  let sz : (In × CompCtx) × ℕ → ℕ := fun y => bitsIn y.1.1
  let t : (In × CompCtx) × ℕ → ℕ := fun y => compSize y.1.1.1 y.2 * kappa y.1.1.1.h ^ 9
  have h0 : ∀ dom, Computes ((inL.prod compCtx).prod .nat) ((inL.prod compCtx).prod .nat)
      (fun y : (In × CompCtx) × ℕ => y) dom sz t := fun _ => self
  have hc : ∀ dom, Computes ((inL.prod compCtx).prod .nat) compCtx
      (fun y : (In × CompCtx) × ℕ => y.1.2) dom sz t := fun d => snd (fst (h0 d))
  have hvs : ∀ dom, Computes ((inL.prod compCtx).prod .nat) Layout.nat.list
      (fun y : (In × CompCtx) × ℕ => y.1.2.2.1.getD y.2 []) dom sz t := fun d =>
    getDSafe (fst (snd (hc d))) (snd (h0 d)) fun _ => nilConst
  have hes : Computes ((inL.prod compCtx).prod .nat) ((Layout.nat.prod .nat).prod .nat).list
      (fun y : (In × CompCtx) × ℕ => y.1.2.2.2.getD y.2 []) P sz t :=
    getDSafe (snd (snd (hc P))) (snd (h0 P)) fun _ => nilConst
  have hκ : Computes ((inL.prod compCtx).prod .nat) .nat (fun y : (In × CompCtx) × ℕ => y.1.2.1) P sz t :=
    fst (hc P)
  -- facts on one component
  have key : ∀ y, P y → Dom y.1.1 ∧ y.2 < y.1.1.1.G.n ∧ y.1.2.1 = kappa y.1.1.1.h ∧
      y.1.2.2.1 = comps y.1.1.1 ∧ y.1.2.2.2 = compEdges y.1.1.1 ∧
      1 < ((comps y.1.1.1).getD y.2 []).length := by
    rintro ⟨⟨x, w⟩, c⟩ ⟨⟨⟨hx, hw⟩, hc⟩, h2⟩
    change w = (kappa x.1.h, comps x.1, compEdges x.1) at hw
    subst hw
    exact ⟨hx, List.mem_range.mp hc, rfl, rfl, rfl, of_decide_eq_true h2⟩
  have hpow : ∀ y, P y → compSize y.1.1.1 y.2 ≤ t y := fun y hy =>
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (kappa_pos (key y hy).1))
  have hlen : ∀ y, P y → (y.1.2.2.2.getD y.2 []).length ≤ 1 * (t y + 1) := fun y hy => by
    have h1 := hpow y hy
    rw [(key y hy).2.2.2.2.1]
    unfold compSize at h1
    omega
  -- the input of Lemma 8.29
  have h64 : Computes ((inL.prod compCtx).prod .nat) .nat (fun y : (In × CompCtx) × ℕ => 64 * y.1.2.1)
      P sz t := by
    refine congr (app (F := fun y : (In × CompCtx) × ℕ => (y.1.2.1, 6)) computes_shiftLeft
      (pair hκ (natConst 6)) 520 fun y hy => ⟨trivial, ?_, Nat.zero_le _⟩) (fun _ h => h)
      fun y _ => Nat.mul_comm _ _
    obtain ⟨hx, -, h1, -⟩ := key y hy
    have h2 := kappa_le (h := y.1.1.1.h) (by have := hx.1.h_ge; omega)
    have h3 := size_le_self y.1.2.1
    rw [h1] at h3
    dsimp only [sz, bitsIn]
    rw [h1]
    omega
  have hraw : Computes ((inL.prod compCtx).prod .nat) (Layout.nat.prod (Layout.nat.prod
      ((Layout.nat.prod (Layout.nat.prod .nat).list).prod Layout.nat.list)))
      (fun y : (In × CompCtx) × ℕ => (y.1.2.1, 64 * y.1.2.1, ((y.1.2.2.1.getD y.2 []).length,
        (y.1.2.2.2.getD y.2 []).map fun e => e.1), (y.1.2.2.2.getD y.2 []).map fun e => e.2)) P sz t :=
    pair hκ (pair h64 (pair (pair (length (hvs P))
      (map (l := fun y : (In × CompCtx) × ℕ => y.1.2.2.2.getD y.2 [])
        (f := fun z : ((In × CompCtx) × ℕ) × (ℕ × ℕ) × ℕ => z.2.1) (t := fun _ => 0) hes (fst (snd self)) 1
        fun y hy => (sum_map_le (c := 1) fun _ _ => le_rfl).trans (by have := hlen y hy; omega)))
      (map (l := fun y : (In × CompCtx) × ℕ => y.1.2.2.2.getD y.2 [])
        (f := fun z : ((In × CompCtx) × ℕ) × (ℕ × ℕ) × ℕ => z.2.2) (t := fun _ => 0) hes (snd (snd self)) 1
        fun y hy => (sum_map_le (c := 1) fun _ _ => le_rfl).trans (by have := hlen y hy; omega))))
  have hcut : Computes ((inL.prod compCtx).prod .nat) CutInput.layout (fun y : (In × CompCtx) × ℕ =>
      cutInput y.1.2.1 (y.1.2.2.1.getD y.2 []).length (y.1.2.2.2.getD y.2 [])) P sz t := by
    have h1 := congr (F' := fun y : (In × CompCtx) × ℕ => (y.1.2.1, 64 * y.1.2.1,
      ((y.1.2.2.1.getD y.2 []).length, (cutInput y.1.2.1 (y.1.2.2.1.getD y.2 []).length
        (y.1.2.2.2.getD y.2 [])).G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))),
        (y.1.2.2.2.getD y.2 []).map Prod.snd)) hraw (fun _ h => h) fun y hy => by
      obtain ⟨-, hc, -, h2, h3, -⟩ := key y hy
      have h4 := compEdges_lt y.1.1.1 hc
      rw [← h2, ← h3] at h4
      rw [edges_val h4]
    exact h1
  -- the tree
  have ht : Computes ((inL.prod compCtx).prod .nat) Layout.nat.option.list (fun y : (In × CompCtx) × ℕ =>
      tree (cutInput y.1.2.1 (y.1.2.2.1.getD y.2 []).length (y.1.2.2.2.getD y.2 []), y.1.1.2)) P sz t := by
    refine app (F := fun y : (In × CompCtx) × ℕ => (cutInput y.1.2.1 (y.1.2.2.1.getD y.2 []).length
      (y.1.2.2.2.getD y.2 []), y.1.1.2)) hprog (pair hcut (snd (fst (fst (h0 P))))) (2 ^ 44) fun y hy => ?_
    obtain ⟨hx, hc, h1, h2, h3, h4⟩ := key y hy
    have h5 := compEdges_lt y.1.1.1 hc
    dsimp only
    rw [time_cutInput (by rw [h2, h3]; exact h5), h1, h2, h3]
    refine ⟨⟨compInput_isValid hx.1 hc (by rwa [getD_comps _ hc] at h4), hx.2⟩, ?_, ?_⟩
    · have h6 := kappa_le (h := y.1.1.1.h) (by have := hx.1.h_ge; omega)
      change kappa y.1.1.1.h ≤ 2 ^ 44 * (y.1.1.1.h + 1)
      omega
    · exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  refine branch (lt (natConst 1) (length (hvs _))) ?_ nilConst
  refine app (F := fun y : (In × CompCtx) × ℕ => ((y.1.2.1, y.1.2.2.1.getD y.2 []),
    tree (cutInput y.1.2.1 (y.1.2.2.1.getD y.2 []).length (y.1.2.2.2.getD y.2 []), y.1.1.2)))
    computes_treeTests (pair (pair hκ (hvs P)) ht) 42 fun y hy => ?_
  obtain ⟨hx, hc, h1, h2, h3, h4⟩ := key y hy
  have h5 := length_tree_le htree hx hc h4
  have h6 : treeWork ((y.1.2.1, y.1.2.2.1.getD y.2 []), tree (cutInput y.1.2.1
      (y.1.2.2.1.getD y.2 []).length (y.1.2.2.2.getD y.2 []), y.1.1.2)) ≤
      2 * (compSize y.1.1.1 y.2 * kappa y.1.1.1.h ^ 2) := by
    rw [h1, h2, h3]
    have h7 := kappa_ge (X := y.1.1.1)
    have h8 := hx.1.h_ge
    change ((comps y.1.1.1).getD y.2 []).length * (kappa y.1.1.1.h + 2) +
      (tree (compInput y.1.1.1 y.2, y.1.1.2)).length ≤ _
    calc ((comps y.1.1.1).getD y.2 []).length * (kappa y.1.1.1.h + 2) +
          (tree (compInput y.1.1.1 y.2, y.1.1.2)).length
        ≤ ((comps y.1.1.1).getD y.2 []).length * (kappa y.1.1.1.h + 4) := by
          rw [Nat.mul_add, Nat.mul_add]
          omega
      _ ≤ compSize y.1.1.1 y.2 * (2 * kappa y.1.1.1.h ^ 2) := by
          refine Nat.mul_le_mul (Nat.le_add_right _ _) ?_
          have h9 : kappa y.1.1.1.h * 1 ≤ kappa y.1.1.1.h * kappa y.1.1.1.h :=
            Nat.mul_le_mul_left _ (by omega)
          rw [pow_two]
          omega
      _ = _ := by ring
  have h7 : compSize y.1.1.1 y.2 ≤ 2 ^ y.1.1.1.h := (compSize_le _ hc).trans hx.1.size_le
  refine ⟨trivial, ?_, ?_⟩
  · exact (bits_le hx.1.h_ge h7 h6).trans (Nat.mul_le_mul_right _ (by norm_num))
  · exact (time_le hx.1.h_ge h7 h6).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-! ## The lists of the output -/

variable (hprog : Computes (CutInput.layout.prod .bits) Layout.nat.option.list tree
      (fun x => x.1.IsValid ∧ x.2.length = treeBits x.1) (fun x => x.1.κ)
      (fun x => x.1.rounds * x.1.size * x.1.κ ^ 4 * x.1.toCutGraph.Q₀))

include hprog

theorem computes_allTests : Computes inL Layout.nat.list.list (fun x => allTests tree x.1 x.2) Dom bitsIn
    timeIn := by
  refine flatMapCtx (B := .nat) (l := fun x : In => List.range x.1.G.n)
    (ctx := fun x : In => (kappa x.1.h, comps x.1, compEdges x.1))
    (pair getKappa (pair computes_comps computes_compEdges)) (range getN 1 fun x hx => small₀ hx ?_)
    (computes_compTests htree hprog) 2 (fun x hx => ?_) fun x hx => small₀ hx ?_
  · unfold workIn
    omega
  · rw [sum_map_add_one, List.length_range]
    dsimp only
    rw [sum_map_mul (List.range x.1.G.n) (compSize x.1)]
    have h1 := Nat.mul_le_mul_right (kappa x.1.h ^ 9) (sum_compSize_le x.1)
    have h2 : x.1.G.n ≤ 1 * (timeIn x + 1) := small₀ hx (by unfold workIn; omega)
    change _ ≤ timeIn x at h1
    omega
  · have h1 := length_allTests_le htree hx
    rw [allTests, length_flatMap_eq] at h1
    exact h1

theorem computes_memberLists : Computes inL Layout.nat.list.list
    (fun x => memberLists x.1.G.n (allTests tree x.1 x.2)) Dom bitsIn timeIn := by
  have hsum : ∀ x : In, ((List.range (allTests tree x.1 x.2).length).map fun j =>
      ((allTests tree x.1 x.2).getD j []).length).sum = ((allTests tree x.1 x.2).map List.length).sum :=
    fun x => sum_range_getD _ _ List.length rfl
  refine bucketRule (S := workIn) (l := fun x : In => (List.range (allTests tree x.1 x.2).length).flatMap
      fun j => ((allTests tree x.1 x.2).getD j []).map fun v => (v, j))
    getN ?_ (fun x hx => facts hx) 3 fun x hx => ?_
  · refine flatMapCtx (B := .nat) (l := fun x : In => List.range (allTests tree x.1 x.2).length)
      (ctx := fun x : In => allTests tree x.1 x.2)
      (f := fun y : (In × List (List ℕ)) × ℕ => (y.1.2.getD y.2 []).map fun v => (v, y.2))
      (t := fun y => (y.1.2.getD y.2 []).length) (computes_allTests htree hprog)
      (range (length (computes_allTests htree hprog)) 2 fun x hx => small₀ hx (length_allTests_le htree hx))
      ?_ 4 (fun x hx => ?_) fun x hx => ?_
    · refine map (l := fun y : (In × List (List ℕ)) × ℕ => y.1.2.getD y.2 [])
        (f := fun z : ((In × List (List ℕ)) × ℕ) × ℕ => (z.2, z.1.2)) (t := fun _ => 0)
        (getDSafe (snd (fst self)) (snd self) fun _ => nilConst) (pair (snd self) (snd (fst self))) 1
        fun y _ => (sum_map_le (c := 1) fun _ _ => le_rfl).trans (by omega)
    · rw [sum_map_add_one, List.length_range]
      dsimp only
      rw [hsum]
      have h1 := small hx 1 (by norm_num) (sum_allTests_le (tree := tree) hx)
      have h2 := small₀ hx (length_allTests_le htree hx)
      omega
    · simp only [List.length_map]
      rw [hsum]
      have h1 := small hx 1 (by norm_num) (sum_allTests_le (tree := tree) hx)
      omega
  · rw [length_flatMap_eq]
    simp only [List.length_map]
    rw [hsum]
    have h1 := sum_allTests_le (tree := tree) hx
    have h2 : workIn x * kappa x.1.h ^ 1 ≤ workIn x * kappa (bitsIn x) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (kappa_pos hx) (by norm_num))
    have h3 := small₂ hx (q := x.1.G.n) (K := 1) (by unfold workIn; omega)
    omega

omit hprog in
/-- "Every vertex lies in at most `κ` tests." -/
theorem length_member_le {x : In} (hx : Dom x) (v : ℕ) :
    ((memberLists x.1.G.n (allTests tree x.1 x.2)).getD v []).length ≤ kappa x.1.h := by
  have h := ((output_spec htree hx.1).1 x.2 hx.2).member
  by_cases hv : v < (memberLists x.1.G.n (allTests tree x.1 x.2)).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
    exact (h _ (List.getElem_mem hv)).2.1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hv)]
    exact Nat.zero_le _

theorem computes_crossingLists : Computes inL Layout.nat.list.list
    (fun x => crossingLists (ends x.1) (memberLists x.1.G.n (allTests tree x.1 x.2))) Dom bitsIn
    timeIn := by
  let a : (In × List (List ℕ)) × ℕ × ℕ → List ℕ := fun y => y.1.2.getD y.2.1 []
  let b : (In × List (List ℕ)) × ℕ × ℕ → List ℕ := fun y => y.1.2.getD y.2.2 []
  let t : (In × List (List ℕ)) × ℕ × ℕ → ℕ := fun y =>
    (a y).length * ((b y).length + 1) + (b y).length * ((a y).length + 1)
  have ha : ∀ dom, Computes ((inL.prod Layout.nat.list.list).prod (Layout.nat.prod .nat)) Layout.nat.list
      a dom (fun y => bitsIn y.1.1) t := fun _ =>
    getDSafe (snd (fst self)) (fst (snd self)) fun _ => nilConst
  have hb : ∀ dom, Computes ((inL.prod Layout.nat.list.list).prod (Layout.nat.prod .nat)) Layout.nat.list
      b dom (fun y => bitsIn y.1.1) t := fun _ =>
    getDSafe (snd (fst self)) (snd (snd self)) fun _ => nilConst
  refine mapCtx (l := fun x : In => ends x.1)
    (ctx := fun x : In => memberLists x.1.G.n (allTests tree x.1 x.2))
    (f := fun y : (In × List (List ℕ)) × ℕ × ℕ => symmDiffList (y.1.2.getD y.2.1 []) (y.1.2.getD y.2.2 []))
    (t := t) (computes_memberLists htree hprog) getEnds ?_ 5 fun x hx => ?_
  · refine append (l := fun y => (a y).filter fun j => decide (j ∉ b y))
      (l' := fun y => (b y).filter fun j => decide (j ∉ a y))
      (app (F := fun y => (a y, b y)) computes_diff (pair (ha _) (hb _)) 1 fun y _ =>
        ⟨trivial, Nat.zero_le _, by dsimp only [t]; omega⟩)
      (app (F := fun y => (b y, a y)) computes_diff (pair (hb _) (ha _)) 1 fun y _ =>
        ⟨trivial, Nat.zero_le _, by dsimp only [t]; omega⟩) 1 fun y _ => ?_
    have h1 := List.length_filter_le (fun j => decide (j ∉ b y)) (a y)
    have h2 := List.length_filter_le (fun j => decide (j ∉ a y)) (b y)
    have h3 := Nat.le_mul_of_pos_right (a y).length (Nat.succ_pos (b y).length)
    have h4 := Nat.le_mul_of_pos_right (b y).length (Nat.succ_pos (a y).length)
    simp only [Nat.succ_eq_add_one] at h3 h4
    dsimp only [t]
    omega
  · refine small hx 2 (by norm_num) ?_
    refine (sum_map_le (c := 5 * kappa x.1.h ^ 2) fun e _ => ?_).trans ?_
    · have h1 := length_member_le htree hx e.1
      have h2 := length_member_le htree hx e.2
      have h3 := kappa_pos hx
      have h4 := Nat.mul_le_mul h1 (Nat.succ_le_succ h2)
      have h5 := Nat.mul_le_mul h2 (Nat.succ_le_succ h1)
      have h6 : kappa x.1.h * 1 ≤ kappa x.1.h * kappa x.1.h := Nat.mul_le_mul_left _ h3
      simp only [Nat.succ_eq_add_one, Nat.mul_add] at h4 h5
      dsimp only [t, a, b]
      rw [pow_two, Nat.mul_add, Nat.mul_add]
      omega
    · rw [length_ends, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-- The algorithm of Lemma 5.3 takes `O(σ κ^9)` word operations. -/
theorem computes_testOutput : Computes (TestInput.layout.prod .bits) TestOutput.layout
    (fun x => testOutput tree x.1 x.2) (fun x => x.1.IsValid ∧ x.2.length = testBits x.1.h)
    (fun x => x.1.h) (fun x => (x.1.G.n + x.1.G.m) * kappa x.1.h ^ 9) :=
  have h := pair (computes_allTests htree hprog)
    (pair (computes_memberLists htree hprog) (computes_crossingLists htree hprog))
  h

end Tree

end TestProgram

end MinCostFlowRandomizedNearLinear
