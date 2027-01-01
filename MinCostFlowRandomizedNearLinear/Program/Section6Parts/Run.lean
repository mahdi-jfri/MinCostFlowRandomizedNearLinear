module

public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.LeafStep
public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.Steps

/-!
# The program for the column trees: the whole program and its time
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace ColumnTrees

/-! ## The list of the entries -/

/-- How an entry of a sparse matrix is stored. -/
abbrev rawLayout : Layout (ℕ × Bool × ℕ) := Layout.nat.prod (Layout.bool.prod .nat)

theorem rowEntries_computes : Computes (rawLayout.list.list.prod .nat) entryLayout.list
    (fun x : SparseRows × ℕ => rowEntries x.1 x.2) (fun x => x.2 < x.1.length) (fun _ => 0)
    fun x => (rowEntries x.1 x.2).length := by
  have hid := TreeFast.id (Layout.nat.prod rawLayout) (fun _ => True) fun _ => 0
  have h1 : TreeFast (Layout.nat.prod rawLayout) entryLayout
      (fun x : ℕ × ℕ × Bool × ℕ => (x.2.1, x.2.2.2, x.1)) (fun _ => True) fun _ => 0 :=
    hid.snd.fst.pair (hid.snd.snd.snd.pair hid.fst)
  have h2 := Computes.map h1 (fun _ => 0) fun _ _ _ _ => le_rfl
  have h3 : TreeFast (rawLayout.list.list.prod .nat) (Layout.nat.prod rawLayout.list)
      (fun x : SparseRows × ℕ => (x.2, x.1[x.2]?.getD [])) (fun x => x.2 < x.1.length) fun _ => 0 :=
    (TreeFast.id (rawLayout.list.list.prod .nat) _ _).snd.pair (Computes.get rawLayout.list [] _)
  refine (Computes.comp h2 h3 (fun _ _ _ _ => trivial) fun _ _ => le_rfl).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => Nat.zero_le _) fun x _ => ?_
  simp [rowEntries]

theorem entries_computes : Computes rawLayout.list.list entryLayout.list entries (fun _ => True)
    (fun _ => 0) fun M => M.length + (entries M).length := by
  have h1 := Computes.map rowEntries_computes (fun _ => 0) fun _ _ _ _ => le_rfl
  have h2 := Computes.comp (Computes.range fun _ => 0) (Computes.length rawLayout.list fun _ => 0)
    (fun _ _ => trivial) fun _ _ => le_rfl
  have h3 := Computes.pair (TreeFast.id rawLayout.list.list (fun _ => True) fun _ => 0) h2
  have h4 := Computes.comp h1 h3 (fun M _ i hi => List.mem_range.1 hi) fun _ _ => le_rfl
  have h5 := Computes.comp (Computes.flatten entryLayout fun _ => 0) h4 (fun _ _ => trivial)
    fun _ _ => le_rfl
  refine h5.weaken 4 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => Nat.zero_le _) fun M _ => ?_
  have e1 : ((List.range M.length).map fun i => (rowEntries M i).length + 1).sum =
      (entries M).length + M.length := by
    rw [List.sum_map_add]
    simp [entries, List.length_flatten, List.map_map, Function.comp_def]
  have e2 : ((List.range M.length).map (rowEntries M)).flatten = entries M := rfl
  dsimp only
  rw [e1, e2, List.length_map, List.length_range]
  omega

/-! ## The loops -/

theorem foldCost_const {X Y σ : Type*} (f : X × σ × Y → σ) (t : X × σ × Y → ℕ) (x : X) (n : ℕ)
    (ht : ∀ s y, t (x, s, y) = n) (l : List Y) : ∀ s, foldCost f t x s l = l.length * (n + 1) := by
  induction l with
  | nil => simp [foldCost]
  | cons y l ih =>
    intro s
    rw [foldCost, ih, ht, List.length_cons]
    ring

section Loops

variable {D₁ : Layout (List (ℕ × Item))} {D₂ : Layout (List (ℕ × Rec))}

theorem leafRun_computes (o₁ : Ops itemLayout D₁) :
    Computes (Layout.nat.prod entryLayout.list) (D₁.prod .nat) (fun x : ℕ × List Entry => leafRun x.1 x.2)
      (fun x => x.2.length ≤ 2 ^ (4 * x.1) ∧ ∀ y ∈ x.2, y.1 ≤ 2 ^ (2 * x.1) ∧ y.2.1 ≤ 64 * x.1)
      (fun x => x.1) fun x => x.2.length * (x.1 + 1) := by
  have hid := TreeFast.id (Layout.nat.prod entryLayout.list) (fun x =>
    x.2.length ≤ 2 ^ (4 * x.1) ∧ ∀ y ∈ x.2, y.1 ≤ 2 ^ (2 * x.1) ∧ y.2.1 ≤ 64 * x.1) fun x => x.1
  have hempty := TreeFast.comp (A := Layout.nat.prod entryLayout.list) (F := fun _ => ())
    (dom := fun x => x.2.length ≤ 2 ^ (4 * x.1) ∧ ∀ y ∈ x.2, y.1 ≤ 2 ^ (2 * x.1) ∧ y.2.1 ≤ 64 * x.1)
    (size := fun x => x.1) (fun size' => o₁.empty.weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _)
    (Computes.const (B := .unit) () Fin.elim0 (fun _ => trivial) _ _) fun _ _ => trivial
  have h1 := Computes.comp (Computes.foldl (size := fun h => h) (leafStep_computes o₁))
    (hid.fst.pair ((hempty.pair (TreeFast.natConst 0)).pair hid.snd))
    (fun x hx => leaf_foldDom x.2 ([], 0) List.Pairwise.nil (by simpa using hx.1)
      (by simpa using hx.1) hx.2) fun _ _ => le_rfl
  refine h1.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x _ => ?_
  dsimp only
  rw [foldCost_const _ _ _ x.1 fun _ _ => rfl]
  omega

theorem run_computes (o₁ : Ops itemLayout D₁) (o₂ : Ops recLayout D₂) :
    Computes (Layout.nat.prod entryLayout.list) (stateLayout D₁ D₂)
      (fun x : ℕ × List Entry => run x.1 x.2)
      (fun x => (x.2.length ≤ 2 ^ (4 * x.1) ∧ ∀ y ∈ x.2, y.1 ≤ 2 ^ (2 * x.1) ∧ y.2.1 ≤ 64 * x.1) ∧
        FoldDom (fun x : ℕ × State × Entry => step x.1 x.2.1) (fun x => StepDom x.1 x.2.1) x.1
          ((leafRun x.1 x.2).1, [], (leafRun x.1 x.2).2) x.2)
      (fun x => x.1) fun x => x.2.length * (x.1 + 1) := by
  set dom : ℕ × List Entry → Prop := fun x =>
    (x.2.length ≤ 2 ^ (4 * x.1) ∧ ∀ y ∈ x.2, y.1 ≤ 2 ^ (2 * x.1) ∧ y.2.1 ≤ 64 * x.1) ∧
        FoldDom (fun x : ℕ × State × Entry => step x.1 x.2.1) (fun x => StepDom x.1 x.2.1) x.1
          ((leafRun x.1 x.2).1, [], (leafRun x.1 x.2).2) x.2 with hd
  have hid := TreeFast.id (Layout.nat.prod entryLayout.list) dom fun x => x.1
  have hempty := TreeFast.comp (A := Layout.nat.prod entryLayout.list) (F := fun _ => ())
    (dom := dom) (size := fun x => x.1) (fun size' => o₂.empty.weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _)
    (Computes.const (B := .unit) () Fin.elim0 (fun _ => trivial) _ _) fun _ _ => trivial
  have hleaf : Computes (Layout.nat.prod entryLayout.list) (D₁.prod .nat)
      (fun x : ℕ × List Entry => leafRun x.1 x.2) dom (fun x => x.1) fun x => x.2.length * (x.1 + 1) :=
    (leafRun_computes o₁).weaken 1 (fun _ h => h.1) (fun _ _ => rfl) (fun _ _ => by omega)
      fun _ _ => by omega
  have f1 := fun s => TreeFast.id (D₁.prod .nat) (fun _ => True) s
  have hfst := Computes.comp (f1 fun _ => 0).fst hleaf (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have hsnd := Computes.comp (f1 fun _ => 0).snd hleaf (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have h1 := Computes.comp (Computes.foldl (size := fun h => h) (step_computes o₁ o₂))
    (Computes.pair hid.fst (Computes.pair (Computes.pair hfst (Computes.pair hempty hsnd)) hid.snd))
    (fun x hx => hx.2) fun _ _ => le_rfl
  refine h1.weaken 3 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x _ => ?_
  dsimp only
  rw [foldCost_const _ _ _ x.1 fun _ _ => rfl]
  omega

end Loops

/-! ## The whole program -/

variable {h L C : ℕ} {M : SparseRows}

/-- The bounds that the loops need hold for every input. -/
theorem run_dom (hV : Valid h L M C) :
    ((entries M).length ≤ 2 ^ (4 * h) ∧ ∀ y ∈ entries M, y.1 ≤ 2 ^ (2 * h) ∧ y.2.1 ≤ 64 * h) ∧
    FoldDom (fun x : ℕ × State × Entry => step x.1 x.2.1) (fun x => StepDom x.1 x.2.1) h
      ((leafRun h (entries M)).1, [], (leafRun h (entries M)).2) (entries M) := by
  refine ⟨⟨(entries_length_le hV.rows hV.length_le hV.cols_le).trans
    (Nat.pow_le_pow_right Nat.two_pos (by omega)), fun y hy => ?_⟩, ?_⟩
  · obtain ⟨i, hi, a, ha, rfl⟩ := mem_entries.1 hy
    exact ⟨(hV.rows.col_lt _ (List.getElem_mem hi) a ha).le.trans hV.cols_le,
      hV.rows.exp_le _ (List.getElem_mem hi) a ha⟩
  · by_cases h0 : entries M = []
    · rw [h0]
      trivial
    · exact (run_spec hV h0).2.1

/-- The finished entries are sorted, and there are at most twice as many as entries of the matrix. -/
theorem run_out (hV : Valid h L M C) : IsKeyed (run h (entries M)).2.1 ∧
    (run h (entries M)).2.1.length ≤ 2 * (entries M).length ∧
    keyBits (run h (entries M)).2.1 ≤ 6 * (h + 1) := by
  by_cases h0 : entries M = []
  · rw [h0]
    refine ⟨List.Pairwise.nil, Nat.zero_le _, ?_⟩
    change Nat.size 0 ≤ _
    simp
  · obtain ⟨⟨h1, h2⟩, -, tau, O, c, hrun, hs⟩ := run_spec hV h0
    have h3 : (run h (entries M)).2.1.length ≤ 2 * (entries M).length := by
      have h4 : ∀ (E : List Entry) (s : State), (E.foldl (fun s _ => step h s) s).2.2 ≤
          s.2.2 + E.length := by
        intro E
        induction E with
        | nil => exact fun s => le_rfl
        | cons y E ih =>
          intro s
          have h5 : (step h s).2.2 ≤ s.2.2 + 1 := by
            unfold step
            split_ifs
            · exact le_rfl
            · exact Nat.le_succ _
          have h6 := ih (step h s)
          rw [List.foldl_cons, List.length_cons]
          omega
      have h5 := h4 (entries M) ((leafRun h (entries M)).1, [], (leafRun h (entries M)).2)
      change (run h (entries M)).2.2 ≤ (leafRun h (entries M)).2 + _ at h5
      have h6 := hs.count
      rw [hrun] at h5 ⊢
      simp only [List.length_nil, Nat.add_zero] at h5 h6
      dsimp only
      omega
    refine ⟨by rw [hrun]; exact hs.keyedO, h3, keyBits_le_six ?_⟩
    have := (two_mul_length_le hV h0).2.2
    omega

/-- How the input is stored. -/
abbrev inputLayout : Layout (ℕ × ℕ × SparseRows × ℕ) :=
  Layout.nat.prod (Layout.nat.prod (rawLayout.list.list.prod .nat))

/-- The program without the test for `h = 0` or `L = 0`. -/
theorem main_computes : Computes inputLayout recLayout.list
    (fun x => (run x.1 (entries x.2.2.1)).2.1.map Prod.snd)
    (fun x => Valid x.1 x.2.1 x.2.2.1 x.2.2.2) (fun x => x.1)
    fun x => x.2.2.1.length + (entries x.2.2.1).length * (x.1 + 1) := by
  obtain ⟨D₁, o₁⟩ := exists_ops itemLayout
  obtain ⟨D₂, o₂⟩ := exists_ops recLayout
  let dom : ℕ × ℕ × SparseRows × ℕ → Prop := fun x => Valid x.1 x.2.1 x.2.2.1 x.2.2.2
  have hid := TreeFast.id inputLayout dom fun x => x.1
  have h1 := Computes.comp entries_computes hid.snd.snd.fst (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have h2 := Computes.comp (run_computes o₁ o₂) (Computes.pair hid.fst h1)
    (fun x (hx : dom x) => run_dom hx) fun _ _ => le_rfl
  have h3 := Computes.comp (TreeFast.id (stateLayout D₁ D₂) (fun _ => True) fun _ => 0).snd.fst h2
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have h4 := Computes.comp o₂.list (h3.weaken (size' := fun x => 6 * (x.1 + 1)) 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => (Nat.le_succ _).trans (by rw [Nat.one_mul]))
    (fun x (hx : dom x) => (run_out hx).1) fun x (hx : dom x) => (run_out hx).2.2
  -- forget the numbers
  have h5 := Computes.map (A := .unit) (TreeFast.id (Layout.unit.prod (Layout.nat.prod recLayout))
    (fun _ => True) fun _ => 0).snd.snd (fun _ => 0) fun _ _ _ _ => le_rfl
  have h6 := Computes.comp h5 (Computes.pair (Computes.const (B := .unit) () Fin.elim0
    (fun _ => trivial) _ _) h4) (fun _ _ _ _ => trivial) fun _ _ => Nat.zero_le _
  refine h6.weaken 9 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => ?_
  have h7 := (run_out hx).2.1
  have h8 : (entries x.2.2.1).length ≤ (entries x.2.2.1).length * (x.1 + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.zero_add, Nat.mul_one]
  omega

/-- The program in the time of the paper. -/
theorem out_computes : Computes inputLayout recLayout.list out
    (fun x => Valid x.1 x.2.1 x.2.2.1 x.2.2.2) (fun x => x.1)
    fun x => (x.2.2.1.length * x.2.1 + x.2.2.2) * x.1 ^ 2 := by
  let dom : ℕ × ℕ × SparseRows × ℕ → Prop := fun x => Valid x.1 x.2.1 x.2.2.1 x.2.2.2
  let c : ℕ × ℕ × SparseRows × ℕ → Bool := fun x => decide (0 < x.1) && decide (0 < x.2.1)
  have hid := TreeFast.id inputLayout dom fun x => x.1
  have htest : TreeFast inputLayout .bool c dom fun x => x.1 :=
    ((TreeFast.natConst 0).lt hid.fst).and ((TreeFast.natConst 0).lt hid.snd.fst)
  have hnil : TreeFast inputLayout recLayout.list (fun _ => []) (fun x => dom x ∧ c x = false)
      fun x => x.1 :=
    Computes.const (B := recLayout.list) [] (fun _ => 0)
      (fun s => ⟨rfl, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩) _ _
  have hpos : ∀ x, c x = true → 0 < x.1 ∧ 0 < x.2.1 := fun x hx => by
    simpa [c, Bool.and_eq_true] using hx
  have hmain : Computes inputLayout recLayout.list (fun x => (run x.1 (entries x.2.2.1)).2.1.map Prod.snd)
      (fun x => dom x ∧ c x = true) (fun x => x.1)
      fun x => (x.2.2.1.length * x.2.1 + x.2.2.2) * x.1 ^ 2 := by
    refine main_computes.weaken 3 (fun _ h => h.1) (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => ?_
    obtain ⟨h1, h2⟩ := hpos x hx.2
    have h3 := length_entries_le hx.1.rows.row_length
    have h4 : x.2.2.1.length ≤ x.2.2.1.length * x.2.1 := Nat.le_mul_of_pos_right _ h2
    have h5 : x.1 + 1 ≤ 2 * x.1 ^ 2 := by
      have := Nat.le_self_pow two_ne_zero x.1
      omega
    have h6 : 1 ≤ x.1 ^ 2 := Nat.one_le_pow _ _ h1
    have h7 := Nat.mul_le_mul h3 h5
    have h8 : x.2.2.1.length * x.2.1 ≤ x.2.2.1.length * x.2.1 * x.1 ^ 2 := Nat.le_mul_of_pos_right _ h6
    have h9 : (x.2.2.1.length * x.2.1 + x.2.2.2) * x.1 ^ 2 =
        x.2.2.1.length * x.2.1 * x.1 ^ 2 + x.2.2.2 * x.1 ^ 2 := Nat.add_mul _ _ _
    have h10 : x.2.2.1.length * x.2.1 * (2 * x.1 ^ 2) = 2 * (x.2.2.1.length * x.2.1 * x.1 ^ 2) := by ring
    rw [h9]
    omega
  refine (Computes.ite htest hmain (hnil.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => Nat.zero_le _)).weaken 1 (fun _ h => h) (fun x _ => ?_) (fun _ _ => by omega)
    fun _ _ => by omega
  unfold out
  by_cases h0 : x.1 = 0 ∨ x.2.1 = 0
  · have h1 : c x = false := by
      rcases h0 with h0 | h0 <;> simp [c, h0]
    rw [ite_eq_left h0, h1]
    rfl
  · have h1 : c x = true := by
      simp only [c, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [ite_eq_right h0, h1]
    rfl

end ColumnTrees

end MinCostFlowRandomizedNearLinear
