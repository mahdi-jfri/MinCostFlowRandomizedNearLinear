module

public import MinCostFlowRandomizedNearLinear.Program.Section6.Graph
public import MinCostFlowRandomizedNearLinear.Program.Section6Parts

/-!
# Lemma 5.6(b): the entries of `A` from the stored column trees

The positions are numbered as follows: first the inputs, then the outputs, then the rows of the tree nodes,
and then the columns of the tree nodes. Definition 6.4 gives every node an entry on the diagonal and an entry
for its parent or its output, and every leaf an entry for its input. The entries are multiples of
`2^(-65 h)`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

open Matrix

/-- A stored node of a column tree: its column, its parent, its row, and the exponent of `p_x`. -/
abbrev TreeNode : Type := ℕ × Option ℕ × Option ℕ × ℕ

/-- The exponent of `p_x`. -/
def ex (h : ℕ) (nd : TreeNode) : ℕ := min (cutN (64 * h) nd.2.2.2) (64 * h)

/-- Whether the entry `a` is in column `j` and is negative. -/
def negTest (h j : ℕ) (a : ℕ × Bool × ℕ) : Bool :=
  decide (cutN (4 * h) a.1 ≤ j) && (decide (j ≤ cutN (4 * h) a.1) && a.2.1)

/-- Whether the entry in row `i` and column `j` is negative. -/
def isNegAt (h : ℕ) (rows : SparseRows) (i j : ℕ) : Bool :=
  ((rows[i]?).getD []).foldl (fun b a => if b then true else negTest h j a) false

/-- The nodes with their numbers. -/
def table (nodes : List TreeNode) : List (ℕ × TreeNode) :=
  (List.range nodes.length).map fun a => (a, (nodes[a]?).getD (0, none, none, 0))

/-- The entry on the diagonal. The first node row has the position `B`, and there are `K` nodes. -/
def diagE (h B K : ℕ) (t : ℕ × TreeNode) : ℕ × ℕ × ℤ := (B + t.1, B + K + t.1, -2 ^ (65 * h - 4))

/-- The entry for the parent or the output. -/
def upE (h R B : ℕ) (nodes : List TreeNode) (t : ℕ × TreeNode) : ℕ × ℕ × ℤ :=
  t.2.2.1.elim (B + t.1, R + cutN (4 * h) t.2.1, 2 ^ (65 * h - ex h t.2)) fun p =>
    (B + t.1, B + nodes.length + cutN (4 * h) p,
      2 ^ (65 * h - 4 + (nodes[p]?).elim 0 (ex h) - ex h t.2))

/-- The entry for the input at a leaf. -/
def leafE (h lh B K : ℕ) (rows : SparseRows) (t : ℕ × TreeNode) : Option (ℕ × ℕ × ℤ) :=
  t.2.2.2.1.elim none fun i => some (cutN (4 * h) i, B + K + t.1,
    if isNegAt h rows i (cutN (4 * h) t.2.1) then -2 ^ (65 * h - 4 - lh) else 2 ^ (65 * h - 4 - lh))

/-- The entries of `A`. -/
def entryList (h lh R C : ℕ) (nodes : List TreeNode) (rows : SparseRows) : List (ℕ × ℕ × ℤ) :=
  (table nodes).map (diagE h (R + C) nodes.length) ++ ((table nodes).map (upE h R (R + C) nodes) ++
    (table nodes).filterMap (leafE h lh (R + C) nodes.length rows))

/-! ## The stored matrix -/

theorem negTest_iff {h j : ℕ} {a : ℕ × Bool × ℕ} (ha : a.1 < 2 ^ (4 * h)) :
    negTest h j a = true ↔ a.1 = j ∧ a.2.1 = true := by
  rw [negTest, cutN_eq ha, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    ← and_assoc, ← le_antisymm_iff]

section Rows

variable {rows : SparseRows} {R C L e : ℕ}

theorem row_eq (hr : rows.IsValid R C L e) (i : Fin R) : ∃ row ∈ rows, rows[(i : ℕ)]? = some row ∧
    rows.getD i [] = row := by
  have hi : (i : ℕ) < rows.length := hr.length_eq ▸ i.isLt
  exact ⟨rows[(i : ℕ)], List.getElem_mem hi, List.getElem?_eq_getElem hi, by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩

/-- An entry of the list is an entry of the matrix. -/
theorem matrix_of_mem (hr : rows.IsValid R C L e) {i : Fin R} {row : List (ℕ × Bool × ℕ)}
    (h : rows.getD i [] = row) (hm : row ∈ rows) {a : ℕ × Bool × ℕ} (ha : a ∈ row) {j : Fin C}
    (hj : a.1 = j) : rows.matrix R C i j = SparseRows.value a := by
  have h1 : row.filter (fun b => b.1 = (j : ℕ)) = [a] := by
    have h2 := hr.nodup row hm
    clear h hm
    induction row with
    | nil => cases ha
    | cons b row ih =>
      rw [List.map_cons, List.nodup_cons] at h2
      rw [List.filter_cons]
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [ite_eq_left (by simpa using hj), List.filter_eq_nil_iff.2]
        intro c hc hcj
        exact h2.1 (List.mem_map.2 ⟨c, hc, by simpa [hj] using hcj⟩)
      · rw [ite_eq_right, ih ha h2.2]
        intro hb
        exact h2.1 (List.mem_map.2 ⟨a, ha, by rw [hj]; exact (by simpa using hb : b.1 = j).symm⟩)
  rw [SparseRows.matrix, h, h1]
  simp

/-- A nonzero entry of the matrix is an entry of the list. -/
theorem mem_of_matrix_ne_zero {i : Fin R} {j : Fin C} (h : rows.matrix R C i j ≠ 0) :
    ∃ a ∈ rows.getD i [], a.1 = j := by
  by_contra h1
  push Not at h1
  refine h ?_
  rw [SparseRows.matrix, List.filter_eq_nil_iff.2 fun a ha => by simpa using h1 a ha]
  rfl

theorem value_ne_zero (a : ℕ × Bool × ℕ) : SparseRows.value a ≠ 0 := by
  unfold SparseRows.value
  refine div_ne_zero ?_ (by positivity)
  split_ifs <;> norm_num

theorem abs_value (a : ℕ × Bool × ℕ) : |SparseRows.value a| = (2 ^ a.2.2)⁻¹ := by
  unfold SparseRows.value
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ a.2.2)]
  split_ifs <;> simp

/-- The sign of a nonzero entry. -/
theorem sign_matrix {h : ℕ} (hr : rows.IsValid R C L e) (hC : C ≤ 2 ^ (4 * h)) {i : Fin R} {j : Fin C}
    (hM : rows.matrix R C i j ≠ 0) : ((SignType.sign (rows.matrix R C i j) : SignType) : ℝ) =
      if isNegAt h rows i j then -1 else 1 := by
  obtain ⟨row, h1, h2, h3⟩ := row_eq hr i
  obtain ⟨a, ha, haj⟩ := mem_of_matrix_ne_zero hM
  rw [h3] at ha
  have h4 : isNegAt h rows i j = a.2.1 := by
    rw [isNegAt, h2, foldl_or, Bool.false_or, Option.getD_some, Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨b, hb, hb'⟩
      obtain ⟨h5, h6⟩ := (negTest_iff ((hr.col_lt row h1 b hb).trans_le hC)).1 hb'
      rwa [List.inj_on_of_nodup_map (hr.nodup row h1) ha hb (haj.trans h5.symm)]
    · intro h5
      exact ⟨a, ha, (negTest_iff ((hr.col_lt row h1 a ha).trans_le hC)).2 ⟨haj, h5⟩⟩
  rw [matrix_of_mem hr h3 h1 ha haj, h4, SparseRows.value]
  cases a.2.1
  · rw [sign_pos (by simp)]
    simp
  · rw [sign_neg (div_neg_of_neg_of_pos (by simp) (by positivity))]
    simp

end Rows

/-! ## The stored trees -/

section Trees

variable {R C : ℕ} {X : CalcData (Fin R) (Fin C)} {nodes : List TreeNode} {rows : SparseRows} {lh : ℕ}

/-- The stored data describe the setting `X`. The node `x` has the number `nm x`. -/
structure Stored (X : CalcData (Fin R) (Fin C)) (nodes : List TreeNode) (rows : SparseRows) (lh : ℕ)
    (nm : X.Node ≃ Fin nodes.length) : Prop where
  valid : X.IsValid
  M_eq : X.M = rows.matrix R C
  rows_ok : rows.IsValid R C X.L (64 * X.h)
  H_eq : X.H = 2 ^ lh
  lh_le : lh ≤ X.h
  node : ∀ x : X.Node, nodes[nm x].1 = (x.1.1 : ℕ) ∧
    (∀ a, nodes[nm x].2.1 = some a ↔ ∃ x', X.IsParent x' x ∧ (nm x' : ℕ) = a) ∧
    (∀ a, nodes[nm x].2.2.1 = some a ↔ ∃ i : Fin R, x.1.2 = .leaf i ∧ (i : ℕ) = a) ∧
    X.p x = (2 ^ nodes[nm x].2.2.2)⁻¹

/-- The number of a position. -/
def posNum (nm : X.Node ≃ Fin nodes.length) : X.Pos → ℕ
  | .inl (.inl i) => i
  | .inl (.inr x) => R + C + nm x
  | .inr (.inl j) => R + j
  | .inr (.inr x) => R + C + nodes.length + nm x

theorem posNum_injective (nm : X.Node ≃ Fin nodes.length) : Function.Injective (posNum nm) := by
  rintro ((i | x) | (j | x)) ((i' | x') | (j' | x')) h <;> simp only [posNum] at h
  · rw [Fin.ext h]
  · omega
  · omega
  · omega
  · omega
  · rw [nm.injective (Fin.ext (by omega : (nm x : ℕ) = nm x'))]
  · omega
  · have := (nm x).isLt
    omega
  · omega
  · omega
  · rw [Fin.ext (by omega : (j : ℕ) = j')]
  · omega
  · omega
  · have := (nm x').isLt
    omega
  · omega
  · rw [nm.injective (Fin.ext (by omega : (nm x : ℕ) = nm x'))]

theorem posNum_lt (nm : X.Node ≃ Fin nodes.length) (x : X.Pos) :
    posNum nm x < R + C + 2 * nodes.length := by
  rcases x with (i | x) | (j | x) <;> simp only [posNum]
  · omega
  · have := (nm x).isLt
    omega
  · omega
  · have := (nm x).isLt
    omega

theorem posNum_surj (nm : X.Node ≃ Fin nodes.length) :
    ∀ y < R + C + 2 * nodes.length, ∃ x, posNum nm x = y := by
  intro y hy
  by_cases h1 : y < R
  · exact ⟨.inl (.inl ⟨y, h1⟩), rfl⟩
  by_cases h2 : y < R + C
  · exact ⟨.inr (.inl ⟨y - R, by omega⟩), by simp only [posNum]; omega⟩
  by_cases h3 : y < R + C + nodes.length
  · exact ⟨.inl (.inr (nm.symm ⟨y - (R + C), by omega⟩)), by
      simp only [posNum, Equiv.apply_symm_apply]; omega⟩
  · exact ⟨.inr (.inr (nm.symm ⟨y - (R + C + nodes.length), by omega⟩)), by
      simp only [posNum, Equiv.apply_symm_apply]; omega⟩

namespace Stored

variable {nm : X.Node ≃ Fin nodes.length} (hs : Stored X nodes rows lh nm)
include hs

/-- `p_x` is at least `2^(-64 h)`. -/
theorem exp_le (x : X.Node) : nodes[nm x].2.2.2 ≤ 64 * X.h := by
  obtain ⟨i, hi⟩ := Lemma6_3.rows_nonempty x.1.2
  have h1 := Lemma6_3.entry_ne_zero hs.valid x i hi
  have h2 : |X.M i x.1.1| ≤ X.p x := by
    refine le_trans ?_ (Lemma6_3.le_up _)
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun i => X.M i x.1.1 ^ 2) (fun _ _ => sq_nonneg _) hi
  obtain ⟨row, h3, -, h4⟩ := row_eq hs.rows_ok i
  rw [hs.M_eq] at h1 h2
  obtain ⟨a, ha, haj⟩ := mem_of_matrix_ne_zero h1
  rw [h4] at ha
  rw [matrix_of_mem hs.rows_ok h4 h3 ha haj, abs_value, (hs.node x).2.2.2] at h2
  have h5 := (inv_le_inv₀ (by positivity) (by positivity)).1 h2
  exact ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h5).trans
    (hs.rows_ok.exp_le row h3 a ha)

theorem ex_eq (x : X.Node) : ex X.h nodes[nm x] = nodes[nm x].2.2.2 := by
  have h1 := hs.exp_le x
  rw [ex, cutN_eq (h1.trans_lt Nat.lt_two_pow_self), min_eq_left h1]

/-- There are at most `2 L D` nodes. -/
theorem nodes_le : nodes.length ≤ 2 * (X.L * X.D) := by
  have h1 := Lemma6_6.card_node hs.valid
  rw [Fintype.card_congr nm, Fintype.card_fin] at h1
  exact_mod_cast h1

theorem sizes : R ≤ 2 ^ X.h ∧ C ≤ 2 ^ (2 * X.h) ∧ X.L * X.D ≤ 2 ^ (2 * X.h) ∧
    R + C + 2 * nodes.length ≤ 6 * (X.L * X.D) ∧ 6 * 2 ^ (2 * X.h) ≤ 2 ^ (4 * X.h) := by
  have h1 := hs.valid.rows_le
  have h2 := hs.valid.cols_le
  rw [Fintype.card_fin] at h1 h2
  have h3 : X.L * X.D ≤ 2 ^ X.h * 2 ^ X.h := Nat.mul_le_mul hs.valid.L_range.2 hs.valid.D_range.2
  have h4 := Nat.le_mul_of_pos_left X.D hs.valid.L_range.1
  have h5 := hs.nodes_le
  have hh := hs.valid.h_ge
  have h6 : 6 * 2 ^ (2 * X.h) ≤ 2 ^ (4 * X.h) := by
    calc 6 * 2 ^ (2 * X.h) ≤ 2 ^ 3 * 2 ^ (2 * X.h) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (3 + 2 * X.h) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← pow_add, ← two_mul] at h3
  exact ⟨h1.trans hs.valid.D_range.2, h2.trans h3, h3, by omega, h6⟩

theorem index_lt : R + C + 2 * nodes.length ≤ 2 ^ (4 * X.h) := by
  obtain ⟨-, -, h1, h2, h3⟩ := hs.sizes
  omega

omit hs in
theorem mem_table {t : ℕ × TreeNode} : t ∈ table nodes ↔ ∃ x, t = ((nm x : ℕ), nodes[nm x]) := by
  unfold table
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    refine ⟨nm.symm ⟨a, ha⟩, ?_⟩
    simp [ha]
  · rintro ⟨x, rfl⟩
    exact ⟨nm x, List.mem_range.2 (nm x).isLt, by simp⟩

theorem root_iff (x : X.Node) : nodes[nm x].2.1 = none ↔ X.IsRoot x x.1.1 := by
  constructor
  · intro h
    refine (Lemma6_6.root_or_parent x).resolve_right ?_
    rintro ⟨y, hy⟩
    rw [((hs.node x).2.1 (nm y)).2 ⟨y, hy, rfl⟩] at h
    cases h
  · intro h
    cases h1 : nodes[nm x].2.1 with
    | none => rfl
    | some a =>
      obtain ⟨y, hy, -⟩ := ((hs.node x).2.1 a).1 h1
      exact absurd hy (Lemma6_6.root_no_parent hs.valid h)

theorem up_root {x : X.Node} (h : X.IsRoot x x.1.1) :
    upE X.h R (R + C) nodes ((nm x : ℕ), nodes[nm x]) =
      (posNum nm (.inl (.inr x)), posNum nm (.inr (.inl x.1.1)),
        2 ^ (65 * X.h - nodes[nm x].2.2.2)) := by
  have h1 : (x.1.1 : ℕ) < 2 ^ (4 * X.h) := by
    have := hs.index_lt
    omega
  rw [upE]
  dsimp only
  rw [(hs.root_iff x).2 h, Option.elim_none, hs.ex_eq, (hs.node x).1, cutN_eq h1]
  rfl

theorem up_parent {x y : X.Node} (h : X.IsParent y x) :
    upE X.h R (R + C) nodes ((nm x : ℕ), nodes[nm x]) =
      (posNum nm (.inl (.inr x)), posNum nm (.inr (.inr y)),
        2 ^ (65 * X.h - 4 + nodes[nm y].2.2.2 - nodes[nm x].2.2.2)) := by
  have h1 : (nm y : ℕ) < 2 ^ (4 * X.h) := by
    have := hs.index_lt
    omega
  rw [upE]
  dsimp only
  rw [((hs.node x).2.1 (nm y)).2 ⟨y, h, rfl⟩, Option.elim_some, hs.ex_eq, cutN_eq h1,
    List.getElem?_eq_getElem (nm y).isLt, Option.elim_some]
  have := hs.ex_eq y
  rw [Fin.getElem_fin] at this
  rw [this]
  rfl

theorem leaf_eq {x : X.Node} {i : Fin R} (h : x.1.2 = .leaf i) :
    leafE X.h lh (R + C) nodes.length rows ((nm x : ℕ), nodes[nm x]) =
      some (posNum nm (.inl (.inl i)), posNum nm (.inr (.inr x)),
        if isNegAt X.h rows i x.1.1 then -2 ^ (65 * X.h - 4 - lh) else 2 ^ (65 * X.h - 4 - lh)) := by
  have h1 := hs.index_lt
  have h2 : (x.1.1 : ℕ) < 2 ^ (4 * X.h) := by omega
  have h3 : (i : ℕ) < 2 ^ (4 * X.h) := by omega
  rw [leafE]
  dsimp only
  rw [((hs.node x).2.2.1 i).2 ⟨i, h, rfl⟩, Option.elim_some, (hs.node x).1, cutN_eq h2, cutN_eq h3]
  rfl

theorem leaf_some {x : X.Node} {e : ℕ × ℕ × ℤ}
    (h : leafE X.h lh (R + C) nodes.length rows ((nm x : ℕ), nodes[nm x]) = some e) :
    ∃ i, x.1.2 = .leaf i := by
  cases h1 : nodes[nm x].2.2.1 with
  | none =>
    rw [leafE] at h
    dsimp only at h
    rw [h1] at h
    cases h
  | some a =>
    obtain ⟨i, hi, -⟩ := ((hs.node x).2.2.1 a).1 h1
    exact ⟨i, hi⟩

omit hs in
theorem two_pow_sub {a b : ℕ} (h : b ≤ a) : (2 : ℝ) ^ (a - b) = 2 ^ a * (2 ^ b)⁻¹ := by
  rw [pow_sub₀ _ (by norm_num) h]

/-- The list has the entries of `A`. -/
theorem entries : Entries X (posNum nm) (65 * X.h)
    (entryList X.h lh R C nodes rows) := by
  have hh := hs.valid.h_ge
  have hinj := posNum_injective nm
  have hmem : ∀ e, e ∈ entryList X.h lh R C nodes rows ↔ ∃ x : X.Node,
      diagE X.h (R + C) nodes.length ((nm x : ℕ), nodes[nm x]) = e ∨
      upE X.h R (R + C) nodes ((nm x : ℕ), nodes[nm x]) = e ∨
      leafE X.h lh (R + C) nodes.length rows ((nm x : ℕ), nodes[nm x]) = some e := by
    intro e
    rw [entryList, List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_filterMap]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩) <;> obtain ⟨x, rfl⟩ := (mem_table (nm := nm)).1 ht
      · exact ⟨x, .inl h⟩
      · exact ⟨x, .inr (.inl h)⟩
      · exact ⟨x, .inr (.inr h)⟩
    · rintro ⟨x, h | h | h⟩
      · exact .inl ⟨_, (mem_table (nm := nm)).2 ⟨x, rfl⟩, h⟩
      · exact .inr (.inl ⟨_, (mem_table (nm := nm)).2 ⟨x, rfl⟩, h⟩)
      · exact .inr (.inr ⟨_, (mem_table (nm := nm)).2 ⟨x, rfl⟩, h⟩)
  have hup : ∀ x : X.Node, (upE X.h R (R + C) nodes ((nm x : ℕ), nodes[nm x])).1 =
      posNum nm (.inl (.inr x)) := by
    intro x
    rcases Lemma6_6.root_or_parent x with h | ⟨y, h⟩
    · rw [hs.up_root h]
    · rw [hs.up_parent h]
  have hleaf : ∀ (x : X.Node) e, leafE X.h lh (R + C) nodes.length rows ((nm x : ℕ), nodes[nm x]) =
      some e → (∃ i, e.1 = posNum nm (.inl (.inl i))) ∧ e.2.1 = posNum nm (.inr (.inr x)) := by
    intro x e h
    obtain ⟨i, hi⟩ := hs.leaf_some h
    rw [hs.leaf_eq hi, Option.some.injEq] at h
    subst h
    exact ⟨⟨i, rfl⟩, rfl⟩
  have htab : (table nodes).Nodup := by
    refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    exact congrArg Prod.fst h
  refine ⟨?_, fun e he => ?_, fun u v huv => ?_⟩
  · rw [entryList, List.map_append, List.map_append, List.map_map, List.map_map, List.map_filterMap,
      List.nodup_append, List.nodup_append]
    refine ⟨List.Nodup.map_on (fun t ht t' ht' h => ?_) htab,
      ⟨List.Nodup.map_on (fun t ht t' ht' h => ?_) htab, List.pairwise_filterMap.2 (htab.imp_of_mem ?_), ?_⟩, ?_⟩
    · obtain ⟨x, rfl⟩ := (mem_table (nm := nm)).1 ht
      obtain ⟨x', rfl⟩ := (mem_table (nm := nm)).1 ht'
      have h1 : posNum nm (.inl (.inr x)) = posNum nm (.inl (.inr x')) := congrArg Prod.fst h
      cases hinj h1
      rfl
    · obtain ⟨x, rfl⟩ := (mem_table (nm := nm)).1 ht
      obtain ⟨x', rfl⟩ := (mem_table (nm := nm)).1 ht'
      have h1 := congrArg Prod.fst h
      dsimp only [Function.comp] at h1
      rw [hup, hup] at h1
      cases hinj h1
      rfl
    · intro t t' ht ht' htt b hb b' hb' hbb
      obtain ⟨x, rfl⟩ := (mem_table (nm := nm)).1 ht
      obtain ⟨x', rfl⟩ := (mem_table (nm := nm)).1 ht'
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 hb'
      have h1 := congrArg Prod.snd hbb
      dsimp only at h1
      rw [(hleaf x e he).2, (hleaf x' e' he').2] at h1
      cases hinj h1
      exact htt rfl
    · intro b hb b' hb' hbb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
      obtain ⟨t', ht', hb'⟩ := List.mem_filterMap.1 hb'
      obtain ⟨x, rfl⟩ := (mem_table (nm := nm)).1 ht
      obtain ⟨x', rfl⟩ := (mem_table (nm := nm)).1 ht'
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hb'
      have h1 := congrArg Prod.fst hbb
      obtain ⟨⟨i, h2⟩, -⟩ := hleaf x' e he
      dsimp only [Function.comp] at h1
      rw [hup, h2] at h1
      cases hinj h1
    · intro b hb b' hb' hbb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
      obtain ⟨x, rfl⟩ := (mem_table (nm := nm)).1 ht
      rcases List.mem_append.1 hb' with hb' | hb'
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hb'
        obtain ⟨x', rfl⟩ := (mem_table (nm := nm)).1 ht'
        have h1 : posNum nm (.inl (.inr x)) = _ := congrArg Prod.fst hbb
        have h2 : posNum nm (.inr (.inr x)) = _ := congrArg Prod.snd hbb
        dsimp only [Function.comp] at h1
        rw [hup] at h1
        cases hinj h1
        rcases Lemma6_6.root_or_parent x with h | ⟨y, h⟩
        · rw [Function.comp, hs.up_root h] at h2
          dsimp only at h2
          cases hinj h2
        · rw [Function.comp, hs.up_parent h] at h2
          dsimp only at h2
          cases hinj h2
          exact Lemma6_6.parent_irrefl hs.valid x h
      · obtain ⟨t', ht', hb'⟩ := List.mem_filterMap.1 hb'
        obtain ⟨x', rfl⟩ := (mem_table (nm := nm)).1 ht'
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hb'
        obtain ⟨⟨i, h2⟩, -⟩ := hleaf x' e he
        have h1 : posNum nm (.inl (.inr x)) = e.1 := congrArg Prod.fst hbb
        rw [h2] at h1
        cases hinj h1
  · obtain ⟨x, h | h | h⟩ := (hmem e).1 he
    · subst h
      refine ⟨.inr x, .inr x, rfl, rfl, ?_, ?_⟩
      · rw [Lemma6_6.A_diag, diagE]
        push_cast
        rw [two_pow_sub (by omega)]
        norm_num
      · rw [Lemma6_6.A_diag]
        norm_num
    · subst h
      have h0 := hs.exp_le x
      have hp := Lemma6_3.p_pos hs.valid x
      rcases Lemma6_6.root_or_parent x with h | ⟨y, h⟩
      · refine ⟨.inr x, .inl x.1.1, by rw [hs.up_root h], by rw [hs.up_root h], ?_, ?_⟩
        · rw [Lemma6_6.A_root h, hs.up_root h, (hs.node x).2.2.2]
          push_cast
          exact two_pow_sub (by omega)
        · rw [Lemma6_6.A_root h]
          exact hp.ne'
      · refine ⟨.inr x, .inr y, by rw [hs.up_parent h], by rw [hs.up_parent h], ?_, ?_⟩
        · rw [Lemma6_6.A_parent hs.valid h, hs.up_parent h, (hs.node x).2.2.2, (hs.node y).2.2.2]
          push_cast
          rw [two_pow_sub (by omega), pow_add, two_pow_sub (by omega)]
          field_simp
          norm_num
        · rw [Lemma6_6.A_parent hs.valid h]
          have := Lemma6_3.p_pos hs.valid y
          positivity
    · obtain ⟨i, hi⟩ := hs.leaf_some h
      rw [hs.leaf_eq hi, Option.some.injEq] at h
      subst h
      have h1 := Lemma6_3.entry_ne_zero hs.valid x i (by simp [hi, RowTree.rows])
      have h2 := Lemma6_6.H_pos hs.valid
      refine ⟨.inl i, .inr x, rfl, rfl, ?_, ?_⟩
      · have hC : C ≤ 2 ^ (4 * X.h) := by
          have := hs.index_lt
          omega
        have hl := hs.lh_le
        rw [Lemma6_6.A_leaf hi, hs.H_eq]
        rw [hs.M_eq] at h1 ⊢
        rw [sign_matrix hs.rows_ok hC h1]
        split_ifs <;>
        · push_cast
          rw [two_pow_sub (by omega), two_pow_sub (by omega)]
          field_simp
          norm_num
      · rw [Lemma6_6.A_leaf hi]
        refine div_ne_zero ?_ (by positivity)
        rcases lt_or_gt_of_ne h1 with h3 | h3
        · rw [sign_neg h3]
          simp
        · rw [sign_pos h3]
          simp
  · rcases u with i | x <;> rcases v with j | y
    · exact absurd rfl huv
    · have h := Lemma6_6.leaf_of_ne_zero huv
      exact ⟨_, (hmem _).2 ⟨y, .inr (.inr (hs.leaf_eq h))⟩, rfl, rfl⟩
    · have h := Lemma6_6.root_of_ne_zero huv
      obtain rfl := h.1
      exact ⟨_, (hmem _).2 ⟨x, .inr (.inl (hs.up_root h))⟩, rfl, rfl⟩
    · by_cases hxy : x = y
      · subst hxy
        exact ⟨_, (hmem _).2 ⟨x, .inl rfl⟩, rfl, rfl⟩
      · exact ⟨_, (hmem _).2 ⟨x, .inr (.inl (hs.up_parent (Lemma6_6.parent_of_ne_zero huv hxy)))⟩,
          rfl, rfl⟩

end Stored

end Trees

end CalcProgram

end MinCostFlowRandomizedNearLinear
