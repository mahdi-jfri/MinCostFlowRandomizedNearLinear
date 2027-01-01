module

public import MinCostFlowRandomizedNearLinear.Program.Section6.Passes
public import MinCostFlowRandomizedNearLinear.Program.Section6.Setup

/-!
# Lemma 5.6(b): the program is Algorithm 4

`algorithm` is the whole program. `algorithm_spec` says that it reports failure in the same cases as the box,
and that it returns the vector of Definition 6.18 in all other cases. This needs no witness.
`algorithm_correct` is the case of a witness. Then there is no failure.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

open Matrix

variable {S ρ : Type*} {good : ℕ → S → ρ → Prop} {τ : S → ℕ} {approx : ℕ × S × ρ × ℤ → ℤ}

/-! ## The prepared input -/

/-- Line 1 of Algorithm 4: the numbers `r̃ / ρ`. -/
def rTab (X : CalcInput S ρ) : List ℤ := X.r.map (rnd (8 * X.h - (X.q + 8)))

/-- The number `r̃ / ρ` at a position. -/
def rAt (R : ℕ) (rt : List ℤ) (y : ℕ) : ℤ := if y < R then 0 else (rt[y - R]?).getD 0

/-- The fixed data of the simulation. -/
def netOf (X : CalcInput S ρ) (adj : List (ℕ × List (ℕ × ℤ))) : Net S ρ where
  h := X.h
  q := X.q
  lh := lhOf X.L
  lT := lTOf X.h X.q
  par := X.par
  row := X.row
  adj := adj

/-- The lists of neighbors. -/
def adjIn (X : CalcInput S ρ) (nodes : List TreeNode) : List (ℕ × List (ℕ × ℤ)) :=
  adjOf (entryList X.h (lhOf X.L) X.rows.length X.cols nodes X.rows)

/-- All positions with their entries of `r̃`. -/
def zIn (X : CalcInput S ρ) (nodes : List TreeNode) (rt : List ℤ) : List (ℕ × ℤ) :=
  (List.range (X.rows.length + X.cols + 2 * nodes.length)).map fun y => (y, rAt X.rows.length rt y)

/-- The outputs with their entries of `r̃`. -/
def oIn (X : CalcInput S ρ) (rt : List ℤ) : List (ℕ × ℤ) :=
  (List.range X.cols).map fun j => (X.rows.length + j, rAt X.rows.length rt (X.rows.length + j))

/-- The bound `2^24 H² D T` of line 8 on the number of saves. -/
def boundOf (X : CalcInput S ρ) : ℕ := X.D * 2 ^ (24 + 2 * lhOf X.L + tOf X.h X.q)

/-- Line 1 of Algorithm 4: whether `‖r̃‖ > D`. An entry `a ρ` of `r̃` is larger than `D` in magnitude if
`|a| > D 2^(q + 8)`, because `ρ = 2^-(q + 8)`. -/
def rBig (X : CalcInput S ρ) : Bool :=
  (rTab X).foldl (fun b a => if b then true else decide (X.D * 2 ^ (X.q + 8) < a.natAbs)) false

/-- Lines 2 to 12 of Algorithm 4, for given column trees. `adjIn` makes the lists of the nonzero entries of `A`
(line 2), and `Net.main` has the other lines. -/
def run (approx : ℕ × S × ρ × ℤ → ℤ) (X : CalcInput S ρ) (nodes : List TreeNode) : Option (List ℤ) :=
  (netOf X (adjIn X nodes)).main approx (zIn X nodes (rTab X)) (oIn X (rTab X)) (boundOf X)

/-- The nodes of the column trees for an input. -/
def nodesOf (F : ℕ × ℕ × SparseRows × ℕ → List TreeNode) (X : CalcInput S ρ) : List TreeNode :=
  F (X.h, X.L, X.rows, X.cols)

/-- **Algorithm 4.** The function `F` builds the column trees. Line 1 comes first: it computes `r̃` and reports
failure if `‖r̃‖ > D`. Then `F` builds the trees (line 2), and `run` does the rest.

Three things are only carried out in another way than in the box. The positions with the same save time are
saved one after the other, see `Net.visit`. The loop has a fixed number of passes, see `Net.main`. And numbers
that are read from memory are cut off after `O(h)` bits. Once line 1 has passed, no number is that long, so this
changes nothing. `algorithm_spec` proves that the result is the same. -/
def algorithm (approx : ℕ × S × ρ × ℤ → ℤ) (F : ℕ × ℕ × SparseRows × ℕ → List TreeNode)
    (X : CalcInput S ρ) : Option (List ℤ) :=
  if rBig X then none else run approx X (nodesOf F X)

/-- Algorithm 4 reports failure: in line 1, or in line 8 at some time. -/
def BoxFails {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] (X : CalcData R C)
    (Y : Rounding X) : Prop := (X.D : ℝ) < ‖X.rtilde Y‖ ∨ LoopFails X Y

/-! ## The graph -/

section Graph

variable {X : CalcInput S ρ} (hX : X.IsValid good τ) {rule : Fin X.rows.length → ℝ → ℝ × ℝ}
  {r : Fin X.cols → ℝ} {tree : Fin X.cols → Option (RowTree (Fin X.rows.length))}
  {nodes : List TreeNode} {nm : (dataOf X rule r tree).Node ≃ Fin nodes.length}
  (hs : Stored (dataOf X rule r tree) nodes X.rows (lhOf X.L) nm)

include hs

theorem posNum_lt' (x : (dataOf X rule r tree).Pos) : posNum nm x < 2 ^ (4 * X.h) :=
  (posNum_lt nm x).trans_le hs.index_lt

theorem entries_lt : ∀ e ∈ entryList X.h (lhOf X.L) X.rows.length X.cols nodes X.rows,
    e.1 < 2 ^ (5000 * X.h) ∧ e.2.1 < 2 ^ (5000 * X.h) := by
  intro e he
  obtain ⟨u, v, h1, h2, -⟩ := hs.entries.sound e he
  have h3 : 2 ^ (4 * X.h) ≤ 2 ^ (5000 * X.h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h1, h2]
  exact ⟨(posNum_lt' hs _).trans_le h3, (posNum_lt' hs _).trans_le h3⟩

theorem nbrs_eq (y : ℕ) : (netOf X (adjIn X nodes)).nbrs y =
    nb (entryList X.h (lhOf X.L) X.rows.length X.cols nodes X.rows) y :=
  (adjOf_spec _ (entries_lt hs)).2 y

theorem adj_ok : KeyOk (5000 * X.h) (adjIn X nodes) := (adjOf_spec _ (entries_lt hs)).1

/-- Numbers that are not positions have no neighbors. -/
theorem nb_eq_nil {y : ℕ} (hy : X.rows.length + X.cols + 2 * nodes.length ≤ y) :
    nb (entryList X.h (lhOf X.L) X.rows.length X.cols nodes X.rows) y = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
  obtain ⟨e, he, h⟩ := Entries.mem_nb.1 ha
  obtain ⟨u, v, h1, h2, -⟩ := hs.entries.sound e he
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · have := posNum_lt nm (.inr v)
    omega
  · have := posNum_lt nm (.inl u)
    omega

theorem length_nbrs_le (y : ℕ) : ((netOf X (adjIn X nodes)).nbrs y).length ≤ X.L + 2 := by
  rw [nbrs_eq hs]
  by_cases hy : y < X.rows.length + X.cols + 2 * nodes.length
  · obtain ⟨x, rfl⟩ := posNum_surj nm y hy
    exact hs.entries.length_le (posNum_injective nm) hs.valid x
  · rw [nb_eq_nil hs (not_lt.1 hy)]
    exact Nat.zero_le _

theorem walks_le' (y : ℕ) : walks (netOf X (adjIn X nodes)) y ≤ 15 * X.L := by
  unfold walks
  simp only [nbrs_eq hs]
  by_cases hy : y < X.rows.length + X.cols + 2 * nodes.length
  · obtain ⟨x, rfl⟩ := posNum_surj nm y hy
    exact hs.entries.walks_le (posNum_injective nm) hs.valid x
  · rw [nb_eq_nil hs (not_lt.1 hy)]
    exact Nat.zero_le _

omit hs in
include hX in
theorem lTOf_le : lTOf X.h X.q ≤ 1100 * X.h := by
  have h1 := size_pred_le X.h
  have h2 := hX.h_ge
  have h3 := hX.q_range.2
  unfold lTOf tOf
  omega

include hX in
theorem netGr : NetGr (netOf X (adjIn X nodes)) (X.rows.length + X.cols + 2 * nodes.length) where
  num := ⟨hX.h_ge, hX.q_range.2, hs.lh_le, lTOf_le hX⟩
  P_le := hs.index_lt
  nbr y hy a ha := by
    rw [nbrs_eq hs] at ha
    obtain ⟨x, rfl⟩ := posNum_surj nm y hy
    obtain ⟨x', h1, -⟩ := hs.entries.nb_sound (posNum_injective nm) x a ha
    refine ⟨h1 ▸ posNum_lt nm x', (hs.entries.coeff_le (posNum_injective nm) hs.valid x a ha).trans_lt
      (Nat.pow_lt_pow_right (by norm_num) ?_)⟩
    have := hX.h_ge
    change 65 * X.h < 100 * X.h
    omega

/-- The simulation describes the setting of Section 6. -/
theorem link (hX : X.IsValid good τ) {Y : Rounding (dataOf X rule r tree)}
    (h1 : ∀ j, Y.r j = rnd (8 * X.h - (X.q + 8)) (X.r.getD j 0) * (dataOf X rule r tree).ρ)
    (h2 : ∀ (i : Fin X.rows.length) a (ζ : ℤ), X.row[(i : ℕ)]? = some a → |ζ| ≤ 2 ^ (1400 * X.h) →
        Y.u i (ζ / 2 ^ (1100 * X.h)) = rnd (8 * X.h - (X.q + 8) - lhOf X.L)
          (cut (320 * X.h) (approx (X.h, X.par, a, ζ))) * (dataOf X rule r tree).ρ)
    (h3 : ∀ j, |r j| ≤ 2 * X.D) :
    Link (dataOf X rule r tree) Y (netOf X (adjIn X nodes)) approx
      (X.rows.length + X.cols + 2 * nodes.length) (posNum nm) (rAt X.rows.length (rTab X)) where
  h_eq := rfl
  ε_eq := rfl
  H_eq := hs.H_eq
  ticks_eq := by
    rw [ticks_eq hX]
    rfl
  valid := hs.valid
  r_le := h3
  gr := netGr hX hs
  inj := posNum_injective nm
  lt := posNum_lt nm
  surj := posNum_surj nm
  co x x' := by
    rw [nbrs_eq hs]
    exact hs.entries.co_nb (posNum_injective nm) x x'
  nbr_iff x x' := by
    rw [nbrs_eq hs]
    constructor
    · rintro ⟨a, ha, h4⟩
      obtain ⟨x'', h5, -, h6⟩ := hs.entries.nb_sound (posNum_injective nm) x a ha
      obtain rfl := posNum_injective nm (h4.symm.trans h5)
      exact h6
    · intro h4
      by_contra h5
      have h7 : co (nb (entryList X.h (lhOf X.L) X.rows.length X.cols nodes X.rows) (posNum nm x))
          (posNum nm x') = 0 := Entries.co_eq_zero fun a ha h' => h5 ⟨a, ha, h'⟩
      have h6 := hs.entries.co_nb (posNum_injective nm) x x'
      refine absurd (h6.symm.trans ((congrArg _ h7).trans Int.cast_zero)) ?_
      exact mul_ne_zero (by positivity) h4
  u_node x s1 hx := by
    have h4 : X.rows.length ≤ posNum nm x := by
      rcases x with (i | x) | (j | x)
      · exact absurd rfl (hx i)
      all_goals
        simp only [posNum]
        omega
    have h5 : (netOf X (adjIn X nodes)).row[posNum nm x]? = none :=
      List.getElem?_eq_none (hX.row_length.trans_le h4)
    rw [Net.uOf, Net.uRaw, h5]
    rfl
  u_input i s1 hs1 := by
    set E := netOf X (adjIn X nodes) with hE
    have hh := hX.h_ge
    have hEh : E.h = X.h := rfl
    have hEq : E.q = X.q := rfl
    have hElh : E.lh = lhOf X.L := rfl
    have hq := hX.q_range.2
    have hl : lhOf X.L ≤ X.h := hs.lh_le
    have hg : E.g = 1024 * X.h + X.q + 8 := rfl
    have hi : (i : ℕ) < X.row.length := i.isLt.trans_eq hX.row_length.symm
    have h4 : E.row[posNum nm (.inl (.inl i))]? = some X.row[(i : ℕ)] := List.getElem?_eq_getElem hi
    set ζ := s1 * 2 ^ (1100 * E.h - (E.g + 65 * E.h + E.lh)) with hζ
    have h5 : ζ.natAbs < 2 ^ (1400 * E.h) := by
      rw [hζ, Int.natAbs_mul, Int.natAbs_pow]
      refine (Nat.mul_lt_mul_of_pos_right hs1 (Nat.pow_pos (by norm_num))).trans_le (le_of_eq ?_)
      change 2 ^ _ * 2 ^ _ = _
      rw [← pow_add]
      congr 1
      omega
    have h6 : |ζ| ≤ 2 ^ (1400 * X.h) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h5.le
    have h7 : (s1 : ℝ) / 2 ^ (E.g + 65 * E.h + E.lh) = ζ / 2 ^ (1100 * X.h) := by
      have h8 : (2 : ℝ) ^ (1100 * X.h) = 2 ^ (E.g + 65 * E.h + E.lh) *
          2 ^ (1100 * E.h - (E.g + 65 * E.h + E.lh)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hζ, h8]
      push_cast
      field_simp
    have h8 : (dataOf X rule r tree).ρ = (2 ^ (X.q + 8))⁻¹ := by
      change ((2 : ℝ) ^ X.q)⁻¹ / 256 = _
      rw [pow_add, mul_inv]
      norm_num [div_eq_mul_inv]
    rw [h7, h2 i _ ζ (List.getElem?_eq_getElem hi) h6, Net.uOf, Net.uRaw, h4, Net.arg, cut_eq h5, h8]
    have h9 : (2 : ℝ) ^ (E.g + 65 * E.h) = 2 ^ (E.g + 65 * E.h - (E.q + 8)) * 2 ^ (X.q + 8) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h9]
    simp only [Option.elim, Net.uFin]
    push_cast
    rw [hEh, hEq, hElh]
    field_simp
    rfl
  r_eq x := by
    rcases x with (i | x) | (j | x)
    · have h4 : posNum nm (.inl (.inl i)) < X.rows.length := i.isLt
      rw [rAt, ite_eq_left h4]
      simp [CalcData.rtilde]
    · have h4 : ¬posNum nm (.inl (.inr x)) < X.rows.length := by simp only [posNum]; omega
      have h5 : (rTab X).length ≤ posNum nm (.inl (.inr x)) - X.rows.length := by
        rw [rTab, List.length_map, hX.r_length]
        simp only [posNum]
        omega
      rw [rAt, ite_eq_right h4, List.getElem?_eq_none h5]
      simp [CalcData.rtilde]
    · have h4 : ¬posNum nm (.inr (.inl j)) < X.rows.length := by simp only [posNum]; omega
      have h5 : posNum nm (.inr (.inl j)) - X.rows.length = j := by simp only [posNum]; omega
      have h6 : (j : ℕ) < X.r.length := j.isLt.trans_eq hX.r_length.symm
      change _ = Y.r j
      rw [rAt, ite_eq_right h4, h5, h1, rTab, List.getElem?_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h6]
      rfl
    · have h4 : ¬posNum nm (.inr (.inr x)) < X.rows.length := by simp only [posNum]; omega
      have h5 : (rTab X).length ≤ posNum nm (.inr (.inr x)) - X.rows.length := by
        rw [rTab, List.length_map, hX.r_length]
        simp only [posNum]
        omega
      rw [rAt, ite_eq_right h4, List.getElem?_eq_none h5]
      simp [CalcData.rtilde]

omit hs in
include hX in
/-- The bound of line 8. -/
theorem boundOf_cast (hH : (dataOf X rule r tree).H = 2 ^ lhOf X.L) : ((boundOf X : ℕ) : ℝ) =
    2 ^ 24 * (dataOf X rule r tree).H ^ 2 * (dataOf X rule r tree).D * (dataOf X rule r tree).T := by
  rw [T_eq hX, hH]
  change _ = (2 : ℝ) ^ 24 * (2 ^ lhOf X.L) ^ 2 * X.D * 2 ^ tOf X.h X.q
  rw [boundOf]
  push_cast
  rw [pow_add, pow_add, ← pow_mul, Nat.mul_comm (lhOf X.L)]
  ring

include hX in
/-- The number of passes is less than `2^(4000 h)`, so the number of saves is never cut off. -/
theorem bound_lt : boundOf X + (X.rows.length + X.cols + 2 * nodes.length) < 2 ^ (4000 * X.h) := by
  have h1 := size_pred_le X.h
  have h2 := hX.h_ge
  have h3 := hX.q_range.2
  have h4 : lhOf X.L ≤ X.h := hs.lh_le
  have h5 : boundOf X ≤ 2 ^ (3000 * X.h) := by
    refine (Nat.mul_le_mul_right _ hX.D_range.2).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by unfold tOf; omega)
  have h6 : X.rows.length + X.cols + 2 * nodes.length ≤ 2 ^ (3000 * X.h) :=
    (show _ ≤ 2 ^ (4 * X.h) from hs.index_lt).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h7 : 2 ^ (3000 * X.h + 1) < 2 ^ (4000 * X.h) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h7
  omega

omit hs in
include hX in
/-- The test of line 1. -/
theorem rBig_iff {Y : Rounding (dataOf X rule r tree)}
    (h1 : ∀ j, Y.r j = rnd (8 * X.h - (X.q + 8)) (X.r.getD j 0) * (dataOf X rule r tree).ρ) :
    rBig X = true ↔ ((dataOf X rule r tree).D : ℝ) < ‖(dataOf X rule r tree).rtilde Y‖ := by
  have hρ : (dataOf X rule r tree).ρ = (2 ^ (X.q + 8))⁻¹ := by
    change ((2 : ℝ) ^ X.q)⁻¹ / 256 = _
    rw [pow_add, mul_inv]
    norm_num [div_eq_mul_inv]
  have key : ∀ a : ℤ, X.D * 2 ^ (X.q + 8) < a.natAbs ↔ (X.D : ℝ) < |a * (dataOf X rule r tree).ρ| := by
    intro a
    rw [hρ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ (X.q + 8))⁻¹), ← div_eq_mul_inv,
      lt_div_iff₀ (by positivity), ← Nat.cast_lt (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rfl
  rw [rBig, foldl_or, Bool.false_or, List.any_eq_true, ← not_iff_not, not_lt,
    pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  simp only [decide_eq_true_eq, not_exists, not_and]
  constructor
  · rintro h ((i | x) | (j | x))
    · simp [CalcData.rtilde]
    · simp [CalcData.rtilde]
    · have h6 : (j : ℕ) < X.r.length := j.isLt.trans_eq hX.r_length.symm
      have h7 := h (rnd (8 * X.h - (X.q + 8)) (X.r.getD j 0)) (List.mem_map.2 ⟨_, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h6]
        exact List.getElem_mem h6, rfl⟩)
      rw [key, ← h1, not_lt] at h7
      exact h7
    · simp [CalcData.rtilde]
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hb
    have h6 := h (.inr (.inl ⟨n, hn.trans_eq hX.r_length⟩))
    rw [Real.norm_eq_abs] at h6
    change |Y.r ⟨n, _⟩| ≤ _ at h6
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn] at h6
    rw [key, not_lt]
    exact h6

omit hs in
include hX in
/-- If line 1 passes, then `‖r‖ ≤ 2 D`. -/
theorem r_le_of_rtilde {Y : Rounding (dataOf X rule r tree)}
    (h : ‖(dataOf X rule r tree).rtilde Y‖ ≤ (dataOf X rule r tree).D) (j : Fin X.cols) :
    |r j| ≤ 2 * X.D := by
  have h1 : |Y.r j| ≤ X.D := (norm_le_pi_norm ((dataOf X rule r tree).rtilde Y) (.inr (.inl j))).trans h
  have h2 : |Y.r j - r j| ≤ (dataOf X rule r tree).ρ := Y.r_near j
  have h3 : (dataOf X rule r tree).ρ ≤ 1 := by
    change ((2 : ℝ) ^ X.q)⁻¹ / 256 ≤ 1
    have : ((2 : ℝ) ^ X.q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have h4 : (1 : ℝ) ≤ X.D := by exact_mod_cast hX.D_range.1
  have h5 := abs_sub_abs_le_abs_sub (r j) (Y.r j)
  rw [abs_sub_comm] at h5
  linarith

omit hs in
include hX in
/-- If a witness exists, then line 1 does not report failure: `‖r̃‖ ≤ D / 2 + ρ ≤ D`. -/
theorem rtilde_le (Y : Rounding (dataOf X rule r tree)) {ustar π}
    (hw : IsWitness X.M rule r X.D X.ε ustar π) :
    ‖(dataOf X rule r tree).rtilde Y‖ ≤ (dataOf X rule r tree).D := by
  have h0 : (1 : ℝ) ≤ X.D := by exact_mod_cast hX.D_range.1
  have hj : ∀ j, |Y.r j| ≤ X.D := by
    intro j
    have h1 : |r j| ≤ (2 ^ 16)⁻¹ * (2 * X.D) := by
      rw [← hw.transpose_mul, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hw.sum_ustar (by norm_num))))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := fun i => |X.M i j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hX.col_sum j)) (abs_nonneg _)
    have h2 : |Y.r j - r j| ≤ (dataOf X rule r tree).ρ := Y.r_near j
    have h3 : (dataOf X rule r tree).ρ ≤ 1 / 256 := by
      change ((2 : ℝ) ^ X.q)⁻¹ / 256 ≤ 1 / 256
      have : ((2 : ℝ) ^ X.q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    have h4 := abs_sub_abs_le_abs_sub (Y.r j) (r j)
    norm_num at h1
    linarith
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 ?_
  rintro ((i | x) | (j | x))
  · simp [CalcData.rtilde]
  · simp [CalcData.rtilde]
  · exact hj j
  · simp [CalcData.rtilde]

end Graph

section Spec

variable {X : CalcInput S ρ} {rule : Fin X.rows.length → ℝ → ℝ × ℝ}
  {r : Fin X.cols → ℝ} {tree : Fin X.cols → Option (RowTree (Fin X.rows.length))}
  {F : ℕ × ℕ × SparseRows × ℕ → List TreeNode}
  {nm : (dataOf X rule r tree).Node ≃ Fin (nodesOf F X).length}
  (hs : Stored (dataOf X rule r tree) (nodesOf F X) X.rows (lhOf X.L) nm)
include hs

/-- **The program is Algorithm 4.** For some rounded values as in Definition 6.12, the program reports failure
exactly if line 1 or line 8 of the box does so, and it returns the vector of Definition 6.18 otherwise. -/
theorem algorithm_spec (hX : X.IsValid good τ) (hd : X.Describes approx rule r) :
    ∃ Y : Rounding (dataOf X rule r tree),
      (BoxFails (dataOf X rule r tree) Y ∧ algorithm approx F X = none) ∨
      (¬BoxFails (dataOf X rule r tree) Y ∧ ∃ out, algorithm approx F X = some out ∧
        (fun j : Fin X.cols => (out.getD j 0 : ℝ) * (X.ε / (256 * up √X.L ^ 2))) =
          (dataOf X rule r tree).output Y) := by
  obtain ⟨Y, h1, h2⟩ := exists_rounding (tree := tree) hX hd hd.isRowRule
  refine ⟨Y, ?_⟩
  by_cases hb : rBig X = true
  · exact .inl ⟨.inl ((rBig_iff hX h1).1 hb), by rw [algorithm, ite_eq_left hb]⟩
  have hr : ¬((dataOf X rule r tree).D : ℝ) < ‖(dataOf X rule r tree).rtilde Y‖ :=
    fun h => hb ((rBig_iff hX h1).2 h)
  have L := link hs hX h1 h2 (r_le_of_rtilde hX (not_lt.1 hr))
  have hl : (zIn X (nodesOf F X) (rTab X)).length =
      X.rows.length + X.cols + 2 * (nodesOf F X).length := by simp [zIn]
  have h3 := loop_spec L (boundOf_cast hX hs.H_eq) (bound_lt hX hs)
  dsimp only at h3
  rw [algorithm, ite_eq_right hb, run, Net.main, hl]
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4, k, h5⟩
  · refine .inl ⟨.inr h4, ite_eq_right ?_⟩
    exact fun h => Bool.false_ne_true (h3.symm.trans h)
  · refine .inr ⟨fun h => h.elim hr h4, _, ite_eq_left h3, ?_⟩
    funext j
    rw [← entry_cast L h5 j, List.getD_eq_getElem?_getD, oIn, List.map_map, List.getElem?_map,
      List.getElem?_range j.isLt, ← div_div]
    rfl

/-- If a witness exists, then the program returns a price calculation. -/
theorem algorithm_correct (hX : X.IsValid good τ) (hd : X.Describes approx rule r) {ustar π}
    (hw : IsWitness X.M rule r X.D X.ε ustar π) : ∃ out, algorithm approx F X = some out ∧
      ∃ avg, IsPriceCalculation X.M rule r X.D X.ε (X.value out) avg := by
  have hw' : IsWitness (dataOf X rule r tree).M (dataOf X rule r tree).rule (dataOf X rule r tree).r
    (dataOf X rule r tree).D (dataOf X rule r tree).ε ustar π := hw
  obtain ⟨Y, ⟨h1, -⟩ | ⟨-, out, h1, h2⟩⟩ := algorithm_spec hs hX hd
  · rcases h1 with h1 | h1
    · exact absurd h1 (not_lt.2 (rtilde_le hX Y hw))
    · exact absurd h1 (not_loopFails hs.valid hw')
  · obtain ⟨avg, -, h3⟩ := CalcData.lemma_5_6_a hs.valid Y hw'
    refine ⟨out, h1, avg, ?_⟩
    rw [show X.value out = (dataOf X rule r tree).output Y from h2]
    exact h3

end Spec

/-- The output has one entry for each column, and the entries have `O(h)` bits. -/
theorem algorithm_out {X : CalcInput S ρ} {F : ℕ × ℕ × SparseRows × ℕ → List TreeNode} {out : List ℤ}
    (h : algorithm approx F X = some out) : out.length = X.cols ∧ ∀ a ∈ out, |a| ≤ 2 ^ (300 * X.h) := by
  rw [algorithm, run, Net.main] at h
  split_ifs at h
  rw [Option.some.injEq] at h
  subst h
  refine ⟨by simp [oIn], fun a ha => ?_⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (natAbs_cut_lt _ _).le

end CalcProgram

end MinCostFlowRandomizedNearLinear
