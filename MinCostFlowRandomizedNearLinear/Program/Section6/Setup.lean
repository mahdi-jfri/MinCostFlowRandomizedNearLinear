module

public import MinCostFlowRandomizedNearLinear.Program.Section6Data
public import MinCostFlowRandomizedNearLinear.Program.Section6.EntryList
public import MinCostFlowRandomizedNearLinear.Program.Section6.Loop

/-!
# Lemma 5.6(b): from the stored input to the setting of Section 6

The input describes the data of Definition 6.1. The given approximations give the rounded values of Definition
6.12, as the paragraphs "Work per save" and "Start and end" say. For arguments that the program never uses, the
proposal is rounded exactly.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

open Matrix

/-! ## The parameters -/

/-- The exponent of `H = up(√L)`. -/
def lhOf (L : ℕ) : ℕ := (Nat.size (L - 1) + 1) / 2

/-- The exponent of `T`. -/
def tOf (h q : ℕ) : ℕ := 18 + Nat.size (h - 1) + q

/-- The exponent of the number of ticks. -/
def lTOf (h q : ℕ) : ℕ := tOf h q + 1024 * h

theorem up_eq_pow {x : ℝ} {n : ℕ} (h1 : x ≤ 2 ^ n) (h2 : (2 : ℝ) ^ n < 2 * x) : up x = 2 ^ n := by
  refine le_antisymm (Lemma6_3.up_le ⟨n, by rw [zpow_natCast]⟩ h1) ?_
  by_contra h3
  have hx : 0 < x := by
    have : (0 : ℝ) < 2 ^ n := by positivity
    linarith
  have h4 := Lemma6_3.le_up x
  have h5 : up x = 2 ^ Int.clog 2 x := by rw [up, ite_eq_right (not_le.2 hx)]
  rw [h5] at h3 h4
  rw [not_le, ← zpow_natCast, zpow_lt_zpow_iff_right₀ (by norm_num)] at h3
  have h6 : (2 : ℝ) ^ (Int.clog 2 x + 1) ≤ 2 ^ (n : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_add_one₀ (by norm_num), zpow_natCast] at h6
  linarith

theorem size_bounds {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ Nat.size (n - 1) ∧
    (2 ≤ n → 2 ^ Nat.size (n - 1) < 2 * n) := by
  have h1 := Nat.lt_size_self (n - 1)
  refine ⟨by omega, fun h2 => ?_⟩
  have h3 : 0 < Nat.size (n - 1) := Nat.size_pos.2 (by omega)
  have h4 : 2 ^ (Nat.size (n - 1) - 1) ≤ n - 1 := Nat.lt_size.1 (by omega)
  have h5 : 2 ^ Nat.size (n - 1) = 2 * 2 ^ (Nat.size (n - 1) - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

theorem lhOf_spec {L : ℕ} (hL : 1 ≤ L) : L ≤ 2 ^ (2 * lhOf L) ∧ 2 ^ (2 * lhOf L) < 4 * L := by
  obtain ⟨h1, h2⟩ := size_bounds hL
  unfold lhOf
  constructor
  · exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · by_cases h3 : 2 ≤ L
    · have h4 : 2 ^ (2 * ((Nat.size (L - 1) + 1) / 2)) ≤ 2 ^ (Nat.size (L - 1) + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h4
      have := h2 h3
      omega
    · obtain rfl : L = 1 := by omega
      simp

theorem up_sqrt {L : ℕ} (hL : 1 ≤ L) : up √L = 2 ^ lhOf L := by
  obtain ⟨h1, h2⟩ := lhOf_spec hL
  have h3 : (L : ℝ) ≤ (2 ^ lhOf L) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm]
    exact_mod_cast h1
  have h4 : ((2 : ℝ) ^ lhOf L) ^ 2 < 4 * L := by
    rw [← pow_mul, Nat.mul_comm]
    exact_mod_cast h2
  refine up_eq_pow (Real.sqrt_le_iff.2 ⟨by positivity, h3⟩) ?_
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith

theorem lhOf_le {L h : ℕ} (hh : 1 ≤ h) (hL : 1 ≤ L) (hL' : L ≤ 2 ^ h) : lhOf L ≤ h := by
  have h1 : Nat.size (L - 1) ≤ h := Nat.size_le.2 (by omega)
  unfold lhOf
  omega

theorem size_pred_le (h : ℕ) : Nat.size (h - 1) ≤ h :=
  Nat.size_le.2 (lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_two_pow_self)

/-! ## The data -/

section Data

variable {S ρ : Type*} {good : ℕ → S → ρ → Prop} {τ : S → ℕ} {approx : ℕ × S × ρ × ℤ → ℤ}

/-- The data of Definition 6.1 for an input, a rule, a vector, and trees. -/
noncomputable def dataOf (X : CalcInput S ρ) (rule : Fin X.rows.length → ℝ → ℝ × ℝ) (r : Fin X.cols → ℝ)
    (tree : Fin X.cols → Option (RowTree (Fin X.rows.length))) :
    CalcData (Fin X.rows.length) (Fin X.cols) where
  h := X.h
  D := X.D
  L := X.L
  ε := X.ε
  M := X.M
  r := r
  rule := rule
  tree := tree

variable {X : CalcInput S ρ} (hX : X.IsValid good τ) {rule : Fin X.rows.length → ℝ → ℝ × ℝ}
  {r : Fin X.cols → ℝ} {tree : Fin X.cols → Option (RowTree (Fin X.rows.length))}
include hX

theorem cols_le_pow : X.cols ≤ 2 ^ (2 * X.h) := by
  rw [two_mul, pow_add]
  exact hX.cols_le.trans (Nat.mul_le_mul hX.L_range.2 hX.D_range.2)

theorem treesValid : TreesValid (X.h, X.L, X.rows, X.cols) :=
  ⟨hX.rows, hX.rows_le.trans hX.D_range.2, cols_le_pow hX, hX.col_sum⟩

theorem entry_powTwo (i : Fin X.rows.length) (j : Fin X.cols) (h : X.M i j ≠ 0) :
    IsPowTwo |X.M i j| := by
  obtain ⟨row, h1, -, h3⟩ := row_eq hX.rows i
  obtain ⟨a, ha, haj⟩ := mem_of_matrix_ne_zero h
  rw [h3] at ha
  refine ⟨-(a.2.2 : ℤ), ?_⟩
  rw [CalcInput.M, matrix_of_mem hX.rows h3 h1 ha haj, abs_value, _root_.zpow_neg, zpow_natCast]

theorem card_row (i : Fin X.rows.length) :
    (Finset.univ.filter fun j => X.M i j ≠ 0).card ≤ X.L := by
  obtain ⟨row, h1, -, h3⟩ := row_eq hX.rows i
  refine le_trans ?_ ((row.map Prod.fst).toFinset_card_le.trans
    ((List.length_map _).trans_le (hX.rows.row_length row h1)))
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨a, ha, haj⟩ := mem_of_matrix_ne_zero (Finset.mem_filter.1 hj).2
  rw [h3] at ha
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, haj⟩)

/-- The data are valid. -/
theorem dataOf_valid (hrule : ∀ i, IsRowRule (rule i))
    (h1 : ∀ j T, tree j = some T → IsColumnTree (fun i => X.M i j) T)
    (h2 : ∀ j, tree j = none ↔ ∀ i, X.M i j = 0) : (dataOf X rule r tree).IsValid where
  h_ge := hX.h_ge
  D_range := hX.D_range
  L_range := hX.L_range
  ε_powTwo := ⟨-(X.q : ℤ), by rw [_root_.zpow_neg, zpow_natCast]; rfl⟩
  ε_range := by
    constructor
    · change ((2 ^ X.h) ^ 4)⁻¹ ≤ ((2 : ℝ) ^ X.q)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by have := hX.q_range.2; omega))
    · change ((2 : ℝ) ^ X.q)⁻¹ ≤ 1 / 16
      rw [one_div]
      refine inv_anti₀ (by norm_num) ?_
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hX.q_range.1
  rows_le := (Fintype.card_fin _).trans_le hX.rows_le
  cols_le := (Fintype.card_fin _).trans_le hX.cols_le
  row_entries i := by
    have h := card_row hX i
    convert h <;> rfl
  entry := entry_powTwo hX
  col_sum := hX.col_sum
  isRowRule := hrule
  tree_some := h1
  tree_none := h2

/-- The stored trees describe the data. -/
theorem exists_stored {nodes : List TreeNode} (hv : (dataOf X rule r tree).IsValid)
    (h : StoresTrees (dataOf X rule r tree) nodes) :
    ∃ nm, Stored (dataOf X rule r tree) nodes X.rows (lhOf X.L) nm := by
  obtain ⟨nm, h⟩ := h
  exact ⟨nm, hv, rfl, hX.rows, up_sqrt hX.L_range.1,
    lhOf_le (by have := hX.h_ge; change 1 ≤ X.h; omega) hX.L_range.1 hX.L_range.2, h⟩

theorem T_eq : (dataOf X rule r tree).T = 2 ^ tOf X.h X.q := by
  have hh := hX.h_ge
  obtain ⟨h1, h2⟩ := size_bounds (n := X.h) (by omega)
  have h3 : (1024 * ((dataOf X rule r tree).ell : ℝ) / (dataOf X rule r tree).ε) =
      2 ^ 18 * X.h * 2 ^ X.q := by
    change 1024 * ((256 * X.h : ℕ) : ℝ) / (2 ^ X.q)⁻¹ = _
    rw [div_inv_eq_mul]
    push_cast
    ring
  have h1' : (X.h : ℝ) ≤ 2 ^ Nat.size (X.h - 1) := by exact_mod_cast h1
  have h2' : (2 : ℝ) ^ Nat.size (X.h - 1) < 2 * X.h := by exact_mod_cast h2 (by omega)
  rw [CalcData.T, h3]
  unfold tOf
  refine up_eq_pow ?_ ?_
  · rw [pow_add, pow_add]
    gcongr
  · rw [pow_add, pow_add]
    calc (2 : ℝ) ^ 18 * 2 ^ Nat.size (X.h - 1) * 2 ^ X.q < 2 ^ 18 * (2 * X.h) * 2 ^ X.q := by gcongr
      _ = _ := by ring

theorem ticks_eq : (dataOf X rule r tree).ticks = 2 ^ lTOf X.h X.q := by
  have h1 : (dataOf X rule r tree).T / (dataOf X rule r tree).tick = ((2 ^ lTOf X.h X.q : ℕ) : ℝ) := by
    rw [T_eq hX, CalcData.tick, div_inv_eq_mul, CalcData.bigR, CalcData.ell, ← pow_mul, lTOf, ← pow_add]
    push_cast
    congr 2
    change 256 * X.h * 4 = 1024 * X.h
    omega
  rw [CalcData.ticks, h1, Nat.floor_natCast]

theorem abs_M_le (i : Fin X.rows.length) (j : Fin X.cols) : |X.M i j| ≤ 1 :=
  ((Finset.single_le_sum (f := fun i => |X.M i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (hX.col_sum j)).trans (by norm_num)

/-- If a witness exists, then `r` has entries at most `2 D`. -/
theorem r_le_of_witness {ustar π} (hw : IsWitness X.M rule r X.D X.ε ustar π) (j : Fin X.cols) :
    |r j| ≤ 2 * X.D := by
  rw [← hw.transpose_mul, mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) hw.sum_ustar)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_M_le hX i j)

/-! ## The rounded values -/

/-- The rounded values of Definition 6.12 from the given approximations. -/
theorem exists_rounding (hd : X.Describes approx rule r) (hrow : ∀ i, IsRowRule (rule i)) :
    ∃ Y : Rounding (dataOf X rule r tree),
      (∀ j, Y.r j = rnd (8 * X.h - (X.q + 8)) (X.r.getD j 0) * (dataOf X rule r tree).ρ) ∧
      ∀ (i : Fin X.rows.length) a (ζ : ℤ), X.row[(i : ℕ)]? = some a → |ζ| ≤ 2 ^ (1400 * X.h) →
        Y.u i (ζ / 2 ^ (1100 * X.h)) = rnd (8 * X.h - (X.q + 8) - lhOf X.L)
          (cut (320 * X.h) (approx (X.h, X.par, a, ζ))) * (dataOf X rule r tree).ρ := by
  classical
  have hh := hX.h_ge
  have hq := hX.q_range.2
  have hl := lhOf_le (by omega) hX.L_range.1 hX.L_range.2
  set Z := dataOf X rule r tree with hZ
  have hρ : Z.ρ = (2 ^ (X.q + 8))⁻¹ := by
    change ((2 : ℝ) ^ X.q)⁻¹ / 256 = _
    rw [pow_add, mul_inv]
    norm_num [div_eq_mul_inv]
  have hρ0 : 0 < Z.ρ := by rw [hρ]; positivity
  have hε : X.ε = 256 * Z.ρ := by
    change X.ε = 256 * (X.ε / 256)
    ring
  have hrow' : ∀ i : Fin X.rows.length, ∃ a, X.row[(i : ℕ)]? = some a := fun i =>
    ⟨_, List.getElem?_eq_getElem (i.isLt.trans_eq hX.row_length.symm)⟩
  choose a ha using hrow'
  have hround : ∀ x : ℝ, |(round x : ℝ) - x| ≤ 1 / 2 := fun x => by
    rw [abs_sub_comm]
    exact abs_sub_round x
  have key : ∀ (i : Fin X.rows.length) (ζ : ℤ), |ζ| ≤ 2 ^ (1400 * X.h) →
      |(rnd (8 * X.h - (X.q + 8) - lhOf X.L) (cut (320 * X.h) (approx (X.h, X.par, a i, ζ))) : ℝ) * Z.ρ -
        Z.H * (rule i (ζ / 2 ^ (1100 * X.h))).1| ≤ Z.ρ := by
    intro i ζ hζ
    have h1 := hd.approx_near i (a i) (ha i) ζ hζ
    set t := approx (X.h, X.par, a i, ζ)
    set u := (rule i (ζ / 2 ^ (1100 * X.h))).1 with hu
    have hL1 : (1 : ℝ) ≤ √X.L := Real.one_le_sqrt.2 (by exact_mod_cast hX.L_range.1)
    have hH : Z.H = 2 ^ lhOf X.L := up_sqrt hX.L_range.1
    have hH2 : Z.H ≤ 2 * √X.L := Lemma6_3.up_le_two_mul (Real.sqrt_nonneg _)
    have hHp : 0 < Z.H := by rw [hH]; positivity
    have hε1 : X.ε / (1024 * √X.L) ≤ 1 := by
      have h2 : X.ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      rw [div_le_one (by positivity)]
      linarith
    -- the value has less than `320 h` digits
    have hz : |(ζ : ℝ) / 2 ^ (1100 * X.h)| ≤ 2 ^ (300 * X.h) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (1100 * X.h)), div_le_iff₀ (by positivity),
        ← pow_add, show 300 * X.h + 1100 * X.h = 1400 * X.h by omega]
      exact_mod_cast hζ
    have hu1 : |u| ≤ 1 + 2 ^ (300 * X.h) :=
      ((hrow i).abs_le _).trans (by linarith)
    have ht : t.natAbs < 2 ^ (320 * X.h) := by
      have h2 : |(t : ℝ) / 2 ^ (8 * X.h)| ≤ 2 + 2 ^ (300 * X.h) := by
        have := abs_sub_abs_le_abs_sub ((t : ℝ) / 2 ^ (8 * X.h)) u
        linarith
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (8 * X.h)), div_le_iff₀ (by positivity)] at h2
      have h3 : ((t.natAbs : ℕ) : ℝ) < ((2 ^ (320 * X.h) : ℕ) : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        refine h2.trans_lt ?_
        have h4 : (2 : ℝ) ^ 1 ≤ 2 ^ (300 * X.h) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc (2 + 2 ^ (300 * X.h)) * (2 : ℝ) ^ (8 * X.h)
            ≤ 2 ^ 1 * 2 ^ (300 * X.h) * 2 ^ (8 * X.h) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
          _ = 2 ^ (1 + 300 * X.h + 8 * X.h) := by rw [pow_add, pow_add]
          _ < 2 ^ (320 * X.h) := pow_lt_pow_right₀ (by norm_num) (by omega)
          _ = _ := by push_cast; rfl
      exact_mod_cast h3
    rw [cut_eq ht, rnd_eq_round (by omega)]
    set e := 8 * X.h - (X.q + 8) - lhOf X.L with he
    have hx : (t : ℝ) / 2 ^ e * Z.ρ = Z.H * (t / 2 ^ (8 * X.h)) := by
      have h2 : (2 : ℝ) ^ (8 * X.h) = 2 ^ e * 2 ^ (X.q + 8) * 2 ^ lhOf X.L := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [hρ, hH, h2]
      field_simp
    have h2 := hround ((t : ℝ) / 2 ^ e)
    have h3 : |(round ((t : ℝ) / 2 ^ e) : ℝ) * Z.ρ - t / 2 ^ e * Z.ρ| ≤ 1 / 2 * Z.ρ := by
      rw [← sub_mul, abs_mul, abs_of_pos hρ0]
      exact mul_le_mul_of_nonneg_right h2 hρ0.le
    have h4 : |(t : ℝ) / 2 ^ e * Z.ρ - Z.H * u| ≤ 1 / 2 * Z.ρ := by
      rw [hx, ← mul_sub, abs_mul, abs_of_pos hHp]
      calc Z.H * |(t : ℝ) / 2 ^ (8 * X.h) - u| ≤ 2 * √X.L * (X.ε / (1024 * √X.L)) :=
            mul_le_mul hH2 h1 (abs_nonneg _) (by positivity)
        _ = 1 / 2 * Z.ρ := by
            rw [hε]
            field_simp
            norm_num
    have h5 := abs_sub_le ((round ((t : ℝ) / 2 ^ e) : ℝ) * Z.ρ) (t / 2 ^ e * Z.ρ) (Z.H * u)
    linarith
  have hinj : ∀ ζ ζ' : ℤ, (ζ : ℝ) / 2 ^ (1100 * X.h) = ζ' / 2 ^ (1100 * X.h) → ζ = ζ' := by
    intro ζ ζ' h
    exact_mod_cast (div_left_inj₀ (by positivity : (2 : ℝ) ^ (1100 * X.h) ≠ 0)).1 h
  refine ⟨{ r := fun j => rnd (8 * X.h - (X.q + 8)) (X.r.getD j 0) * Z.ρ
            u := fun i z => if hz : ∃ ζ : ℤ, |ζ| ≤ 2 ^ (1400 * X.h) ∧ z = ζ / 2 ^ (1100 * X.h) then
              rnd (8 * X.h - (X.q + 8) - lhOf X.L)
                (cut (320 * X.h) (approx (X.h, X.par, a i, hz.choose))) * Z.ρ
              else Z.nearest (Z.H * (rule i z).1)
            r_grid := fun j => ⟨_, rfl⟩
            r_near := fun j => ?_
            u_grid := fun i z => ?_
            u_near := fun i z => ?_ }, fun j => rfl, fun i b ζ hb hζ => ?_⟩
  · have h1 := hd.r_near j
    rw [dyadic] at h1
    rw [rnd_eq_round (by omega)]
    set t := X.r.getD (j : ℕ) 0
    have h2 := hround ((t : ℝ) / 2 ^ (8 * X.h - (X.q + 8)))
    have hx : (t : ℝ) / 2 ^ (8 * X.h - (X.q + 8)) * Z.ρ = t / 2 ^ (8 * X.h) := by
      have h2 : (2 : ℝ) ^ (8 * X.h) = 2 ^ (8 * X.h - (X.q + 8)) * 2 ^ (X.q + 8) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hρ, h2]
      field_simp
    have h3 : |(round ((t : ℝ) / 2 ^ (8 * X.h - (X.q + 8))) : ℝ) * Z.ρ - t / 2 ^ (8 * X.h)| ≤
        1 / 2 * Z.ρ := by
      rw [← hx, ← sub_mul, abs_mul, abs_of_pos hρ0]
      exact mul_le_mul_of_nonneg_right h2 hρ0.le
    have h4 := abs_sub_le ((round ((t : ℝ) / 2 ^ (8 * X.h - (X.q + 8))) : ℝ) * Z.ρ) (t / 2 ^ (8 * X.h)) (r j)
    change _ ≤ Z.ρ
    refine h4.trans ?_
    rw [hε] at h1
    linarith
  · split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · split_ifs with hz
    · have h1 := key i _ hz.choose_spec.1
      rw [← hz.choose_spec.2] at h1
      exact h1
    · rw [CalcData.nearest]
      set y := Z.H * (rule i z).1
      have h1 : (round (y / Z.ρ) : ℝ) * Z.ρ - y = ((round (y / Z.ρ) : ℝ) - y / Z.ρ) * Z.ρ := by
        field_simp
      change |(round (y / Z.ρ) : ℝ) * Z.ρ - y| ≤ Z.ρ
      rw [h1, abs_mul, abs_of_pos hρ0]
      have := mul_le_mul_of_nonneg_right (hround (y / Z.ρ)) hρ0.le
      linarith
  · have hz : ∃ ζ' : ℤ, |ζ'| ≤ 2 ^ (1400 * X.h) ∧
        (ζ : ℝ) / 2 ^ (1100 * X.h) = ζ' / 2 ^ (1100 * X.h) := ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [dite_eq_left hz, ← hinj _ _ hz.choose_spec.2]
    rw [ha i, Option.some.injEq] at hb
    rw [hb]

end Data

end CalcProgram

end MinCostFlowRandomizedNearLinear
