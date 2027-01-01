module

public import MinCostFlowRandomizedNearLinear.Program.Section6.Correct
public import MinCostFlowRandomizedNearLinear.Program.Section6.CostEntries
public import MinCostFlowRandomizedNearLinear.Program.Section6.CostOutput

/-!
# Lemma 5.6(b): the running time

The bounds are those of the proof of Lemma 5.6(b): `O(L D)` nodes and positions, `O(L)` walks of length at most
two, and `O(D L h / ε)` saves.
`rBig_comp` is the time of line 1, `run_comp` the time of the other lines, and `algorithm_comp` the time of the
whole program.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

variable {S ρ : Type*} {good : ℕ → S → ρ → Prop} {τ : S → ℕ} {approx : ℕ × S × ρ × ℤ → ℤ}

/-- The bound of Lemma 5.6(b). -/
def timeOf (τ : S → ℕ) (X : CalcInput S ρ) : ℕ := X.D * X.L ^ 2 * X.h * τ X.par * 2 ^ X.q

/-! ## Inequalities -/

section Bounds

variable {X : CalcInput S ρ} (hX : X.IsValid good τ)
include hX

omit hX in
theorem le_timeOf (c : ℕ) {a l t : ℕ} (hl : l ≤ X.L ^ 2) (ht : t ≤ X.h * τ X.par)
    (ha : a ≤ c * (X.D * l * t)) : a ≤ c * (timeOf τ X + 1) := by
  refine ha.trans (Nat.mul_le_mul_left c (Nat.le_succ_of_le ?_))
  calc X.D * l * t ≤ X.D * X.L ^ 2 * (X.h * τ X.par) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) ht
    _ = X.D * X.L ^ 2 * X.h * τ X.par * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_two_pow)

omit hX in
theorem L_le_sq : X.L ≤ X.L ^ 2 := Nat.le_self_pow (by norm_num) _

theorem τ_pos : 1 ≤ τ X.par := le_trans (by have := hX.h_ge; omega) hX.le_τ

theorem h_le_mul : X.h ≤ X.h * τ X.par := Nat.le_mul_of_pos_right _ (τ_pos hX)

theorem τ_le_mul : τ X.par ≤ X.h * τ X.par :=
  Nat.le_mul_of_pos_left _ (by have := hX.h_ge; omega)

theorem h_le_time : X.h ≤ 1 * (timeOf τ X + 1) := by
  refine le_timeOf 1 (l := X.L) (t := X.h) L_le_sq (h_le_mul hX) ?_
  rw [one_mul]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hX.D_range.1 hX.L_range.1)

/-- The bound on the number of passes, for `n` positions. -/
theorem passes_le {n : ℕ} (hn : n ≤ 6 * (X.L * X.D)) :
    boundOf X + n + 1 ≤ 2 ^ 46 * (X.D * X.L * X.h * 2 ^ X.q) := by
  have h1 := (lhOf_spec hX.L_range.1).2
  have h2 := (size_bounds (n := X.h) (by have := hX.h_ge; omega)).2 (by have := hX.h_ge; omega)
  have h3 : boundOf X ≤ 2 ^ 45 * (X.D * X.L * X.h * 2 ^ X.q) := by
    unfold boundOf tOf
    calc X.D * 2 ^ (24 + 2 * lhOf X.L + (18 + Nat.size (X.h - 1) + X.q))
        = 2 ^ 42 * X.D * 2 ^ (2 * lhOf X.L) * 2 ^ Nat.size (X.h - 1) * 2 ^ X.q := by
          simp only [pow_add]
          ring
      _ ≤ 2 ^ 42 * X.D * (4 * X.L) * (2 * X.h) * 2 ^ X.q := by gcongr
      _ = _ := by ring
  have h4 : 1 ≤ X.D * X.L * X.h * 2 ^ X.q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hX.D_range.1
    hX.L_range.1) (by have := hX.h_ge; omega)) (Nat.two_pow_pos _)
  have h5 : X.L * X.D ≤ X.D * X.L * X.h * 2 ^ X.q := by
    rw [Nat.mul_comm X.L, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by have := hX.h_ge; omega) (Nat.two_pow_pos _))
  omega

theorem passes_time {n : ℕ} (hn : n ≤ 6 * (X.L * X.D)) :
    (boundOf X + n + 1) * ((15 * X.L + 1) * τ X.par + 1) ≤ 2 ^ 51 * (timeOf τ X + 1) := by
  have h1 : (15 * X.L + 1) * τ X.par + 1 ≤ 17 * (X.L * τ X.par) := by
    have h2 := Nat.mul_le_mul_right (τ X.par) hX.L_range.1
    have h3 := τ_pos hX
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  calc (boundOf X + n + 1) * ((15 * X.L + 1) * τ X.par + 1)
      ≤ 2 ^ 46 * (X.D * X.L * X.h * 2 ^ X.q) * (17 * (X.L * τ X.par)) :=
        Nat.mul_le_mul (passes_le hX hn) h1
    _ = 2 ^ 46 * 17 * timeOf τ X := by unfold timeOf; ring
    _ ≤ 2 ^ 51 * (timeOf τ X + 1) := Nat.mul_le_mul (by norm_num) (Nat.le_succ _)

/-- A sum over at most `6 L D` positions. -/
theorem pos_time {n : ℕ} (hn : n ≤ 6 * (X.L * X.D)) :
    (n * (X.L + 3) + n + 1) * τ X.par ≤ 31 * (timeOf τ X + 1) := by
  refine le_timeOf 31 (l := X.L ^ 2) le_rfl (τ_le_mul hX) ?_
  rw [← Nat.mul_assoc 31]
  refine Nat.mul_le_mul_right _ ?_
  have h1 : n * (X.L + 3) ≤ 6 * (X.L * X.D) * (4 * X.L) :=
    Nat.mul_le_mul hn (by have := hX.L_range.1; omega)
  have h2 : 6 * (X.L * X.D) * (4 * X.L) = 24 * (X.D * X.L ^ 2) := by ring
  have h3 : X.L * X.D ≤ X.D * X.L ^ 2 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ L_le_sq
  have h4 : 1 ≤ X.D * X.L ^ 2 := Nat.mul_pos hX.D_range.1 (Nat.pow_pos hX.L_range.1)
  omega

/-- A constant number of formulas for each position. -/
theorem pos_time' {n : ℕ} (hn : n ≤ 6 * (X.L * X.D)) : n * (X.h + 1) ≤ 12 * (timeOf τ X + 1) := by
  refine le_timeOf 12 (l := X.L) L_le_sq (h_le_mul hX) ?_
  have hh := hX.h_ge
  calc n * (X.h + 1) ≤ 6 * (X.L * X.D) * (2 * X.h) := Nat.mul_le_mul hn (by omega)
    _ = _ := by ring

theorem entry_time {n : ℕ} (hn : n ≤ 2 * (X.L * X.D)) :
    n * ((X.L + 1) * X.h) ≤ 4 * (timeOf τ X + 1) := by
  refine le_timeOf 4 (l := X.L ^ 2) le_rfl (h_le_mul hX) ?_
  calc n * ((X.L + 1) * X.h) ≤ 2 * (X.L * X.D) * ((2 * X.L) * X.h) :=
        Nat.mul_le_mul hn (Nat.mul_le_mul_right _ (by have := hX.L_range.1; omega))
    _ = _ := by ring

theorem adj_time {n : ℕ} (hn : n ≤ 6 * (X.L * X.D)) :
    n * (X.h + (X.L + 2) + 1) ≤ 30 * (timeOf τ X + 1) := by
  refine le_timeOf 30 (l := X.L ^ 2) le_rfl (h_le_mul hX) ?_
  have hh := hX.h_ge
  have h1 : X.h ≤ X.L * X.h := Nat.le_mul_of_pos_left _ hX.L_range.1
  have h2 : X.L ≤ X.L * X.h := Nat.le_mul_of_pos_right _ (by omega)
  calc n * (X.h + (X.L + 2) + 1) ≤ 6 * (X.L * X.D) * (5 * (X.L * X.h)) := Nat.mul_le_mul hn (by omega)
    _ = _ := by ring

theorem trees_time : (X.rows.length * X.L + X.cols) * X.h ^ 2 ≤ 2 * (timeOf τ X + 1) := by
  refine le_timeOf 2 (l := X.L) (t := X.h ^ 2) L_le_sq
    (by rw [sq]; exact Nat.mul_le_mul_left _ hX.le_τ) ?_
  have h1 := Nat.mul_le_mul_right X.L hX.rows_le
  have h2 : X.cols ≤ X.D * X.L := by rw [Nat.mul_comm]; exact hX.cols_le
  rw [← Nat.mul_assoc 2]
  exact Nat.mul_le_mul_right _ (by omega)

end Bounds

/-! ## The program -/

section Program

variable {A : Layout S} {B : Layout ρ}

theorem inP {dom : CalcInput S ρ → Prop} {sz t : CalcInput S ρ → ℕ} : Computes (CalcInput.layout A B)
    (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod (SparseRows.layout.prod
    (Layout.nat.prod (Layout.int.list.prod (A.prod B.list))))))))
    (fun X => (X.h, X.D, X.L, X.q, X.rows, X.cols, X.r, X.par, X.row)) dom sz t :=
  zero' (Computes.rewire _ id fun _ _ _ _ h => h)

variable {sz t : CalcInput S ρ → ℕ} {dom : CalcInput S ρ → Prop}

theorem h_c : Computes (CalcInput.layout A B) .nat CalcInput.h dom sz t := fst' inP
theorem D_c : Computes (CalcInput.layout A B) .nat CalcInput.D dom sz t := fst' (snd' inP)
theorem L_c : Computes (CalcInput.layout A B) .nat CalcInput.L dom sz t := fst' (snd' (snd' inP))
theorem q_c : Computes (CalcInput.layout A B) .nat CalcInput.q dom sz t := fst' (snd' (snd' (snd' inP)))
theorem rows_c : Computes (CalcInput.layout A B) SparseRows.layout CalcInput.rows dom sz t :=
  fst' (snd' (snd' (snd' (snd' inP))))
theorem cols_c : Computes (CalcInput.layout A B) .nat CalcInput.cols dom sz t :=
  fst' (snd' (snd' (snd' (snd' (snd' inP)))))
theorem r_c : Computes (CalcInput.layout A B) Layout.int.list CalcInput.r dom sz t :=
  fst' (snd' (snd' (snd' (snd' (snd' (snd' inP))))))
theorem par_c : Computes (CalcInput.layout A B) A CalcInput.par dom sz t :=
  fst' (snd' (snd' (snd' (snd' (snd' (snd' (snd' inP)))))))
theorem row_c : Computes (CalcInput.layout A B) B.list CalcInput.row dom sz t :=
  snd' (snd' (snd' (snd' (snd' (snd' (snd' (snd' inP)))))))

theorem h_e : PE (CalcInput.layout A B) CalcInput.h (CalcInput.IsValid good τ) fun X => X.h :=
  .of_le h_c fun _ _ => le_rfl

theorem q_e : PE (CalcInput.layout A B) CalcInput.q (CalcInput.IsValid good τ) fun X => X.h :=
  ⟨q_c, 4, fun _ hX => hX.q_range.2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

theorem D_p : PN (CalcInput.layout A B) CalcInput.D (CalcInput.IsValid good τ) fun X => X.h :=
  ⟨D_c, 1, fun X hX => hX.D_range.2.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by dsimp only; omega))⟩

theorem L_p : PN (CalcInput.layout A B) CalcInput.L (CalcInput.IsValid good τ) fun X => X.h :=
  ⟨L_c, 1, fun X hX => hX.L_range.2.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by dsimp only; omega))⟩

theorem lh_e : PE (CalcInput.layout A B) (fun X => lhOf X.L) (CalcInput.IsValid good τ) fun X => X.h :=
  .half (.add (.size (L_p.sub (.const 1))) (.const 1))

theorem t_e : PE (CalcInput.layout A B) (fun X => tOf X.h X.q) (CalcInput.IsValid good τ) fun X => X.h :=
  .add (.add (.const 18) (.size (h_e.pn.sub (.const 1)))) q_e

theorem lT_e : PE (CalcInput.layout A B) (fun X => lTOf X.h X.q) (CalcInput.IsValid good τ) fun X => X.h :=
  .add t_e (h_e.cmul 1024)

theorem bound_p : PN (CalcInput.layout A B) boundOf (CalcInput.IsValid good τ) fun X => X.h :=
  .mul D_p (.pow (.add (.add (.const 24) (lh_e.cmul 2)) t_e))

theorem rTab_comp : Computes (CalcInput.layout A B) Layout.int.list rTab (CalcInput.IsValid good τ) (fun X => X.h)
    (timeOf τ) := by
  refine map' (l := CalcInput.r) (f := fun X a => rnd (8 * X.h - (X.q + 8)) a) (t := fun X _ => X.h) r_c ?_ 12
    fun X hX => ?_
  · have hl : ∀ p : CalcInput S ρ × ℤ, p.1.IsValid good τ ∧ p.2 ∈ p.1.r → p.1.IsValid good τ := fun p h => h.1
    have hh : PE ((CalcInput.layout A B).prod .int) (fun p : CalcInput S ρ × ℤ => p.1.h)
        (fun p => p.1.IsValid good τ ∧ p.2 ∈ p.1.r) fun p => p.1.h :=
      .of_le (lift' (h_e (good := good) (τ := τ)).1 hl) fun _ _ => le_rfl
    have hq : PE ((CalcInput.layout A B).prod .int) (fun p : CalcInput S ρ × ℤ => p.1.q)
        (fun p => p.1.IsValid good τ ∧ p.2 ∈ p.1.r) fun p => p.1.h :=
      ⟨lift' (q_e (good := good) (τ := τ)).1 hl, 4, fun p hp =>
        hp.1.q_range.2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
    refine (PI.rnd ((hh.cmul 8).sub (hq.add (.const 8))) ⟨snd' id', 65, fun p hp => ?_⟩).1
    have h1 := hp.1.r_le _ hp.2
    rw [Int.abs_eq_natAbs] at h1
    have h2 : p.2.natAbs ≤ 2 ^ (64 * p.1.h) := by exact_mod_cast h1
    exact h2.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by dsimp only; omega))
  · simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    refine pos_time' hX ?_
    rw [hX.r_length]
    have := hX.cols_le
    omega

theorem natAbs_rnd_lt {h q : ℕ} {a : ℤ} (ha : |a| ≤ 2 ^ (64 * h)) :
    (rnd (8 * h - (q + 8)) a).natAbs < 2 ^ (66 * (h + 1)) := by
  rw [Int.abs_eq_natAbs] at ha
  have h1 : a.natAbs ≤ 2 ^ (64 * h) := by exact_mod_cast ha
  have h2 : 2 ^ (8 * h - (q + 8) - 1) ≤ 2 ^ (64 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (64 * h + 1) < 2 ^ (66 * (h + 1)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4 := Int.natAbs_add_le a (2 ^ (8 * h - (q + 8) - 1))
  have h5 : ((2 : ℤ) ^ (8 * h - (q + 8) - 1)).natAbs = 2 ^ (8 * h - (q + 8) - 1) := by
    rw [Int.natAbs_pow]
    rfl
  rw [h5] at h4
  rw [pow_succ] at h3
  refine lt_of_le_of_lt ?_ h3
  unfold rnd
  refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
  omega

/-- Line 1 of Algorithm 4 takes `O(h)` word operations for each column. -/
theorem rBig_comp : Computes (CalcInput.layout A B) .bool rBig (CalcInput.IsValid good τ) (fun X => X.h)
    (timeOf τ) := by
  refine let' (G := fun p : CalcInput S ρ × List ℤ => p.2.foldl (fun b a => if b then true else
    decide (p.1.D * 2 ^ (p.1.q + 8) < a.natAbs)) false) rTab_comp ?_
  refine foldl' (Lσ := .bool) (l := fun p : CalcInput S ρ × List ℤ => p.2)
    (f := fun p b (a : ℤ) => if b then true else decide (p.1.D * 2 ^ (p.1.q + 8) < a.natAbs))
    (fun _ _ _ => True) (t := fun p _ => p.1.h) (snd' id')
    (zero' (Computes.const (B := .bool) false (fun _ => 0) (fun _ => rfl) _ _)) ?_
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) 12 fun p hp => ?_
  · have hl : ∀ z : (CalcInput S ρ × List ℤ) × Bool × ℤ, ((z.1.1.IsValid good τ ∧ z.1.2 = rTab z.1.1) ∧
        ∃ l₁ l₂, z.1.2 = l₁ ++ z.2.2 :: l₂ ∧ True) → z.1.1.IsValid good τ := fun z h => h.1.1
    have hq : PE (((CalcInput.layout A B).prod Layout.int.list).prod (Layout.bool.prod .int))
        (fun z : (CalcInput S ρ × List ℤ) × Bool × ℤ => z.1.1.q) (fun z => (z.1.1.IsValid good τ ∧
          z.1.2 = rTab z.1.1) ∧ ∃ l₁ l₂, z.1.2 = l₁ ++ z.2.2 :: l₂ ∧ True) fun z => z.1.1.h :=
      ⟨lift' (lift' (q_e (good := good) (τ := τ)).1 fun p (h : p.1.IsValid good τ ∧ p.2 = rTab p.1) => h.1)
        fun z h => h.1, 4, fun z hz => (q_e (A := A) (B := B) (good := good) (τ := τ)).2.elim fun _ _ =>
          (hl z hz).q_range.2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
    have hD := (D_p (A := A) (B := B) (good := good) (τ := τ)).lift (B := Layout.int.list)
      (dom' := fun p => p.1.IsValid good τ ∧ p.2 = rTab p.1) fun p h => h.1
    have hD2 := hD.lift (B := Layout.bool.prod .int) (dom' := fun z => (z.1.1.IsValid good τ ∧
      z.1.2 = rTab z.1.1) ∧ ∃ l₁ l₂, z.1.2 = l₁ ++ z.2.2 :: l₂ ∧ True) fun z h => h.1
    have ha : PI (((CalcInput.layout A B).prod Layout.int.list).prod (Layout.bool.prod .int))
        (fun z : (CalcInput S ρ × List ℤ) × Bool × ℤ => z.2.2) (fun z => (z.1.1.IsValid good τ ∧
          z.1.2 = rTab z.1.1) ∧ ∃ l₁ l₂, z.1.2 = l₁ ++ z.2.2 :: l₂ ∧ True) fun z => z.1.1.h := by
      refine ⟨snd' (snd' id'), 66, fun z hz => ?_⟩
      obtain ⟨⟨hX, h1⟩, l₁, l₂, h2, -⟩ := hz
      have h3 : z.2.2 ∈ rTab z.1.1 := by rw [← h1, h2]; simp
      obtain ⟨b, hb, h4⟩ := List.mem_map.1 h3
      dsimp only
      rw [← h4]
      exact natAbs_rnd_lt (hX.r_le b hb)
    exact PB.ite₀ (fst' (snd' id')) (PB.const true) (PB.lt (hD2.shl (hq.add (.const 8))) (PN.natAbs ha))
  · simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    refine pos_time' hp.1 ?_
    rw [hp.2, rTab, List.length_map, hp.1.r_length]
    have := hp.1.cols_le
    omega

/-- The entries of `r̃` at some positions. -/
theorem rAt_comp {Z : Type*} {AZ : Layout Z} {domZ : Z → Prop} {h R y : Z → ℕ} {rt : Z → List ℤ}
    (hR : PN AZ R domZ h) (hy : PN AZ y domZ h) (hrt : Computes AZ Layout.int.list rt domZ h h) :
    Computes AZ .int (fun z => rAt (R z) (rt z) (y z)) domZ h h := by
  have h1 : Computes AZ .int (fun z => ((rt z)[y z - R z]?).getD 0) domZ h h :=
    congr' (match' (G := fun p : Z × ℤ => p.2) (getElem?' hrt (hy.sub hR).1) (snd' id') PI.zero.1)
      fun z _ => by cases (rt z)[y z - R z]? <;> rfl
  have h2 := ite' (PB.lt hy hR) (F := fun _ => (0 : ℤ)) PI.zero.1 (sub' h1 fun _ h => h.1)
  exact congr' h2 fun z _ => by simp [rAt]

variable (F : ℕ × ℕ × SparseRows × ℕ → List TreeNode)

/-- What the program knows about the stored trees: they describe some setting. -/
def TreesOk (good : ℕ → S → ρ → Prop) (τ : S → ℕ) : Prop :=
  ∀ X : CalcInput S ρ, X.IsValid good τ → ∃ rule r tree nm,
    Stored (dataOf X rule r tree) (nodesOf F X) X.rows (lhOf X.L) nm

variable {F}

theorem nodes_comp (hF : Computes (Layout.nat.prod (Layout.nat.prod (SparseRows.layout.prod .nat)))
      nodeL.list F TreesValid (fun X => X.1) fun X => (X.2.2.1.length * X.2.1 + X.2.2.2) * X.1 ^ 2) :
    Computes (CalcInput.layout A B) nodeL.list (nodesOf F) (CalcInput.IsValid good τ) (fun X => X.h)
      (timeOf τ) :=
  comp' (F := fun X : CalcInput S ρ => (X.h, X.L, X.rows, X.cols)) hF
    (pair' h_c (pair' L_c (pair' rows_c cols_c))) 2 fun X hX =>
      ⟨treesValid hX, by dsimp only; omega, trees_time hX⟩

/-- The sizes of the prepared input. -/
theorem sizes_ok (hF : TreesOk F good τ) {X : CalcInput S ρ} (hX : X.IsValid good τ) :
    (nodesOf F X).length ≤ 2 * (X.L * X.D) ∧
    X.rows.length + X.cols + 2 * (nodesOf F X).length ≤ 6 * (X.L * X.D) ∧
    X.rows.length + X.cols + 2 * (nodesOf F X).length ≤ 2 ^ (4 * X.h) := by
  obtain ⟨rule, r, tree, nm, hs⟩ := hF X hX
  exact ⟨hs.nodes_le, hs.sizes.2.2.2.1, hs.index_lt⟩

theorem entries_comp (hT : TreesOk F good τ) (hF : Computes (CalcInput.layout A B) nodeL.list (nodesOf F)
      (CalcInput.IsValid good τ) (fun X => X.h) (timeOf τ)) :
    Computes (CalcInput.layout A B) (Layout.nat.prod (Layout.nat.prod .int)).list
      (fun X => entryList X.h (lhOf X.L) X.rows.length X.cols (nodesOf F X) X.rows) (CalcInput.IsValid good τ)
      (fun X => X.h) (timeOf τ) := by
  have h1 : Computes (CalcInput.layout A B) (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod
      (Layout.nat.prod (Layout.nat.prod (nodeL.list.prod SparseRows.layout))))))
      (fun X : CalcInput S ρ => (X.h, lhOf X.L, X.L, X.rows.length, X.cols, nodesOf F X, X.rows))
      (CalcInput.IsValid good τ) (fun X => X.h) (timeOf τ) :=
    pair' h_c (pair' (slow' lh_e.1 1 fun X hX => h_le_time hX) (pair' L_c (pair' (length' rows_c)
      (pair' cols_c (pair' hF rows_c)))))
  have h2 : Computes (CalcInput.layout A B) entryL (fun X : CalcInput S ρ =>
      (⟨X.h, lhOf X.L, X.L, X.rows.length, X.cols, nodesOf F X, X.rows⟩ : EntryIn))
      (CalcInput.IsValid good τ) (fun X => X.h) (timeOf τ) := h1
  refine comp' entryList_comp h2 4 fun X hX => ⟨?_, by dsimp only; omega, entry_time hX (sizes_ok hT hX).1⟩
  obtain ⟨h3, -, h4⟩ := sizes_ok hT hX
  have hh := hX.h_ge
  have h5 : X.rows.length ≤ 2 ^ (4 * X.h) := by omega
  have h6 : X.cols ≤ 2 ^ (4 * X.h) := by omega
  have h7 : (nodesOf F X).length ≤ 2 ^ (4 * X.h) := by omega
  have h8 : 1 ≤ X.h := by omega
  exact ⟨h8, lhOf_le h8 hX.L_range.1 hX.L_range.2, h5, h6, h7, hX.rows.row_length⟩

theorem adjIn_comp {DA : Layout (List (ℕ × List (ℕ × ℤ)))} (hD : TreeOps DA (Layout.nat.prod .int).list)
    (hT : TreesOk F good τ) (hF : Computes (CalcInput.layout A B) nodeL.list (nodesOf F)
      (CalcInput.IsValid good τ) (fun X => X.h) (timeOf τ)) :
    Computes (CalcInput.layout A B) DA (fun X => adjIn X (nodesOf F X)) (CalcInput.IsValid good τ)
      (fun X => X.h) (timeOf τ) := by
  refine adjOf_comp hD (d := fun X => X.L + 2) (entries_comp hT hF) (fun X hX => ?_) (fun X hX y _ => ?_) 30
    (fun X hX => ?_) fun X hX e he => ?_
  · obtain ⟨rule, r, tree, nm, hs⟩ := hT X hX
    exact entries_lt hs
  · obtain ⟨rule, r, tree, nm, hs⟩ := hT X hX
    rw [← nbrs_eq hs]
    exact length_nbrs_le hs y
  · refine adj_time hX ?_
    have h1 := (sizes_ok hT hX).1
    have h2 := (table (nodesOf F X)).length_filterMap_le (leafE X.h (lhOf X.L) (X.rows.length + X.cols)
      (nodesOf F X).length X.rows)
    have h3 : (table (nodesOf F X)).length = (nodesOf F X).length := by simp [table]
    rw [entryList, List.length_append, List.length_append, List.length_map, List.length_map]
    omega
  · obtain ⟨rule, r, tree, nm, hs⟩ := hT X hX
    obtain ⟨u, v, -, -, h1, -⟩ := hs.entries.sound e he
    have h2 : |(e.2.2 : ℝ)| ≤ 2 ^ (65 * X.h) := by
      rw [h1, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Entries.abs_A_le hs.valid u v)
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at h2
    have h3 : e.2.2.natAbs ≤ 2 ^ (65 * X.h) := by exact_mod_cast h2
    have := hX.h_ge
    exact h3.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem PN.of_dom {Z : Type*} {AZ : Layout Z} {domZ : Z → Prop} {h n : Z → ℕ}
    (hn : Computes AZ .nat n domZ h h) (hle : ∀ z, domZ z → n z ≤ 2 ^ (4 * h z)) : PN AZ n domZ h :=
  ⟨hn, 5, fun z hz => (hle z hz).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩

theorem zIn_comp (hT : TreesOk F good τ) (hF : Computes (CalcInput.layout A B) nodeL.list (nodesOf F)
      (CalcInput.IsValid good τ) (fun X => X.h) (timeOf τ)) :
    Computes (CalcInput.layout A B) (Layout.nat.prod .int).list (fun X => zIn X (nodesOf F X) (rTab X))
      (CalcInput.IsValid good τ) (fun X => X.h) (timeOf τ) := by
  refine let' (G := fun p : CalcInput S ρ × List ℤ => zIn p.1 (nodesOf F p.1) p.2) rTab_comp ?_
  set dom' : CalcInput S ρ × List ℤ → Prop := fun p => p.1.IsValid good τ ∧ p.2 = rTab p.1 with hdom
  have hl : ∀ p, dom' p → p.1.IsValid good τ := fun p h => h.1
  have hR := PN.of_dom (length' (rows_c (A := A) (B := B) (dom := CalcInput.IsValid good τ)
    (sz := fun X => X.h) (t := fun X => X.h))) fun X hX => by have := (sizes_ok hT hX).2.2; omega
  have hC := PN.of_dom (cols_c (A := A) (B := B) (dom := CalcInput.IsValid good τ)
    (sz := fun X => X.h) (t := fun X => X.h)) fun X hX => by have := (sizes_ok hT hX).2.2; omega
  have hn : Computes (CalcInput.layout A B) .nat
      (fun X => X.rows.length + X.cols + 2 * (nodesOf F X).length) (CalcInput.IsValid good τ) (fun X => X.h)
      (timeOf τ) := by
    refine let' (G := fun p : CalcInput S ρ × ℕ => p.1.rows.length + p.1.cols + 2 * p.2) (length' hF) ?_
    have h1 : ∀ p : CalcInput S ρ × ℕ, p.1.IsValid good τ ∧ p.2 = (nodesOf F p.1).length →
      p.1.IsValid good τ := fun p h => h.1
    have h2 : PN ((CalcInput.layout A B).prod .nat) (fun p : CalcInput S ρ × ℕ => p.2)
        (fun p => p.1.IsValid good τ ∧ p.2 = (nodesOf F p.1).length) fun p => p.1.h :=
      .of_dom (snd' id') fun p hp => by have := (sizes_ok hT hp.1).2.2; rw [hp.2]; omega
    exact slow' (((hR.add hC).lift h1).add ((PN.const 2).mul h2)).1 1 fun p hp => h_le_time hp.1
  refine map' (l := fun p : CalcInput S ρ × List ℤ => List.range (p.1.rows.length + p.1.cols +
      2 * (nodesOf F p.1).length)) (f := fun p y => (y, rAt p.1.rows.length p.2 y))
    (t := fun p _ => p.1.h) (comp' (Computes.range fun _ => 0) (lift' hn hl) 12 fun p hp =>
      ⟨trivial, Nat.zero_le _, ?_⟩) ?_ 12 fun p hp => ?_
  · exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (pos_time' hp.1 (sizes_ok hT hp.1).2.1)
  · have hl2 : ∀ z : (CalcInput S ρ × List ℤ) × ℕ, dom' z.1 ∧ z.2 ∈ List.range (z.1.1.rows.length + z.1.1.cols +
        2 * (nodesOf F z.1.1).length) → dom' z.1 := fun z h => h.1
    refine pair' (snd' id') (rAt_comp ((hR.lift hl).lift hl2) (.of_dom (snd' id') fun z hz => ?_)
      (snd' (fst' id')))
    exact (List.mem_range.1 hz.2).le.trans (sizes_ok hT hz.1.1).2.2
  · simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    exact pos_time' hp.1 (sizes_ok hT hp.1).2.1

theorem oIn_comp : Computes (CalcInput.layout A B) (Layout.nat.prod .int).list (fun X => oIn X (rTab X))
    (CalcInput.IsValid good τ) (fun X => X.h) (timeOf τ) := by
  refine let' (G := fun p : CalcInput S ρ × List ℤ => oIn p.1 p.2) rTab_comp ?_
  set dom' : CalcInput S ρ × List ℤ → Prop := fun p => p.1.IsValid good τ ∧ p.2 = rTab p.1 with hdom
  have hl : ∀ p, dom' p → p.1.IsValid good τ := fun p h => h.1
  have hpow : ∀ X : CalcInput S ρ, X.IsValid good τ → X.rows.length ≤ 2 ^ (4 * X.h) ∧
      X.cols ≤ 2 ^ (4 * X.h) := fun X hX =>
    ⟨(hX.rows_le.trans hX.D_range.2).trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
      (cols_le_pow hX).trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  have hR := PN.of_dom (length' (rows_c (A := A) (B := B) (dom := CalcInput.IsValid good τ)
    (sz := fun X => X.h) (t := fun X => X.h))) fun X hX => (hpow X hX).1
  have hC6 : ∀ X : CalcInput S ρ, X.IsValid good τ → X.cols ≤ 6 * (X.L * X.D) := fun X hX =>
    hX.cols_le.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  refine map' (l := fun p : CalcInput S ρ × List ℤ => List.range p.1.cols)
    (f := fun p j => (p.1.rows.length + j, rAt p.1.rows.length p.2 (p.1.rows.length + j)))
    (t := fun p _ => p.1.h) (comp' (Computes.range fun _ => 0) (lift' cols_c hl) 12 fun p hp =>
      ⟨trivial, Nat.zero_le _, ?_⟩) ?_ 12 fun p hp => ?_
  · exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (pos_time' hp.1 (hC6 _ hp.1))
  · have hl2 : ∀ z : (CalcInput S ρ × List ℤ) × ℕ, dom' z.1 ∧ z.2 ∈ List.range z.1.1.cols → dom' z.1 :=
      fun z h => h.1
    have hR2 := (hR.lift hl (B := Layout.int.list)).lift hl2 (B := .nat)
    have hy := hR2.add (.of_dom (snd' id') fun z hz =>
      (List.mem_range.1 hz.2).le.trans (hpow _ hz.1.1).2)
    exact pair' hy.1 (rAt_comp hR2 hy (snd' (fst' id')))
  · simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    exact pos_time' hp.1 (hC6 _ hp.1)

theorem sum_len_le {E : Net S ρ} {b : ℕ} (hE : ∀ y, (E.nbrs y).length ≤ b) (l : List (ℕ × ℤ)) :
    (l.map fun a => (E.nbrs a.1).length + 1).sum ≤ l.length * (b + 1) := by
  refine (List.sum_le_length_nsmul _ (b + 1) fun c hc => ?_).trans (by simp)
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
  exact Nat.succ_le_succ (hE _)

variable (F) in
/-- The prepared input: the lists of neighbors, the positions, and the outputs. -/
def prepOf (X : CalcInput S ρ) : List (ℕ × List (ℕ × ℤ)) × List (ℕ × ℤ) × List (ℕ × ℤ) :=
  (adjIn X (nodesOf F X), zIn X (nodesOf F X) (rTab X), oIn X (rTab X))

variable (F good τ) in
/-- An input together with the prepared input. -/
def PrepDom (p : CalcInput S ρ × List (ℕ × List (ℕ × ℤ)) × List (ℕ × ℤ) × List (ℕ × ℤ)) : Prop :=
  p.1.IsValid good τ ∧ p.2 = prepOf F p.1

/-- How the prepared input is stored. -/
def prepL (DA : Layout (List (ℕ × List (ℕ × ℤ)))) :
    Layout (List (ℕ × List (ℕ × ℤ)) × List (ℕ × ℤ) × List (ℕ × ℤ)) :=
  DA.prod ((Layout.nat.prod .int).list.prod (Layout.nat.prod .int).list)

theorem net_comp {DA : Layout (List (ℕ × List (ℕ × ℤ)))} (hT : TreesOk F good τ) :
    NetP ((CalcInput.layout A B).prod (prepL DA)) DA A B good τ (PrepDom good τ F)
      fun p => netOf p.1 p.2.1 := by
  have hl : ∀ p, PrepDom good τ F p → p.1.IsValid good τ := fun p h => h.1
  refine ⟨?_, fun p hp => ?_⟩
  · have hadj : Computes ((CalcInput.layout A B).prod (prepL DA)) DA (fun p => p.2.1) (PrepDom good τ F)
        (fun p => p.1.h) fun p => p.1.h := fst' (B := DA) (snd' (C := prepL DA) id')
    have h1 : Computes ((CalcInput.layout A B).prod (prepL DA)) (Layout.nat.prod (Layout.nat.prod
        (Layout.nat.prod (Layout.nat.prod (A.prod (B.list.prod DA)))))) (fun p => (p.1.h, p.1.q,
          lhOf p.1.L, lTOf p.1.h p.1.q, p.1.par, p.1.row, p.2.1)) (PrepDom good τ F) (fun p => p.1.h)
          fun p => p.1.h :=
      pair' (lift' (tm := fun X => X.h) h_c hl) (pair' (lift' (tm := fun X => X.h) q_c hl)
        (pair' (lift' lh_e.1 hl) (pair' (lift' lT_e.1 hl) (pair' (lift' (tm := fun X => X.h) par_c hl)
          (pair' (lift' (tm := fun X => X.h) row_c hl) hadj)))))
    exact h1
  · obtain ⟨hX, h2⟩ := hp
    obtain ⟨rule, r, tree, nm, hs⟩ := hT p.1 hX
    have h3 : p.2.1 = adjIn p.1 (nodesOf F p.1) := by rw [h2]; rfl
    have h4 := adj_ok hs
    have hh := hX.h_ge
    refine ⟨by change 1 ≤ p.1.h; omega, hX.q_range.2, hs.lh_le, (lTOf_le hX).trans
      (Nat.mul_le_mul_right _ (by norm_num)), hX.row_good, hX.le_τ, ?_, ?_⟩
    · change IsKeyed p.2.1
      rw [h3]
      exact h4.1
    · change ∀ a ∈ p.2.1, a.1 < _
      rw [h3]
      exact h4.2

theorem prep_deg (hT : TreesOk F good τ) {p : CalcInput S ρ × List (ℕ × List (ℕ × ℤ)) × List (ℕ × ℤ) ×
    List (ℕ × ℤ)} (hp : PrepDom good τ F p) :
    (∀ y, ((netOf p.1 p.2.1).nbrs y).length ≤ p.1.L + 2) ∧
      ∀ y, walks (netOf p.1 p.2.1) y ≤ 15 * p.1.L := by
  obtain ⟨hX, h2⟩ := hp
  obtain ⟨rule, r, tree, nm, hs⟩ := hT p.1 hX
  have h3 : p.2.1 = adjIn p.1 (nodesOf F p.1) := by rw [h2]; rfl
  rw [h3]
  exact ⟨length_nbrs_le hs, walks_le' hs⟩

theorem prep_list (hT : TreesOk F good τ) {p : CalcInput S ρ × List (ℕ × List (ℕ × ℤ)) × List (ℕ × ℤ) ×
    List (ℕ × ℤ)} (hp : PrepDom good τ F p) {l : List (ℕ × ℤ)} (hl : l = p.2.2.1 ∨ l = p.2.2.2) :
    ((l.map fun a => ((netOf p.1 p.2.1).nbrs a.1).length + 1).sum + l.length + 1) * τ p.1.par ≤
      2 ^ 51 * (timeOf τ p.1 + 1) := by
  have h1 : l.length ≤ 6 * (p.1.L * p.1.D) := by
    obtain ⟨hX, h2⟩ := hp
    rw [h2] at hl
    rcases hl with rfl | rfl
    · simp only [prepOf, zIn, List.length_map, List.length_range]
      exact (sizes_ok hT hX).2.1
    · simp only [prepOf, oIn, List.length_map, List.length_range]
      exact hX.cols_le.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  refine (Nat.mul_le_mul_right _ ?_).trans ((pos_time hp.1 h1).trans
    (Nat.mul_le_mul_right _ (by norm_num)))
  have h2 := sum_len_le (prep_deg hT hp).1 l
  rw [show p.1.L + 2 + 1 = p.1.L + 3 from rfl] at h2
  omega

/-- The running time of lines 2 to 12. -/
theorem run_comp (hrule : Computes (Layout.nat.prod (A.prod (B.prod .int))) .int approx
      (fun x => good x.1 x.2.1 x.2.2.1 ∧ |x.2.2.2| ≤ 2 ^ (1400 * x.1)) (fun x => x.1)
      (fun x => τ x.2.1)) (hT : TreesOk F good τ)
    (hF : Computes (Layout.nat.prod (Layout.nat.prod (SparseRows.layout.prod .nat)))
      nodeL.list F TreesValid (fun X => X.1) fun X => (X.2.2.1.length * X.2.1 + X.2.2.2) * X.1 ^ 2) :
    Computes (CalcInput.layout A B) Layout.int.list.option (fun X => run approx X (nodesOf F X))
      (CalcInput.IsValid good τ) (fun X => X.h) (timeOf τ) := by
  obtain ⟨DA, hDA⟩ := exists_treeOps (Layout.nat.prod .int).list
  obtain ⟨DR, hDR⟩ := exists_treeOps recL
  obtain ⟨DH, hDH⟩ := exists_treeOps Layout.unit
  have hN := nodes_comp (A := A) (B := B) (good := good) (τ := τ) hF
  have hP : Computes (CalcInput.layout A B) (prepL DA) (prepOf F) (CalcInput.IsValid good τ) (fun X => X.h)
      (timeOf τ) := pair' (adjIn_comp hDA hT hN) (pair' (zIn_comp hT hN) oIn_comp)
  have h2 : ∀ {t}, Computes ((CalcInput.layout A B).prod (prepL DA)) ((Layout.nat.prod .int).list.prod
      (Layout.nat.prod .int).list) (fun p => p.2.2) (PrepDom good τ F) (fun p => p.1.h) t :=
    snd' (B := DA) (snd' (C := prepL DA) id')
  have hz : Computes ((CalcInput.layout A B).prod (prepL DA)) (Layout.nat.prod .int).list (fun p => p.2.2.1)
      (PrepDom good τ F) (fun p => p.1.h) fun p => p.1.h := fst' h2
  have ho : Computes ((CalcInput.layout A B).prod (prepL DA)) (Layout.nat.prod .int).list (fun p => p.2.2.2)
      (PrepDom good τ F) (fun p => p.1.h) fun p => p.1.h := snd' h2
  have hf : PN ((CalcInput.layout A B).prod (prepL DA)) (fun p => boundOf p.1)
      (PrepDom good τ F) fun p => p.1.h := bound_p.lift fun p h => h.1
  have hzl : ∀ p, PrepDom good τ F p → p.2.2.1.length = p.1.rows.length + p.1.cols +
      2 * (nodesOf F p.1).length := fun p hp => by rw [hp.2]; simp [prepOf, zIn]
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ 51 ≤ K := ⟨_, le_rfl⟩
  have hmain := main_comp (T := fun p => timeOf τ p.1) (w := fun p => 15 * p.1.L)
    (Tools.mk hDA hDR hDH hrule) (net_comp hT) hz ho hf
    (fun p hp => (hzl p hp).trans_le (sizes_ok hT hp.1).2.2) (fun p hp => (prep_deg hT hp).2) K
    (fun p hp => (prep_list hT hp (.inl rfl)).trans (Nat.mul_le_mul_right _ hK))
    (fun p hp => (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      ((prep_list hT hp (.inr rfl)).trans (Nat.mul_le_mul_right _ hK)))
    fun p hp => (passes_time hp.1 ((hzl p hp).trans_le (sizes_ok hT hp.1).2.1)).trans
      (Nat.mul_le_mul_right _ hK)
  have hm : Computes ((CalcInput.layout A B).prod (prepL DA)) Layout.int.list.option
      (fun p => (netOf p.1 p.2.1).main approx p.2.2.1 p.2.2.2 (boundOf p.1))
      (fun p => p.1.IsValid good τ ∧ p.2 = prepOf F p.1) (fun p => p.1.h) fun p => timeOf τ p.1 := hmain
  have h3 := let' (dom := CalcInput.IsValid good τ) (F := prepOf F)
    (G := fun p : CalcInput S ρ × List (ℕ × List (ℕ × ℤ)) × List (ℕ × ℤ) × List (ℕ × ℤ) =>
      (netOf p.1 p.2.1).main approx p.2.2.1 p.2.2.2 (boundOf p.1)) hP hm
  exact congr' h3 fun X _ => rfl

/-- **The running time** of Lemma 5.6(b). -/
theorem algorithm_comp (hrule : Computes (Layout.nat.prod (A.prod (B.prod .int))) .int approx
      (fun x => good x.1 x.2.1 x.2.2.1 ∧ |x.2.2.2| ≤ 2 ^ (1400 * x.1)) (fun x => x.1)
      (fun x => τ x.2.1)) (hT : TreesOk F good τ)
    (hF : Computes (Layout.nat.prod (Layout.nat.prod (SparseRows.layout.prod .nat)))
      nodeL.list F TreesValid (fun X => X.1) fun X => (X.2.2.1.length * X.2.1 + X.2.2.2) * X.1 ^ 2) :
    Computes (CalcInput.layout A B) Layout.int.list.option (algorithm approx F)
      (CalcInput.IsValid good τ) (fun X => X.h) (timeOf τ) :=
  ite' rBig_comp none' (sub' (run_comp hrule hT hF) fun _ h => h.1)

end Program

end CalcProgram

end MinCostFlowRandomizedNearLinear
