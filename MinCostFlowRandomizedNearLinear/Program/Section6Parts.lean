module

public import MinCostFlowRandomizedNearLinear.Paper.Section6
public import MinCostFlowRandomizedNearLinear.Program.Data
public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.Run
public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.Saves

/-!
# Two parts of the proof of Lemma 5.6(b)

The bound on the number of saves (paragraph "Number of saves" of the proof) and the program that builds the
column trees (Definition 6.2, line 2 of Algorithm 4).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

section Saves

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

open Classical in
/-- The number of saves of all positions at the ticks `1, …, n₀`. -/
noncomputable def CalcData.saves (X : CalcData R C) (Y : Rounding X) (n₀ : ℕ) : ℕ :=
  ∑ n ∈ Finset.range n₀, (Finset.univ.filter fun x =>
    X.MustSave (X.traj Y n) (n + 1) ((X.traj Y (n + 1)).mem x) x).card

/-- **Number of saves** (proof of Lemma 5.6(b)). If a witness exists, then at most `2^24 H² D T` saves are
made in the time `[0, T]`. -/
theorem saves_le {X : CalcData R C} (hX : X.IsValid) (Y : Rounding X) {ustar : R → ℝ} {π : C → ℝ}
    (hw : IsWitness X.M X.rule X.r X.D X.ε ustar π) :
    (X.saves Y X.ticks : ℝ) ≤ 2 ^ 24 * X.H ^ 2 * X.D * X.T := by
  classical
  obtain ⟨-, -, hcor⟩ := CalcData.cor_6_17 hX Y hw
  have hε : 0 < X.ε := CalcData.Estimates.eps_pos hX
  have hε1 := hX.ε_range.2
  have hT := CalcData.Estimates.T_pos hX
  have ht := CalcData.Estimates.tick_pos X
  set K : ℝ := X.H ^ 2 * X.D * X.T with hK
  have hK0 : 0 ≤ K := by positivity
  set V := X.tick * ∑ n ∈ Finset.range X.ticks, ∑ x, |X.ν Y n x| with hV
  set G := X.tick * ∑ n ∈ Finset.range X.ticks, ∑ x, X.F (X.ν Y n) x ^ 2 with hG
  have hV0 : 0 ≤ V := by positivity
  have hG0 : 0 ≤ G := by positivity
  -- Corollary 6.17
  have h1 : X.ε * V + G / 4 ≤ X.ε * (2 ^ 15 * K) := by
    have e : X.integral X.ticks (fun n =>
        X.ε * ∑ x, |X.ν Y n x| + (∑ x, X.F (X.ν Y n) x ^ 2) / 4) = X.ε * V + G / 4 := by
      rw [CalcData.integral, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hV, hG]
      ring
    rw [e] at hcor
    refine hcor.trans (le_of_eq ?_)
    rw [hK]
    ring
  have h2 : V ≤ 2 ^ 15 * K := le_of_mul_le_mul_left (by linarith) hε
  have h3 : G ≤ 2 ^ 13 * K := by
    have h4 := mul_le_mul_of_nonneg_right hε1 (by positivity : 0 ≤ 2 ^ 15 * K)
    have h5 : 0 ≤ X.ε * V := by positivity
    linarith
  -- all positions together
  have h4 : (X.saves Y X.ticks : ℝ) = ∑ x, (SavesBound.count X Y x X.ticks : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp only [CalcData.saves, SavesBound.count, Finset.card_filter]
    exact Finset.sum_comm
  have h5 : (X.saves Y X.ticks : ℝ) ≤ 256 * (X.tick * ∑ n ∈ Finset.range X.ticks,
      ∑ x, (1 + |X.ν Y n x| + |X.rate Y (X.ν Y n) x|)) := by
    rw [h4, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => SavesBound.count_le X Y x X.ticks
  have h6 : X.tick * ∑ n ∈ Finset.range X.ticks,
      ∑ x, (1 + |X.ν Y n x| + |X.rate Y (X.ν Y n) x|) ≤
      V + 2 * G + X.tick * X.ticks * ((12 + 32 * X.ε ^ 2) * (X.H ^ 2 * X.D)) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
      SavesBound.tick_le hX Y (X.ν Y n)) ht.le).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hV, hG]
    ring
  have h7 : X.tick * X.ticks * ((12 + 32 * X.ε ^ 2) * (X.H ^ 2 * X.D)) ≤ 13 * K := by
    have e1 : X.ε ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hε.le hε1 2
    have e2 : (12 + 32 * X.ε ^ 2) * (X.H ^ 2 * X.D) ≤ 13 * (X.H ^ 2 * X.D) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine (mul_le_mul (CalcData.Estimates.tick_mul_le hX le_rfl) e2 (by positivity) hT.le).trans
      (le_of_eq ?_)
    rw [hK]
    ring
  have e : 2 ^ 24 * X.H ^ 2 * X.D * X.T = 2 ^ 24 * K := by rw [hK]; ring
  rw [e]
  linarith

end Saves

/-- The nodes of the column trees are stored in a list. Each node is given by its column, the number of its
parent (`none` for the root of a tree), its row (`none` for a node with children), and the exponent `e` of
`p_x = 2^-e`. -/
def StoresTrees {R C : ℕ} (X : CalcData (Fin R) (Fin C)) (out : List (ℕ × Option ℕ × Option ℕ × ℕ)) :
    Prop :=
  ∃ num : X.Node ≃ Fin out.length, ∀ x : X.Node, out[num x].1 = (x.1.1 : ℕ) ∧
    (∀ a, out[num x].2.1 = some a ↔ ∃ x', X.IsParent x' x ∧ (num x' : ℕ) = a) ∧
    (∀ a, out[num x].2.2.1 = some a ↔ ∃ i : Fin R, x.1.2 = .leaf i ∧ (i : ℕ) = a) ∧
    X.p x = (2 ^ out[num x].2.2.2)⁻¹

/-- The input of the program for the column trees: `h`, the bound `L` on the number of entries of a row, the
rows of `M`, and the number of columns. -/
def TreesValid (X : ℕ × ℕ × SparseRows × ℕ) : Prop :=
  X.2.2.1.IsValid X.2.2.1.length X.2.2.2 X.2.1 (64 * X.1) ∧ X.2.2.1.length ≤ 2 ^ X.1 ∧
    X.2.2.2 ≤ 2 ^ (2 * X.1) ∧
    ∀ j, ∑ i, |X.2.2.1.matrix X.2.2.1.length X.2.2.2 i j| ≤ (2 ^ 16)⁻¹

/-- **Column trees** (Definition 6.2). One program builds a column tree for every nonzero column and
computes the numbers `p_x`, in `O((D L + C) h²)` word operations for `D` rows and `C` columns. -/
theorem columnTrees_program : ∃ F : ℕ × ℕ × SparseRows × ℕ → List (ℕ × Option ℕ × Option ℕ × ℕ),
    (∀ h L M C, TreesValid (h, L, M, C) → ∃ tree : Fin C → Option (RowTree (Fin M.length)),
      (∀ j T, tree j = some T → IsColumnTree (fun i => M.matrix M.length C i j) T) ∧
      (∀ j, tree j = none ↔ ∀ i, M.matrix M.length C i j = 0) ∧
      ∀ X : CalcData (Fin M.length) (Fin C), X.M = M.matrix _ _ → X.tree = tree →
        StoresTrees X (F (h, L, M, C))) ∧
    Computes (Layout.nat.prod (Layout.nat.prod (SparseRows.layout.prod .nat)))
      (Layout.nat.prod (Layout.nat.option.prod (Layout.nat.option.prod .nat))).list F TreesValid
      (fun X => X.1) (fun X => (X.2.2.1.length * X.2.1 + X.2.2.2) * X.1 ^ 2) := by
  have hV : ∀ X, TreesValid X → ColumnTrees.Valid X.1 X.2.1 X.2.2.1 X.2.2.2 :=
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  exact ⟨ColumnTrees.out, fun h L M C hX => ColumnTrees.out_correct (hV _ hX),
    ColumnTrees.out_computes.weaken 1 hV (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega⟩

end MinCostFlowRandomizedNearLinear
