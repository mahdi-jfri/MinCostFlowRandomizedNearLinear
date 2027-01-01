module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7.Nodes
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7.Numbers
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7.Path

/-!
# The split network as rows and tests (for Lemma 8.7)

The rows are the edges, the links (one for every node, with capacity zero for a top), the left spokes and
the right spokes. The spokes are oriented away from the hub. The test of a node `C` is the set `C⁺` of all
nodes in its subtree, that is, of all nodes that are contained in `C`. All capacities are multiplied by
`R`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace SplitData

variable (S : SplitData V) (H : CutGraph V E)

/-- The rows: edges, links, left spokes, right spokes. -/
abbrev Row (S : SplitData V) (E : Type*) : Type _ := E ⊕ S.nodes ⊕ V ⊕ V

open scoped Classical in
/-- The entries of the incidence matrix, summed over the test `C⁺`. An amount that leaves the test counts
positive. -/
noncomputable def chi : Row S E → S.nodes → ℝ
  | .inl e, C => (if H.graph.src e ∈ C.1 then 1 else 0) - if H.graph.tgt e ∈ C.1 then 1 else 0
  | .inr (.inl C'), C => if C' = C then 1 else 0
  | .inr (.inr (.inl v)), C => -if v ∈ C.1 then 1 else 0
  | .inr (.inr (.inr v)), C => -if v ∈ C.1 then 1 else 0

open scoped Classical in
/-- The capacities, multiplied by `R`. -/
noncomputable def capR : Row S E → ℕ
  | .inl e => if S.cand (H.graph.src e) (H.graph.tgt e) then H.R * (S.τ * H.w e) else 0
  | .inr (.inl C) => if ∃ C', S.IsParent C' C.1 then S.L H C.1 else 0
  | .inr (.inr (.inl v)) => H.R * S.νL v
  | .inr (.inr (.inr v)) => H.R * S.νR v

/-- The right spokes. -/
def IsRight : Row S E → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

variable {S H}

theorem capR_edge (e : E) : (S.capR H (.inl e) : ℝ) = H.R * S.edgeCap H e := by
  classical
  have h1 : S.capR H (.inl e) =
      if S.cand (H.graph.src e) (H.graph.tgt e) then H.R * (S.τ * H.w e) else 0 := rfl
  rw [h1]
  unfold edgeCap
  by_cases h : S.cand (H.graph.src e) (H.graph.tgt e) <;> simp [h]

theorem capR_link (hH : H.IsValid) (C : S.nodes) :
    (S.capR H (.inr (.inl C)) : ℝ) = H.R * S.linkCap H C.1 := by
  classical
  have : (H.R : ℝ) ≠ 0 := by exact_mod_cast (CutGraph.R_pos hH).ne'
  have h1 : S.capR H (.inr (.inl C)) = if ∃ C', S.IsParent C' C.1 then S.L H C.1 else 0 := rfl
  rw [h1]
  unfold linkCap
  by_cases h : ∃ C', S.IsParent C' C.1
  · rw [ite_eq_left h, ite_eq_left h]; field_simp
  · rw [ite_eq_right h, ite_eq_right h]; simp

omit [Fintype E] in
theorem chi_values (r : Row S E) (C : S.nodes) : S.chi H r C = 0 ∨ |S.chi H r C| = 1 := by
  rcases r with e | C' | v | v <;> unfold chi <;> dsimp only <;> split_ifs <;> simp

/-! ### The columns: the capacity of the boundary of a test -/

open scoped Classical in
/-- The excess of a test, written out. -/
theorem sum_chi_mul (g : Row S E → ℝ) (C : S.nodes) :
    ∑ r, S.chi H r C * g r =
      ∑ e, ((if H.graph.src e ∈ C.1 then 1 else 0) - if H.graph.tgt e ∈ C.1 then 1 else 0) *
        g (.inl e) + g (.inr (.inl C)) -
      ∑ v ∈ C.1, (g (.inr (.inr (.inl v))) + g (.inr (.inr (.inr v)))) := by
  have h1 : ∑ C', S.chi H (.inr (.inl C')) C * g (.inr (.inl C')) = g (.inr (.inl C)) := by
    simp [chi]
  have h2 : ∑ v, S.chi H (.inr (.inr (.inl v))) C * g (.inr (.inr (.inl v))) =
      -∑ v ∈ C.1, g (.inr (.inr (.inl v))) := by
    simp [chi, Finset.sum_neg_distrib]
  have h3 : ∑ v, S.chi H (.inr (.inr (.inr v))) C * g (.inr (.inr (.inr v))) =
      -∑ v ∈ C.1, g (.inr (.inr (.inr v))) := by
    simp [chi, Finset.sum_neg_distrib]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3,
    Finset.sum_add_distrib]
  change ∑ e, _ + _ = ∑ e, _ + _ - _
  simp only [chi]
  ring

omit [Fintype V] in
theorem L_cast (C : Finset V) : (S.L H C : ℝ) =
    S.τ * (H.weightOf fun e => S.cand (H.graph.src e) (H.graph.tgt e) ∧
      ¬(H.graph.src e ∈ C ↔ H.graph.tgt e ∈ C)) + ∑ v ∈ C, (S.ν v : ℝ) := by
  classical
  unfold L; push_cast
  rfl

/-- The capacity that crosses the test of `C` is at most `(R + 1) L(C)`. -/
theorem boundary_le (C : S.nodes) :
    ∑ r, |S.chi H r C| * (S.capR H r : ℝ) ≤ (H.R + 1) * S.L H C.1 := by
  classical
  have h1 : ∑ e, |S.chi H (.inl e) C| * (S.capR H (.inl e) : ℝ) =
      H.R * (S.τ * (H.weightOf fun e => S.cand (H.graph.src e) (H.graph.tgt e) ∧
        ¬(H.graph.src e ∈ C.1 ↔ H.graph.tgt e ∈ C.1))) := by
    unfold CutGraph.weightOf
    rw [Finset.sum_filter]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold chi capR
    dsimp only
    by_cases h1 : S.cand (H.graph.src e) (H.graph.tgt e) <;>
      by_cases h2 : H.graph.src e ∈ C.1 <;> by_cases h3 : H.graph.tgt e ∈ C.1 <;>
      simp [h1, h2, h3]
  have h2 : ∑ C', |S.chi H (.inr (.inl C')) C| * (S.capR H (.inr (.inl C')) : ℝ) ≤ S.L H C.1 := by
    rw [Finset.sum_eq_single C (fun C' _ h => by simp [chi, h])
      (fun h => absurd (Finset.mem_univ C) h)]
    simp only [chi, capR, ite_true, abs_one, one_mul]
    split_ifs
    · exact le_rfl
    · simp
  have h3 : ∑ v, |S.chi H (.inr (.inr (.inl v))) C| * (S.capR H (.inr (.inr (.inl v))) : ℝ) =
      H.R * ∑ v ∈ C.1, (S.νL v : ℝ) := by
    have h : ∀ v, |S.chi H (.inr (.inr (.inl v))) C| * (S.capR H (.inr (.inr (.inl v))) : ℝ) =
        if v ∈ C.1 then (H.R * S.νL v : ℝ) else 0 := fun v => by
      by_cases h : v ∈ C.1 <;> simp [chi, capR, h]
    simp only [h]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have h4 : ∑ v, |S.chi H (.inr (.inr (.inr v))) C| * (S.capR H (.inr (.inr (.inr v))) : ℝ) =
      H.R * ∑ v ∈ C.1, (S.νR v : ℝ) := by
    have h : ∀ v, |S.chi H (.inr (.inr (.inr v))) C| * (S.capR H (.inr (.inr (.inr v))) : ℝ) =
        if v ∈ C.1 then (H.R * S.νR v : ℝ) else 0 := fun v => by
      by_cases h : v ∈ C.1 <;> simp [chi, capR, h]
    simp only [h]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have h5 : ∑ v ∈ C.1, (S.ν v : ℝ) = ∑ v ∈ C.1, (S.νL v : ℝ) + ∑ v ∈ C.1, (S.νR v : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by unfold ν; push_cast; rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h3, h4]
  have h6 := L_cast (S := S) (H := H) C.1
  rw [h5] at h6
  rw [h6] at h2 ⊢
  linarith

/-! ### The hypotheses of Lemma 7.1 -/

open scoped Classical in
/-- A row has at most `2 κ` nonzero entries. -/
theorem row_entries (hS : S.IsValid H) (r : Row S E) :
    (Finset.univ.filter fun C => S.chi H r C ≠ 0).card ≤ 2 * H.κ := by
  have hi := hS.i_range.2
  have hi1 := hS.i_range.1
  -- the tests that contain a given vertex
  have hv : ∀ v, (Finset.univ.filter fun C : S.nodes => v ∈ C.1).card ≤ H.κ := fun v => by
    refine le_trans ?_ ((S.card_nodes_mem_le v).trans hi)
    refine Finset.card_le_card_of_injOn Subtype.val (fun C hC => ?_)
      (Subtype.val_injective.injOn)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨C.2, (Finset.mem_filter.1 hC).2⟩)
  rcases r with e | C' | v | v
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun C : S.nodes =>
      H.graph.src e ∈ C.1) ∪ Finset.univ.filter fun C : S.nodes => H.graph.tgt e ∈ C.1)
      fun C hC => ?_).trans ((Finset.card_union_le _ _).trans ?_)
    · have h := (Finset.mem_filter.1 hC).2
      by_contra hne
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hne
      exact h (by simp [chi, hne.1, hne.2])
    · have := hv (H.graph.src e)
      have := hv (H.graph.tgt e)
      omega
  · refine (Finset.card_le_card (t := {C'}) fun C hC => ?_).trans
      (by rw [Finset.card_singleton]; omega)
    have h := (Finset.mem_filter.1 hC).2
    by_contra hne
    rw [Finset.mem_singleton] at hne
    exact h (by simp [chi, Ne.symm hne])
  all_goals
    refine (Finset.card_le_card (t := Finset.univ.filter fun C : S.nodes => v ∈ C.1)
      fun C hC => ?_).trans ((hv v).trans (by omega))
    have h := (Finset.mem_filter.1 hC).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ C, ?_⟩
    by_contra hne
    exact h (by simp [chi, hne])

theorem card_rows_le (hH : H.IsValid) : Fintype.card (Row S E) ≤ 2 ^ H.κ := by
  have h1 := S.card_nodes_le
  have h2 := CutGraph.size_add_W_le hH
  simp only [Fintype.card_sum, Fintype.card_coe]
  unfold CutGraph.size at h2
  omega

omit [Fintype V] in
theorem weightOf_le (p : E → Prop) : H.weightOf p ≤ H.W := by
  classical
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

omit [Fintype V] in
theorem weightOf_mono {p q : E → Prop} (h : ∀ e, p e → q e) : H.weightOf p ≤ H.weightOf q := by
  classical
  unfold CutGraph.weightOf
  refine Finset.sum_le_sum_of_subset fun e he => ?_
  rw [Finset.mem_filter] at *
  exact ⟨he.1, h e he.2⟩

/-- `34 W ≤ 2^κ`. -/
theorem W_le (hH : H.IsValid) : 34 * H.W ≤ 2 ^ H.κ := by
  have h2 := CutGraph.size_add_W_le hH
  omega

theorem τ_le (hH : H.IsValid) (hS : S.IsValid H) : S.τ ≤ 2 ^ (3 * H.κ) := by
  rcases hS.τ_eq with h | h <;> rw [h]
  · calc 16 = 2 ^ 4 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by have := hH.κ_ge; omega)
  · exact CutGraph.Λ_le hH

/-- `τ + 1 ≤ R`. -/
theorem τ_succ_le (hH : H.IsValid) (hS : S.IsValid H) : S.τ + 1 ≤ H.R := by
  have := CutGraph.Λ_add_le hH
  rcases hS.τ_eq with h | h <;> rw [h] <;> omega

theorem ν_le (hH : H.IsValid) (hS : S.IsValid H) (v : V) : S.ν v ≤ 2 ^ H.κ :=
  ((Finset.single_le_sum (f := S.ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
    hS.sum_le).trans (W_le hH)

/-- `R ν ≤ 2^(6 κ + 1)`. -/
theorem R_mul_ν_le (hH : H.IsValid) (hS : S.IsValid H) (v : V) :
    H.R * S.ν v ≤ 2 ^ (6 * H.κ + 1) :=
  calc H.R * S.ν v ≤ 2 ^ (5 * H.κ + 1) * 2 ^ H.κ := Nat.mul_le_mul (CutGraph.R_le hH) (ν_le hH hS v)
    _ = 2 ^ (6 * H.κ + 1) := by rw [← pow_add]; congr 1; ring

/-- `u_e ≤ 2^(10 κ)`. -/
theorem capR_le (hH : H.IsValid) (hS : S.IsValid H) (r : Row S E) :
    S.capR H r ≤ 2 ^ (10 * H.κ) := by
  classical
  have hκ := hH.κ_ge
  have hspoke : ∀ v n, n ≤ S.ν v → H.R * n ≤ 2 ^ (10 * H.κ) := fun v n hn =>
    ((Nat.mul_le_mul_left _ hn).trans (R_mul_ν_le hH hS v)).trans
      (Nat.pow_le_pow_right two_pos (by omega))
  rcases r with e | C | v | v
  · change ite _ _ _ ≤ _
    split_ifs
    · have h1 : H.w e ≤ 2 ^ H.κ :=
        (Finset.single_le_sum (f := H.w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans
          (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (W_le hH))
      calc H.R * (S.τ * H.w e) ≤ 2 ^ (5 * H.κ + 1) * (2 ^ (3 * H.κ) * 2 ^ H.κ) :=
            Nat.mul_le_mul (CutGraph.R_le hH) (Nat.mul_le_mul (τ_le hH hS) h1)
        _ = 2 ^ (5 * H.κ + 1 + (3 * H.κ + H.κ)) := by rw [← pow_add, ← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    · exact Nat.zero_le _
  · change ite _ _ _ ≤ _
    split_ifs
    · have h1 : ∑ v ∈ C.1, S.ν v ≤ 34 * H.W :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hS.sum_le
      have h2 := W_le hH
      calc S.L H C.1 ≤ 2 ^ (3 * H.κ) * 2 ^ H.κ + 2 ^ H.κ :=
            Nat.add_le_add (Nat.mul_le_mul (τ_le hH hS) ((weightOf_le _).trans
              ((Nat.le_mul_of_pos_left _ (by norm_num)).trans h2))) (h1.trans h2)
        _ ≤ 2 ^ (4 * H.κ) + 2 ^ (4 * H.κ) := by
            refine Nat.add_le_add (le_of_eq ?_) (Nat.pow_le_pow_right two_pos (by omega))
            rw [← pow_add]; congr 1; ring
        _ = 2 ^ (4 * H.κ + 1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    · exact Nat.zero_le _
  · exact hspoke v _ (Nat.le_add_right _ _)
  · exact hspoke v _ (Nat.le_add_left _ _)

/-- The costs are at most `4 R ν^R ≤ 2^(8 κ)`. -/
theorem cost_le (hH : H.IsValid) (hS : S.IsValid H) (r : Row S E) (hr : S.IsRight r) :
    4 * S.capR H r ≤ 2 ^ (8 * H.κ) := by
  have hκ := hH.κ_ge
  rcases r with e | C | v | v
  · exact hr.elim
  · exact hr.elim
  · exact hr.elim
  · calc 4 * (H.R * S.νR v) ≤ 4 * 2 ^ (6 * H.κ + 1) := Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (R_mul_ν_le hH hS v))
      _ = 2 ^ (2 + (6 * H.κ + 1)) := by rw [pow_add 2 2]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

/-! ### The bounds for the repair at the vertices -/

variable (S H) in
/-- `d_T(v)`: the weight of the edges of `H[T]` from `v` to other tops. -/
noncomputable def dT (v : V) : ℕ :=
  H.weightOf fun e => S.cand (H.graph.src e) (H.graph.tgt e) ∧ H.IsEnd e v ∧
    ¬S.P S.i (H.graph.src e) (H.graph.tgt e)

/-- `d_T(v) ≤ d(v) ≤ ν_v`. -/
theorem dT_le (hS : S.IsValid H) (v : V) : S.dT H v ≤ S.ν v := by
  classical
  refine le_trans ?_ (hS.degree_le v)
  exact weightOf_mono fun e he => he.2

omit [Fintype V] in
/-- The sum of `d_T` over a set inside of a top counts every edge that leaves the top once. -/
theorem sum_dT_eq {C : Finset V} (hC : ∀ v ∈ C, ∀ v' ∈ C, S.P S.i v v') :
    ∑ v ∈ C, S.dT H v = H.weightOf fun e => S.cand (H.graph.src e) (H.graph.tgt e) ∧
      ¬S.P S.i (H.graph.src e) (H.graph.tgt e) ∧ ¬(H.graph.src e ∈ C ↔ H.graph.tgt e ∈ C) := by
  classical
  unfold dT CutGraph.weightOf
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : S.cand (H.graph.src e) (H.graph.tgt e)
  · by_cases h2 : S.P S.i (H.graph.src e) (H.graph.tgt e)
    · simp [h2]
    · have hne : H.graph.src e ≠ H.graph.tgt e := fun h => h2 (h ▸ (S.P S.i).refl _)
      by_cases h3 : H.graph.src e ∈ C <;> by_cases h4 : H.graph.tgt e ∈ C
      · exact absurd (hC _ h3 _ h4) h2
      · rw [Finset.sum_eq_single (H.graph.src e)]
        · simp [h1, h2, h3, h4, CutGraph.IsEnd]
        · intro v hv hv'
          have : H.graph.tgt e ≠ v := fun h => h4 (h ▸ hv)
          simp [CutGraph.IsEnd, hv'.symm, this]
        · exact fun h => absurd h3 h
      · rw [Finset.sum_eq_single (H.graph.tgt e)]
        · simp [h1, h2, h3, h4, CutGraph.IsEnd]
        · intro v hv hv'
          have : H.graph.src e ≠ v := fun h => h3 (h ▸ hv)
          simp [CutGraph.IsEnd, hv'.symm, this]
        · exact fun h => absurd h4 h
      · rw [Finset.sum_eq_zero]
        · simp [h3, h4]
        · intro v hv
          have h5 : H.graph.src e ≠ v := fun h => h3 (h ▸ hv)
          have h6 : H.graph.tgt e ≠ v := fun h => h4 (h ▸ hv)
          simp [CutGraph.IsEnd, h5, h6]
  · simp [h1]

theorem same_top {C : Finset V} (h : C ∈ S.nodes) :
    ∀ v ∈ C, ∀ v' ∈ C, S.P S.i v v' := fun _ hv _ hv' =>
  (S.mem_cls.1 (subset_top h hv hv')).1 S.i le_rfl le_rfl

/-- For every node `C`, the numbers `τ d_T(v) + ν_v` sum to at most `L(C)` over `C`. -/
theorem sum_bound_le {C : Finset V} (h : C ∈ S.nodes) :
    ∑ v ∈ C, (S.τ * S.dT H v + S.ν v) ≤ S.L H C := by
  classical
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_dT_eq (same_top h)]
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
  exact weightOf_mono fun e he => ⟨he.1, he.2.2⟩

/-- For a top `C`, the numbers `τ d_T(v) + ν_v` sum to `L(C)` over `C`. -/
theorem le_sum_bound (hS : S.IsValid H) (v₀ : V) :
    S.L H (S.cls S.i v₀) ≤ ∑ v ∈ S.cls S.i v₀, (S.τ * S.dT H v + S.ν v) := by
  classical
  have h := S.cls_mem_nodes hS.i_range.1 le_rfl v₀
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_dT_eq (same_top h)]
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
  refine weightOf_mono fun e he => ⟨he.1, fun hP => he.2 ?_, he.2⟩
  have hiff : H.graph.tgt e ∈ S.cls S.i (H.graph.src e) := S.mem_cls.2
    ⟨fun l h1 h2 => by rwa [le_antisymm h2 h1], he.1⟩
  constructor
  · intro h3
    rw [← S.cls_eq_of_mem h3]; exact hiff
  · intro h3
    rw [← S.cls_eq_of_mem h3, S.cls_eq_of_mem hiff]; exact S.self_mem_cls _ _

/-! ### Steps of a path -/

variable (S H) in
/-- An edge or link joins two nodes, in the direction with the given sign. -/
inductive Step : Finset V → Finset V → Row S E → ℝ → Prop
  | edge_pos (e : E) : Step {H.graph.src e} {H.graph.tgt e} (.inl e) 1
  | edge_neg (e : E) : Step {H.graph.tgt e} {H.graph.src e} (.inl e) (-1)
  | link_pos {C C' : Finset V} (h : S.IsParent C' C) : Step C C' (.inr (.inl ⟨C, h.1⟩)) 1
  | link_neg {C C' : Finset V} (h : S.IsParent C' C) : Step C' C (.inr (.inl ⟨C, h.1⟩)) (-1)

variable (S E) in
/-- The left spoke of a vertex. -/
inductive Start : Finset V → Row S E → Prop
  | mk (v : V) : Start {v} (.inr (.inr (.inl v)))

omit [Fintype E] in
theorem step_sign {x y : Finset V} {r : Row S E} {s : ℝ} (h : S.Step H x y r s) :
    s = 1 ∨ s = -1 := by
  cases h <;> simp

omit [Fintype E] in
theorem parent_unique {C C₁ C₂ : Finset V} (h1 : S.IsParent C₁ C) (h2 : S.IsParent C₂ C) :
    C₁ = C₂ :=
  (h1.2.2.2 C₂ h2.2.1 h2.2.2.1).antisymm (h2.2.2.2 C₁ h1.2.1 h1.2.2.1)

omit [Fintype E] in
theorem step_ends {x y x' y' : Finset V} {r : Row S E} {s s' : ℝ} (h : S.Step H x y r s)
    (h' : S.Step H x' y' r s') : y = x' ∨ y = y' := by
  cases h <;> cases h'
  · exact .inr rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl
  · rename_i h1 h2; exact .inr (parent_unique h1 h2)
  · rename_i h1 h2; exact .inl (parent_unique h1 h2)
  · exact .inl rfl
  · exact .inr rfl

omit [Fintype E] in
theorem start_disjoint {x x' y : Finset V} {r : Row S E} {s : ℝ} (h : S.Start E x r) :
    ¬S.Step H x' y r s := by
  cases h; intro h; cases h

omit [Fintype E] in
open scoped Classical in
/-- The entry of a step at a test. For the link above a node `D` this says that the link crosses only the
test of `D`. -/
theorem step_chi {x y : Finset V} {r : Row S E} {s : ℝ} (h : S.Step H x y r s) (C : S.nodes) :
    S.chi H r C * s = (if x ⊆ C.1 then 1 else 0) - if y ⊆ C.1 then 1 else 0 := by
  have hlink : ∀ {D D' : Finset V} (h : S.IsParent D' D),
      (if (⟨D, h.1⟩ : S.nodes) = C then (1 : ℝ) else 0) =
        (if D ⊆ C.1 then 1 else 0) - if D' ⊆ C.1 then 1 else 0 := fun {D D'} h => by
    by_cases h1 : (⟨D, h.1⟩ : S.nodes) = C
    · have h2 : D = C.1 := congrArg Subtype.val h1
      have h3 : ¬D' ⊆ C.1 := h2 ▸ h.2.2.1.2
      simp [h3, h2]
    · have h2 : D ≠ C.1 := fun h => h1 (Subtype.ext h)
      by_cases h3 : D ⊆ C.1
      · have h4 := h.2.2.2 C.1 C.2 (h3.ssubset_of_ne h2)
        simp [h1, h3, h4]
      · have h4 : ¬D' ⊆ C.1 := fun h4 => h3 (h.2.2.1.1.trans h4)
        simp [h1, h3, h4]
  cases h with
  | edge_pos e => simp [chi]
  | edge_neg e => simp [chi]
  | link_pos h => rw [mul_one, ← hlink h]; rfl
  | link_neg h =>
    have := hlink h
    change (if (⟨y, h.1⟩ : S.nodes) = C then (1 : ℝ) else 0) * -1 = _
    rw [this]; ring

omit [Fintype E] in
open scoped Classical in
theorem start_chi {x : Finset V} {r : Row S E} (h : S.Start E x r) (C : S.nodes) :
    S.chi H r C = -if x ⊆ C.1 then 1 else 0 := by
  cases h; simp [chi]

end SplitData

end MinCostFlowRandomizedNearLinear
