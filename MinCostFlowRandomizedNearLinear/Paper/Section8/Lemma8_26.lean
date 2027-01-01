module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_25

@[expose] public section

set_option linter.unusedSectionVars false

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace Lemma8_26

open Lemma8_17 Lemma8_19_transitions Lemma8_23 Lemma8_25

section Weights

variable {H : CutGraph V E}

theorem weightOf_le_add {p q r : E → Prop} (h : ∀ e, p e → q e ∨ r e) :
    H.weightOf p ≤ H.weightOf q + H.weightOf r := by
  classical
  rw [weightOf_eq, weightOf_eq, weightOf_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have := h e
  split_ifs <;> first | omega | (exfalso; tauto)

/-- `d^new_i ≤ d_{i+1}`. -/
theorem newDegree_le (P P' : Setoid V) (v : V) : newDegree H P P' v ≤ H.crossing P' v :=
  weightOf_mono fun _ h => ⟨h.1, h.2.1⟩

/-- `d_{i+1} ≤ d_i + d^new_i`. -/
theorem crossing_le_add (P P' : Setoid V) (v : V) :
    H.crossing P' v ≤ H.crossing P v + newDegree H P P' v := by
  classical
  refine weightOf_le_add fun e h => ?_
  by_cases hP : P (H.graph.src e) (H.graph.tgt e)
  · exact .inr ⟨h.1, h.2, hP⟩
  · exact .inl ⟨h.1, hP⟩

/-- If both ends of an edge at `v` are related by `Q`, then both are related to `v`. -/
theorem end_rel {Q : Setoid V} {e : E} {v : V} (hv : H.IsEnd e v)
    (h : Q (H.graph.src e) (H.graph.tgt e)) : Q v (H.graph.src e) ∧ Q v (H.graph.tgt e) := by
  rcases hv with rfl | rfl
  · exact ⟨Q.refl _, h⟩
  · exact ⟨Q.symm h, Q.refl _⟩

/-- An edge at `v` that leaves the top of `v` crosses `𝒫_i`. -/
theorem leaving_top_le (P : ℕ → Setoid V) (i : ℕ) (v : V) :
    leaving H (group P i i v) v ≤ H.crossing (P i) v := by
  refine weightOf_mono fun e h => ⟨h.1, fun hP => h.2 ?_⟩
  obtain ⟨h1, h2⟩ := end_rel h.1 hP
  have hmem : ∀ u, P i v u → u ∈ group P i i v := fun u hu =>
    (Lemma8_23.mem_group P i).mpr fun l h3 h4 => by rwa [le_antisymm h4 h3]
  exact ⟨fun _ => hmem _ h2, fun _ => hmem _ h1⟩

/-- "An edge at `v` that leaves `C ∩ B` but not `C` has both ends in `C`, so it does not cross `𝒫_i`, and it
crosses `𝒫_{i+1}`. So `D_{i+1,j} ≤ D_{i,j} + d^new_i`." -/
theorem leaving_succ_le {P P' : ℕ → Setoid V} {i : ℕ} (hPP : ∀ l, 1 ≤ l → l ≤ i → P' l = P l) {j : ℕ}
    (hj : 1 ≤ j) (hji : j ≤ i) (v : V) :
    leaving H (group P' (i + 1) j v) v ≤
      leaving H (group P i j v) v + newDegree H (P i) (P' (i + 1)) v := by
  classical
  refine weightOf_le_add fun e ⟨hv, hleave⟩ => ?_
  by_cases hC : H.graph.src e ∈ group P i j v ↔ H.graph.tgt e ∈ group P i j v
  swap
  · exact .inl ⟨hv, hC⟩
  -- One end is `v`, so both ends are in the old group.
  have hboth : H.graph.src e ∈ group P i j v ∧ H.graph.tgt e ∈ group P i j v := by
    have := Lemma8_23.self_mem_group P i j v
    rcases hv with h | h
    · rw [← h] at this hC ⊢
      exact ⟨this, hC.mp this⟩
    · rw [← h] at this hC ⊢
      exact ⟨hC.mpr this, this⟩
  rw [Lemma8_23.mem_group, Lemma8_23.mem_group] at hboth
  refine .inr ⟨hv, fun hP' => hleave ?_, (P i).trans ((P i).symm (hboth.1 i hji le_rfl))
    (hboth.2 i hji le_rfl)⟩
  obtain ⟨h1, h2⟩ := end_rel hv hP'
  have hmem : ∀ u, (∀ l, j ≤ l → l ≤ i → P l v u) → P' (i + 1) v u → u ∈ group P' (i + 1) j v := by
    intro u hu hu'
    refine (Lemma8_23.mem_group P' (i + 1)).mpr fun l h3 h4 => ?_
    rcases Nat.lt_or_eq_of_le h4 with h5 | rfl
    · rw [hPP l (hj.trans h3) (by omega)]
      exact hu l h3 (by omega)
    · exact hu'
  exact ⟨fun _ => hmem _ hboth.2 h2, fun _ => hmem _ hboth.1 h1⟩

end Weights

section Pieces

variable {H : CutGraph V E} {𝓡 : TreeRules H} (o : Outcome H) (z : V → ℝ) {i : ℕ}

theorem step_le (hi : 1 ≤ i) (v : V) :
    |𝓡.f o z (i + 1) v - 𝓡.f o z i v| + 𝓡.ρ o z (i + 1) v ≤ 𝓡.ρ o z i v + 2 * 𝓡.y o z i v := by
  unfold TreeRules.ρ
  by_cases h : 𝓡.High o i v
  · have hy : 𝓡.y o z i v = |z v - 𝓡.f o z (i + 1) v| := by
      simp only [TreeRules.y, h, ite_true]
    have := abs_sub_le (𝓡.f o z (i + 1) v) (z v) (𝓡.f o z i v)
    rw [abs_sub_comm (𝓡.f o z (i + 1) v) (z v)] at this
    rw [hy]
    linarith
  · rw [f_succ_low o z hi h, y_low o z h]
    simp

theorem Y_succ (hi : 1 ≤ i) (v : V) : 𝓡.Y o z (i + 1) v = 𝓡.Y o z i v + 𝓡.y o z i v :=
  Finset.sum_Ico_succ_top hi _

theorem pathLength_succ (hi : 1 ≤ i) (v : V) : 𝓡.pathLength o z (i + 1) v =
    𝓡.pathLength o z i v + |𝓡.f o z (i + 1) v - 𝓡.f o z i v| :=
  Finset.sum_Ico_succ_top hi _

theorem Y_one (v : V) : 𝓡.Y o z 1 v = 0 := by simp [TreeRules.Y]

theorem ρ_one (v : V) : 𝓡.ρ o z 1 v = 0 := by simp [TreeRules.ρ, f_one]

theorem path_le (hi : 1 ≤ i) (v : V) :
    𝓡.pathLength o z i v + 𝓡.ρ o z i v ≤ 2 * 𝓡.Y o z i v := by
  induction i, hi using Nat.le_induction with
  | base => simp [Y_one, ρ_one, TreeRules.pathLength]
  | succ i hi ih =>
    rw [pathLength_succ o z hi, Y_succ o z hi]
    linarith [step_le (𝓡 := 𝓡) o z hi v]

/-- `d^new_i` as a real vector. -/
noncomputable def new (𝓡 : TreeRules H) (o : Outcome H) (i : ℕ) (v : V) : ℝ :=
  newDegree H (𝓡.partsOf o i i) (𝓡.partsOf o (i + 1) (i + 1)) v

theorem degree_succ_le (i : ℕ) (v : V) :
    𝓡.degree o (i + 1) v ≤ 𝓡.degree o i v + new 𝓡 o i v := by
  unfold new TreeRules.degree
  exact_mod_cast crossing_le_add (H := H) (𝓡.partsOf o i i) (𝓡.partsOf o (i + 1) (i + 1)) v

theorem new_le (i : ℕ) (v : V) : new 𝓡 o i v ≤ 𝓡.degree o (i + 1) v := by
  unfold new TreeRules.degree
  exact_mod_cast newDegree_le (H := H) (𝓡.partsOf o i i) (𝓡.partsOf o (i + 1) (i + 1)) v

/-- `𝒞_{i+1} ≤ 𝒞_i + (d^new_i)ᵀ ℓ_i + (d_i + d^new_i)ᵀ |f_{i+1} - f_i|`. -/
theorem variationAt_succ_le (h𝓡 : 𝓡.IsValid) (hi : 1 ≤ i) :
    𝓡.variationAt o z (i + 1) ≤ 𝓡.variationAt o z i +
      ∑ v, (new 𝓡 o i v * 𝓡.pathLength o z i v +
        (𝓡.degree o i v + new 𝓡 o i v) * |𝓡.f o z (i + 1) v - 𝓡.f o z i v|) := by
  have hPP : ∀ l, 1 ≤ l → l ≤ i → 𝓡.partsOf o (i + 1) l = 𝓡.partsOf o i l := fun l _ h2 =>
    parts_succ_of_le o.value hi h2
  rw [variationAt_eq o z h𝓡, variationAt_eq o z h𝓡, Finset.sum_Ico_succ_top hi,
    Finset.sum_add_distrib, ← add_assoc]
  refine add_le_add ?_ ?_
  · have hpath : ∑ v, new 𝓡 o i v * 𝓡.pathLength o z i v = ∑ j ∈ Finset.Ico 1 i, ∑ v,
        new 𝓡 o i v * |𝓡.f o z (j + 1) v - 𝓡.f o z j v| := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
    rw [hpath, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold new
    exact_mod_cast leaving_succ_le (H := H) hPP h1 h2.le v
  · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := leaving_succ_le (H := H) hPP hi le_rfl v
    have h2 := leaving_top_le (H := H) (𝓡.partsOf o i) i v
    unfold new TreeRules.degree
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)

/-- The last computation of part (b), at one vertex. -/
theorem vertex_le {a r r' l Y y d d' n : ℝ} (hd : 0 ≤ d) (hn : 0 ≤ n) (hr' : 0 ≤ r') (hy : 0 ≤ y)
    (h1 : a + r' ≤ r + 2 * y) (h2 : l + r ≤ 2 * Y) (h3 : d' ≤ d + n) (h4 : n ≤ d') :
    (n * l + (d + n) * a) + d' * (r' + 2 * (Y + y)) - d * (r + 2 * Y) ≤
      2 * ((n + d' - d) * Y) + 2 * ((d + 2 * d') * y) := by
  have e1 := mul_le_mul_of_nonneg_right h3 hr'
  have e2 := mul_le_mul_of_nonneg_left h1 (add_nonneg hd hn)
  have e3 := mul_le_mul_of_nonneg_left h2 hn
  have e4 := mul_le_mul_of_nonneg_right h4 hy
  linarith

theorem part_b (h𝓡 : 𝓡.IsValid) (hi : 1 ≤ i) :
    𝓡.Φ o z (i + 1) - 𝓡.Φ o z i ≤
      2 * ∑ v, (new 𝓡 o i v + 𝓡.degree o (i + 1) v - 𝓡.degree o i v) * 𝓡.Y o z i v +
      2 * ∑ v, (𝓡.degree o i v + 2 * 𝓡.degree o (i + 1) v) * 𝓡.y o z i v := by
  have h1 := variationAt_succ_le (𝓡 := 𝓡) o z h𝓡 hi
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => vertex_le
    (a := |𝓡.f o z (i + 1) v - 𝓡.f o z i v|) (r := 𝓡.ρ o z i v) (r' := 𝓡.ρ o z (i + 1) v)
    (l := 𝓡.pathLength o z i v) (Y := 𝓡.Y o z i v) (y := 𝓡.y o z i v)
    (d := 𝓡.degree o i v) (d' := 𝓡.degree o (i + 1) v) (n := new 𝓡 o i v)
    (degree_nonneg o i v) (Nat.cast_nonneg _) (abs_nonneg _) (y_nonneg o z i v)
    (step_le o z hi v) (path_le o z hi v)
    (degree_succ_le o i v) (new_le o i v)
  rw [Finset.sum_add_distrib] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum,
    ← Finset.mul_sum] at h2
  unfold TreeRules.Φ
  simp only [Y_succ o z hi]
  linarith

end Pieces

end Lemma8_26

section Results

variable {H : CutGraph V E} (hH : H.IsValid) {𝓡 : TreeRules H} (h𝓡 : 𝓡.IsValid) (o : Outcome H)

include hH h𝓡

variable (z : V → ℝ) {i : ℕ} (hi : 1 ≤ i)

include hi

/-- **Lemma 8.26.** (a) `|f_{i+1} - f_i| + ρ_{i+1} ≤ ρ_i + 2 y_i` and `ℓ_i + ρ_i ≤ 2 Y_i` at every vertex. (b)
`Φ_{i+1} - Φ_i ≤ 2 (d^new_i + d_{i+1} - d_i)ᵀ Y_i + 2 (d_i + 2 d_{i+1})ᵀ y_i`. -/
theorem lemma_8_26 (hi' : i < H.κ₀) :
    (∀ v, |𝓡.f o z (i + 1) v - 𝓡.f o z i v| + 𝓡.ρ o z (i + 1) v ≤ 𝓡.ρ o z i v + 2 * 𝓡.y o z i v ∧
      𝓡.pathLength o z i v + 𝓡.ρ o z i v ≤ 2 * 𝓡.Y o z i v) ∧
    𝓡.Φ o z (i + 1) - 𝓡.Φ o z i ≤
      2 * ∑ v, ((newDegree H (𝓡.partsOf o i i) (𝓡.partsOf o (i + 1) (i + 1)) v : ℝ) +
        𝓡.degree o (i + 1) v - 𝓡.degree o i v) * 𝓡.Y o z i v +
      2 * ∑ v, (𝓡.degree o i v + 2 * 𝓡.degree o (i + 1) v) * 𝓡.y o z i v :=
  ⟨fun v => ⟨Lemma8_26.step_le o z hi v, Lemma8_26.path_le o z hi v⟩, Lemma8_26.part_b o z h𝓡 hi⟩

end Results

end MinCostFlowRandomizedNearLinear
