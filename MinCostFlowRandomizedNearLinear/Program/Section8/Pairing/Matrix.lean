module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_15

/-!
# The matrix from any records that the elimination leaves

Lemma 8.15 states only that a matrix exists. For the program we need that the matrix that it computes has the
properties (a) to (d). So this file states the two parts of the proof of Lemma 8.15 for given records. The
first part is `Lemma8_15.isTerminalRecords`, which uses the walks of the records. The second part has the
argument of `lemma_8_15`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

open scoped Classical
open FlowRecord

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Records between terminals that arise from the first records by pairings are as in Lemma 8.15. -/
theorem isTerminalRecords {H : CutGraph V E} {f : SplitFlow V E} (hH : H.IsValid) {S : SplitData V}
    (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i) (hf : S.IsSplit H f) {L : Multiset (FlowRecord (Finset V ⊕ V))}
    (hstep : Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) (firstRecords H S f) L)
    (hterm : ∀ r ∈ L, ∃ v v', r.tail = .inr v ∧ r.head = .inr v') : IsTerminalRecords H S f L :=
  Lemma8_15.isTerminalRecords hH h1 hi hf hstep hterm

/-- The diagonal that makes the row of every `v` in `V_+` sum to `up(d(v))`. -/
noncomputable def diagonal (H : CutGraph V E) (P : ℕ → Setoid V) (i : ℕ) (T : V → V → ℝ) (v : V) : ℝ :=
  if 0 < H.crossing (P i) v then roundedDegree H (P i) v - (∑ v', T v v') / 2 else 0

/-- The diagonal is positive on `V_+`. -/
theorem diagonal_pos {H : CutGraph V E} {P : ℕ → Setoid V} {i : ℕ} {cand : Setoid V}
    {isLeft : V → Bool} {f : SplitFlow V E} (hf : (roundData H P i cand isLeft).IsSplit H f)
    {L : Multiset (FlowRecord (Finset V ⊕ V))}
    (hL : IsTerminalRecords H (roundData H P i cand isLeft) f L) (Q : Setoid V) {v : V}
    (hv : 0 < H.crossing (P i) v) : 0 < diagonal H P i (pairSum Q L) v := by
  have h1 := (sum_pairSum_le (Q := Q) hL v).trans (spokeFacts hf v).abs_le
  have h2 : (H.crossing (P i) v : ℝ) ≤ roundedDegree H (P i) v := (up_nat hv).1
  have h3 : (0 : ℝ) < H.crossing (P i) v := by exact_mod_cast hv
  rw [diagonal, ite_eq_left hv]
  linarith

/-- The paragraph "The matrix" in the proof of Lemma 8.15, for given records. -/
theorem isPairing_of_records {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ}
    (hP : IsSequence H P i) (cand : Setoid V) (isLeft : V → Bool) {f : SplitFlow V E}
    (hf : (roundData H P i cand isLeft).IsSplit H f) {L : Multiset (FlowRecord (Finset V ⊕ V))}
    (hL : IsTerminalRecords H (roundData H P i cand isLeft) f L) :
    IsPairing H P i cand isLeft f fun v v' =>
      pairSum ((roundData H P i cand isLeft).children f) L v v' / 2 +
        if v = v' then diagonal H P i (pairSum ((roundData H P i cand isLeft).children f) L) v else 0 := by
  have hfacts := spokeFacts hf
  let Q := (roundData H P i cand isLeft).children f
  -- `T = J' + J'ᵀ`, and the diagonal makes the row of every `v` sum to `d̄_v`.
  let T := pairSum Q L
  let D : V → ℝ := diagonal H P i T
  have hT0 : ∀ v v', 0 ≤ T v v' := pairSum_nonneg hL
  have hrow : ∀ v, ∑ v', T v v' ≤ 5 / 4 * H.crossing (P i) v := fun v =>
    (sum_pairSum_le hL v).trans (hfacts v).abs_le
  have hup : ∀ v, 0 < H.crossing (P i) v → (H.crossing (P i) v : ℝ) ≤ roundedDegree H (P i) v :=
    fun v hv => (up_nat hv).1
  have hD : ∀ v, 0 < H.crossing (P i) v → 3 / 8 * roundedDegree H (P i) v ≤ D v := by
    intro v hv
    simp only [D, diagonal, ite_eq_left hv]
    linarith [hrow v, hup v hv]
  have hD0 : ∀ v, 0 ≤ D v := by
    intro v
    by_cases hv : 0 < H.crossing (P i) v
    · have h1 := hup v hv
      have h2 : (0 : ℝ) ≤ H.crossing (P i) v := Nat.cast_nonneg _
      linarith [hD v hv]
    · simp only [D, diagonal, ite_eq_right hv, le_refl]
  have hTpos : ∀ v v', T v v' ≠ 0 → 0 < H.crossing (P i) v := by
    intro v v' h
    by_contra h0
    have h1 : H.crossing (P i) v = 0 := by omega
    have h2 := (Finset.single_le_sum (fun x _ => hT0 v x) (Finset.mem_univ v')).trans (hrow v)
    rw [h1, Nat.cast_zero, mul_zero] at h2
    exact h (h2.antisymm (hT0 v v'))
  let J : V → V → ℝ := fun v v' => T v v' / 2 + if v = v' then D v else 0
  have hJT : ∀ v v', T v v' / 2 ≤ J v v' := fun v v' => by
    have := hD0 v
    simp only [J]
    split_ifs <;> linarith
  have hJ0 : ∀ v v', 0 ≤ J v v' := fun v v' => (by linarith [hT0 v v'] : 0 ≤ T v v' / 2).trans (hJT v v')
  change IsPairing H P i cand isLeft f J
  refine ⟨?_, hJ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Symmetry.
    intro v v'
    by_cases h : v = v'
    · rw [h]
    · simp only [J, h, Ne.symm h, ite_false]
      rw [show T v v' = T v' v from pairSum_symm v v']
  · -- `J` is a matrix on `V_+`.
    intro v v' h
    by_cases hT : T v v' = 0
    · by_cases hv : v = v'
      · subst hv
        have : 0 < H.crossing (P i) v := by
          by_contra h0
          exact h (by simp [J, D, diagonal, hT, h0])
        exact ⟨this, this⟩
      · exact absurd (by simp [J, hT, hv]) h
    · exact ⟨hTpos v v' hT, hTpos v' v (by rwa [show T v' v = T v v' from pairSum_symm v' v])⟩
  · -- (a)
    intro v v' h
    by_contra hc
    have hne : v ≠ v' := fun h => hc (h ▸ Q.refl v)
    have hT : T v v' = 0 := pairSum_child hc
    simp [J, hne, hT] at h
  · -- (b)
    intro v hv
    simp only [J, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_div, D, diagonal, ite_eq_left hv]
    ring
  · -- (c)
    intro v hv
    have h2 := (up_nat hv).2.1
    have h0 : 0 ≤ roundedDegree H (P i) v := (Nat.cast_nonneg _).trans (hup v hv)
    by_cases hm : IsMarked H (P i) isLeft f v
    · -- The diagonal entry is enough.
      have h1 : J v v ≤ ∑ v' with IsMarked H (P i) isLeft f v', J v v' :=
        Finset.single_le_sum (fun x _ => hJ0 v x) (Finset.mem_filter.2 ⟨Finset.mem_univ v, hm⟩)
      have h3 : D v ≤ J v v := by
        simp only [J, ite_true]
        linarith [hT0 v v]
      linarith [hD v hv]
    · have h1 := sum_pairSum_marked hf hL hv hm
      have h3 : (∑ v' with IsMarked H (P i) isLeft f v', T v v') / 2 ≤
          ∑ v' with IsMarked H (P i) isLeft f v', J v v' := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum fun v' _ => hJT v v'
      have h4 : 3 / 4 * (H.crossing (P i) v : ℝ) ≤
        ∑ v' with IsMarked H (P i) isLeft f v', T v v' := h1
      have h5 : roundedDegree H (P i) v ≤ 2 * H.crossing (P i) v := h2
      linarith
  · -- (d)
    intro z
    have h1 := sum_pairSum_cost (Q := Q) hL ((roundData H P i cand isLeft).copyPrice z)
    have h2 := lemma_8_12 hH hP cand isLeft z
    have h3 : ∀ v, (roundData H P i cand isLeft).copyPrice z {v} = atVertices P i z v :=
      SplitData.copyPrice_singleton (S := roundData H P i cand isLeft) hP.bot hP.i_range.1 z
    simp only [h3] at h1
    have h4 : ∑ v, ∑ v', J v v' * |atVertices P i z v - atVertices P i z v'| =
        (∑ v, ∑ v', T v v' * |atVertices P i z v - atVertices P i z v'|) / 2 := by
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
      by_cases h : v = v'
      · simp [h]
      · simp only [J, h, ite_false]; ring
    have h5 : 0 ≤ (H.Λ : ℝ) * priceSize H P i z :=
      mul_nonneg (Nat.cast_nonneg _) (priceSize_nonneg z)
    have h6 : ∑ v, ∑ v', T v v' * |atVertices P i z v - atVertices P i z v'| ≤
      2 * (5 / 4 * (H.Λ * priceSize H P i z)) := h1.trans (by linarith)
    rw [h4]
    linarith
  · -- The grid.
    have hR : (0 : ℝ) < H.R := by
      have := hH.Q₀_ge
      exact_mod_cast (by unfold CutGraph.R; omega : 0 < H.R)
    have hg : flowGrid H = 2 * (2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹ := by
      unfold flowGrid
      field_simp
    have hhalf : ∀ x, OnGrid (flowGrid H) x → OnGrid ((2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹) (x / 2) := by
      rintro x ⟨k, rfl⟩
      exact ⟨k, by rw [hg]; ring⟩
    have hadd : ∀ {x y : ℝ}, OnGrid (flowGrid H) x → OnGrid (flowGrid H) y →
        OnGrid (flowGrid H) (x + y) := by
      rintro x y ⟨k, rfl⟩ ⟨l, rfl⟩
      exact ⟨k + l, by push_cast; ring⟩
    have hTg : ∀ v v', OnGrid (flowGrid H) (T v v') := pairSum_grid hL
    have hDg : ∀ v, OnGrid ((2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹) (D v) := by
      intro v
      by_cases hv : 0 < H.crossing (P i) v
      · obtain ⟨k, hk⟩ := (up_nat hv).2.2
        have hsum : OnGrid (flowGrid H) (∑ v', T v v') :=
          Finset.sum_induction _ _ (fun _ _ => hadd) ⟨0, by simp⟩ fun v' _ => hTg v v'
        obtain ⟨l, hl⟩ := hhalf _ hsum
        refine ⟨k * (2 ^ (64 * H.κ) * (2 * H.R)) - l, ?_⟩
        simp only [D, diagonal, ite_eq_left hv, hl]
        rw [show roundedDegree H (P i) v = (k : ℝ) from hk]
        push_cast
        field_simp
      · exact ⟨0, by simp [D, diagonal, hv]⟩
    intro v v'
    obtain ⟨k, hk⟩ := hhalf _ (hTg v v')
    obtain ⟨l, hl⟩ := hDg v
    simp only [J, hk]
    split_ifs
    · exact ⟨k + l, by rw [hl]; push_cast; ring⟩
    · exact ⟨k, by ring⟩

end PairProgram

end MinCostFlowRandomizedNearLinear
