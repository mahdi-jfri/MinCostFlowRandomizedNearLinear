module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Transfer

/-!
# The matrix that the program computes

The rows of `pairRows` are the matrix `J` in the proof of Lemma 8.15.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

open FlowRecord

/-- `up(d)` for a positive integer `d`, as the program computes it. -/
theorem up_eq {d : ℕ} (hd : 0 < d) : up d = ((2 ^ Nat.size (d - 1) : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : Nat.clog 2 d = Nat.size (d - 1) := by
    refine le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).2 ?_) (Nat.size_le.2 ?_)
    · have := Nat.lt_size_self (d - 1); omega
    · have := (Nat.clog_le_iff_le_pow one_lt_two).1 (le_refl (Nat.clog 2 d)); omega
  unfold up
  rw [ite_eq_right (not_le.2 hd'), Int.clog_natCast, zpow_natCast, e]
  push_cast
  rfl

/-- What one record adds to an entry of `J' + J'ᵀ`, in numbers and in the paper. -/
theorem weight_part {n : ℕ} {Q : Setoid (Fin n)} {R : Raw} (hn : R.n = n) {a b : Fin n}
    (hQ : Q a b ↔ R.same a b = true) {p : ℕ × Rec} {x y : Finset (Fin n) ⊕ Fin n} {k l : ℕ}
    (hx : p.2.1 = k ∧ k = n + n + a ∧ x = .inr a) (hy : p.2.2.1 = l ∧ l = n + n + b ∧ y = .inr b)
    (v v' : Fin n) : (p.2.2.2 : ℝ) * pairWeight Q v v' x y = (part R v v' p : ℕ) := by
  obtain ⟨rfl, hx, rfl⟩ := hx
  obtain ⟨rfl, hy, rfl⟩ := hy
  have g1 : p.2.1 - (R.n + R.n) = a := by omega
  have g2 : p.2.2.1 - (R.n + R.n) = b := by omega
  have k1 : ((a = v ∧ b = v') ∧ Q v v') ↔ ((a : ℕ) = v ∧ (b : ℕ) = v') ∧ R.same a b = true := by
    rw [← hQ, ← Fin.ext_iff, ← Fin.ext_iff]
    exact and_congr_right fun q => by rw [q.1, q.2]
  have k2 : ((a = v' ∧ b = v) ∧ Q v v') ↔ ((b : ℕ) = v ∧ (a : ℕ) = v') ∧ R.same a b = true := by
    rw [← hQ, ← Fin.ext_iff, ← Fin.ext_iff, and_comm (a := a = v')]
    exact and_congr_right fun q => by
      rw [q.1, q.2]; exact ⟨fun q => Q.symm' q, fun q => Q.symm' q⟩
  unfold pairWeight part
  simp only [Sum.inr.injEq, k1, k2, g1, g2]
  split_ifs <;> first | (push_cast; ring1) | (exfalso; tauto)

section Correct

variable {G : NetGraph} {H : CutGraph (Fin G.n) (Fin G.m)} {P : ℕ → Setoid (Fin G.n)} {i : ℕ}
  {cand : Setoid (Fin G.n)} {isLeft : Fin G.n → Bool} {f : SplitFlow (Fin G.n) (Fin G.m)}
  {node : ℕ → Finset (Fin G.n)} {R : Raw}

/-- The records that remain, as records between terminals. -/
noncomputable def lastRecords (H : CutGraph (Fin G.n) (Fin G.m)) (node : ℕ → Finset (Fin G.n))
    (R : Raw) : Multiset (FlowRecord (Finset (Fin G.n) ⊕ Fin G.n)) :=
  (toL (finalSt R).2.2).map (rename (name G.n node) (flowGrid H))

theorem lastRecords_spec (h : Reads G H P i (roundData H P i cand isLeft) f node R) (hH : H.IsValid)
    (hP : IsSequence H P i) (hf : (roundData H P i cand isLeft).IsSplit H f) :
    IsTerminalRecords H (roundData H P i cand isLeft) f (lastRecords H node R) := by
  have hu := flowGrid_pos hH
  have hg := h.good hH hP hf
  obtain ⟨-, -, h3, -, h5⟩ := finalSt_spec hg
  have h6 := (steps_rename hu h.name_injOn (h.first_ends hP.bot hP.i_range.1) h3).2
  rw [h.first_eq hu] at h6
  refine isTerminalRecords hH hP.bot hP.i_range.1 hf h6 fun r hr => ?_
  obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 hr
  obtain ⟨p, hp, rfl⟩ := mem_toL hr'
  obtain ⟨v, hv, v', hv', e1, e2⟩ := h5 p hp
  rw [h.n] at hv hv' e1 e2
  refine ⟨⟨v, hv⟩, ⟨v', hv'⟩, ?_, ?_⟩
  · change name G.n node p.2.1 = _; rw [e1]; exact name_terminal node ⟨v, hv⟩
  · change name G.n node p.2.2.1 = _; rw [e2]; exact name_terminal node ⟨v', hv'⟩

/-- The entries of the rows without the diagonal are those of `J' + J'ᵀ`. -/
theorem pairSum_eq (h : Reads G H P i (roundData H P i cand isLeft) f node R) (hH : H.IsValid)
    (hP : IsSequence H P i) (hf : (roundData H P i cand isLeft).IsSplit H f) (v v' : Fin G.n) :
    pairSum ((roundData H P i cand isLeft).children f) (lastRecords H node R) v v' =
      val ((rowsOf (R, finalSt R)).2 v) v' * flowGrid H := by
  have hg := h.good hH hP hf
  obtain ⟨-, -, -, -, h5⟩ := finalSt_spec hg
  have hrec := (lastRecords_spec h hH hP hf).isRecords
  rw [(rows_spec hg).val_eq]
  unfold pairSum lastRecords
  rw [total_rename, total_apply]
  congr 1
  unfold toL
  rw [Multiset.map_map, Multiset.map_coe, Multiset.sum_coe, Nat.cast_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun p hp => ?_)
  obtain ⟨a, ha, b, hb, e1, e2⟩ := h5 p hp
  rw [h.n] at ha hb e1 e2
  have n1 : name G.n node p.2.1 = .inr ⟨a, ha⟩ := by rw [e1]; exact name_terminal node ⟨a, ha⟩
  have n2 : name G.n node p.2.2.1 = .inr ⟨b, hb⟩ := by rw [e2]; exact name_terminal node ⟨b, hb⟩
  -- The two ends lie in the same candidate.
  have hc : cand ⟨a, ha⟩ ⟨b, hb⟩ := by
    obtain ⟨-, -, -, -, -, -, hc, -⟩ := hrec (rename (name G.n node) (flowGrid H) (toRec p.2))
      (Multiset.mem_map_of_mem _ (Multiset.mem_map.2 ⟨p, Multiset.mem_coe.2 hp, rfl⟩))
    refine hc ⟨a, ha⟩ ?_ ⟨b, hb⟩ ?_
    · change _ ∈ leafSet (name G.n node p.2.1); rw [n1]; exact Finset.mem_singleton_self _
    · change _ ∈ leafSet (name G.n node p.2.2.1); rw [n2]; exact Finset.mem_singleton_self _
  have hQ : (roundData H P i cand isLeft).children f ⟨a, ha⟩ ⟨b, hb⟩ ↔ R.same a b = true := by
    rw [Raw.same_iff, ← h.low ⟨a, ha⟩, ← h.low ⟨b, hb⟩]
    exact ⟨fun q => q.2, fun q => ⟨hc, q⟩⟩
  exact weight_part h.n hQ ⟨rfl, e1, n1⟩ ⟨rfl, e2, n2⟩ v v'

/-- The degree that the program computes. -/
theorem degs_eq (h : Reads G H P i (roundData H P i cand isLeft) f node R) (hg : Good R) (v : Fin G.n) :
    (degs R).2 v = H.crossing (P i) v := by
  classical
  rw [(degs_log.2 R hg).2 v, range_sum, h.edges_length, CutGraph.crossing, CutGraph.weightOf,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨h1, h2⟩ := h.src_eq e
  have e1 : R.blk (R.src e) = R.blk (R.tgt e) ↔ P i (H.graph.src e) (H.graph.tgt e) := by
    rw [h1, h2, h.blk]
  have e2 : (R.src e = v ∨ R.tgt e = v) ↔ H.IsEnd e v := by
    rw [h1, h2, CutGraph.IsEnd, Fin.ext_iff, Fin.ext_iff]
  unfold degPart
  simp only [e1, e2, h.w e]
  by_cases q1 : P i (H.graph.src e) (H.graph.tgt e) <;> by_cases q2 : H.IsEnd e v <;> simp [q1, q2]

/-- The unit that the program computes. -/
theorem unit_eq (h : Reads G H P i (roundData H P i cand isLeft) f node R) :
    R.unit = 2 ^ (64 * H.κ) * (2 * H.R) := by
  unfold Raw.unit CutGraph.R
  rw [CutGraph.Q₀_eq, h.κ, h.rounds, pow_add, mul_comm H.κ 64]
  ring

/-- **The program computes a pairing.** -/
theorem pairRows_spec (h : Reads G H P i (roundData H P i cand isLeft) f node R) (hH : H.IsValid)
    (hP : IsSequence H P i) (hf : (roundData H P i cand isLeft).IsSplit H f) :
    IsPairing H P i cand isLeft f (fun v v' =>
      ((((pairRows R).getD v []).filter fun a => a.1 = (v' : ℕ)).map fun a => (a.2 : ℝ)).sum *
        (2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹) ∧
    (pairRows R).length = G.n ∧
    ∀ row ∈ pairRows R, (row.map Prod.fst).Pairwise (· < ·) ∧ ∀ a ∈ row, a.1 < G.n ∧ 0 < a.2 := by
  classical
  have hg := h.good hH hP hf
  have hL := lastRecords_spec h hH hP hf
  have hrows := (rows_spec hg).ok
  set u : ℝ := (2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹ with hu
  have hR : (0 : ℝ) < H.R := by exact_mod_cast CutGraph.R_pos hH
  have hu0 : 0 < u := by rw [hu]; positivity
  have hgrid : flowGrid H = 2 * u := by rw [hu]; unfold flowGrid; field_simp
  have hunit : (R.unit : ℝ) * u = 1 := by
    rw [unit_eq h, hu]; push_cast; exact mul_inv_cancel₀ (by positivity)
  let Q := (roundData H P i cand isLeft).children f
  let T := pairSum Q (lastRecords H node R)
  have hT : ∀ v v', T v v' / 2 = val ((rowsOf (R, finalSt R)).2 v) v' * u := fun v v' => by
    change pairSum _ _ v v' / 2 = _
    rw [pairSum_eq h hH hP hf, hgrid]; ring
  -- The number that the program adds on the diagonal.
  let x : Fin G.n → ℕ := fun v => R.unit * 2 ^ Nat.size ((degs R).2 v - 1) -
    rowSum ((rowsOf (R, finalSt R)).2 v)
  have hx : ∀ v, 0 < H.crossing (P i) v → (x v : ℝ) * u = diagonal H P i T v ∧ 0 < x v := by
    intro v hv
    have hpos := diagonal_pos hf hL Q hv
    have e1 : (∑ v', T v v') / 2 = rowSum ((rowsOf (R, finalSt R)).2 v) * u := by
      rw [Finset.sum_div, Finset.sum_congr rfl fun v' _ => hT v v', ← Finset.sum_mul,
        rowSum_eq (n := G.n) (fun a ha => by have := (hrows.entry v a ha).1; rwa [h.n] at this) (hrows.keyed v),
        ← Fin.sum_univ_eq_sum_range]
      push_cast; rfl
    have e2 : roundedDegree H (P i) v = ((R.unit * 2 ^ Nat.size ((degs R).2 v - 1) : ℕ) : ℝ) * u := by
      unfold roundedDegree
      rw [up_eq hv, degs_eq h hg]
      push_cast
      rw [mul_right_comm, hunit, one_mul]
    have e3 : diagonal H P i T v = ((R.unit * 2 ^ Nat.size ((degs R).2 v - 1) : ℕ) : ℝ) * u -
        rowSum ((rowsOf (R, finalSt R)).2 v) * u := by
      rw [diagonal, ite_eq_left hv, e1, e2]
    have hlt : rowSum ((rowsOf (R, finalSt R)).2 v) < R.unit * 2 ^ Nat.size ((degs R).2 v - 1) := by
      have : 0 < diagonal H P i T v := hpos
      rw [e3, ← sub_mul] at this
      have := (mul_pos_iff_of_pos_right hu0).1 this
      exact_mod_cast sub_pos.1 this
    refine ⟨?_, Nat.sub_pos_of_lt hlt⟩
    rw [e3, ← sub_mul, ← Nat.cast_sub hlt.le]
  have hrow : ∀ v : Fin G.n, (pairRows R).getD v [] = diagRow (ctx R) v := fun v => by
    unfold pairRows
    have : (v : ℕ) < R.n := by rw [h.n]; exact v.isLt
    simp [List.getD, this]
  have hdiag : ∀ v : ℕ, diagRow (ctx R) v = if 0 < (degs R).2 v then
      keyedInsert ((rowsOf (R, finalSt R)).2 v) v (val ((rowsOf (R, finalSt R)).2 v) v +
        (R.unit * 2 ^ Nat.size ((degs R).2 v - 1) - rowSum ((rowsOf (R, finalSt R)).2 v)))
      else (rowsOf (R, finalSt R)).2 v := fun v => by
    unfold diagRow ctx
    simp only [decide_eq_true_eq]
  have hkey : ∀ v : ℕ, IsKeyed (diagRow (ctx R) v) := fun v => by
    rw [hdiag]; split_ifs
    · exact isKeyed_insert (hrows.keyed v) _ _
    · exact hrows.keyed v
  refine ⟨?_, by simp [pairRows, h.n], fun row hr => ?_⟩
  · -- The entries are those of the matrix in the proof of Lemma 8.15.
    convert isPairing_of_records hH hP cand isLeft hf hL using 1
    funext v v'
    have e1 : ((((pairRows R).getD v []).filter fun a => a.1 = (v' : ℕ)).map fun a => (a.2 : ℝ)).sum =
        val (diagRow (ctx R) v) v' := by
      rw [hrow, ← val_eq_sum (hkey v), Nat.cast_list_sum, List.map_map]
      rfl
    rw [e1]
    suffices hs : ∀ _ : Decidable (v = v'), (val (diagRow (ctx R) v) v' : ℝ) * u =
        T v v' / 2 + if v = v' then diagonal H P i T v else 0 from hs _
    intro _
    rw [hT, hdiag]
    by_cases hv : 0 < H.crossing (P i) v
    · rw [ite_eq_left (by rw [degs_eq h hg]; exact hv), val_insert (hrows.keyed v)]
      by_cases hvv : v = v'
      · subst hvv
        rw [ite_eq_left rfl, ite_eq_left rfl, ← (hx v hv).1, ← add_mul]
        push_cast [x]
        rfl
      · have : (v' : ℕ) ≠ v := fun e => hvv (Fin.ext e.symm)
        rw [ite_eq_right this, ite_eq_right hvv, add_zero]
    · rw [ite_eq_right (by rw [degs_eq h hg]; exact hv)]
      have : diagonal H P i T v = 0 := ite_eq_right hv
      rw [this]; simp
  · unfold pairRows at hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    have hv : v < G.n := by rw [← h.n]; exact List.mem_range.1 hv
    refine ⟨List.pairwise_map.2 (hkey v), fun a ha => ?_⟩
    have hold : ∀ a ∈ (rowsOf (R, finalSt R)).2 v, a.1 < G.n ∧ 0 < a.2 := fun a ha => by
      have := hrows.entry v a ha
      rwa [h.n] at this
    rw [hdiag] at ha
    split_ifs at ha with hd
    · rcases mem_insert.1 ha with rfl | ha
      · have h1 := (hx ⟨v, hv⟩ (by rw [← degs_eq h hg]; exact hd)).2
        exact ⟨hv, Nat.add_pos_right _ h1⟩
      · exact hold a ha.1
    · exact hold a ha

end Correct

end PairProgram

end MinCostFlowRandomizedNearLinear
