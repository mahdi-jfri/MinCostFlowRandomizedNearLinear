module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Diagonal

/-!
# The whole program of the pairing

The parts of the program for Lemma 8.15 are put together here.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

/-! ## The whole program -/

/-- The input of the last step. -/
noncomputable def ctx (R : Raw) : Ctx := (R.κ, R.unit, rowsOf (R, finalSt R), degs R)

/-- The rows of the matrix `J`, in units of `2^(-64 κ) / (2 R)`. -/
noncomputable def pairRows (R : Raw) : List (List (ℕ × ℕ)) :=
  (List.range R.n).map fun v => diagRow (ctx R) v

theorem sum_range_map (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem lastOk {R : Raw} (h : Good R) : LastOk (R, finalSt R) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := finalSt_spec h
  exact ⟨h, h1, h2, h4, h5⟩

/-- The rows without the diagonal. -/
theorem rows_spec {R : Raw} (h : Good R) : RowInv R (finalSt R).2.2 (rowsOf (R, finalSt R)) :=
  rowsOf_log.2 _ (lastOk h)

theorem degs_le {R : Raw} (h : Good R) (v : ℕ) : (degs R).2 v ≤ 2 ^ R.κ := by
  rw [(degs_log.2 R h).2 v]
  refine (List.sum_le_sum fun e _ => degPart_le R v e).trans ?_
  rw [map_getD_range h.w_length]
  exact h.w_sum

theorem ctxOk {R : Raw} (h : Good R) : CtxOk R.n (ctx R) := by
  have h1 := (rows_spec h).ok
  exact ⟨h.n_le, ⟨h1.bits, h1.keyed, h1.entry, fun v => (h1.sum_le v).trans
    ((lastOk h).count_lt le_rfl).le⟩, (degs_log.2 R h).1, degs_le h, unit_lt h⟩

theorem finalSt_length {R : Raw} (h : Good R) : (finalSt R).2.2.length ≤ 3 * R.σ := by
  have h1 : (finalSt R).2.2.length ≤ R.edges.length + 3 * R.n := (lastOk h).length_le
  unfold Raw.σ; omega

/-- The program for the rows without the diagonal. -/
theorem rows_log : Computes rawL rowsL (fun R => rowsOf (R, finalSt R)) Good Raw.κ Raw.time := by
  have h0 : Computes rawL (rawL.prod stateL) (fun R => (R, finalSt R)) Good Raw.κ Raw.time :=
    pairT (toT self fun R _ => R.κ_time) finalSt_log
  refine opT 7 rowsOf_log.1 h0 (fun R hR => lastOk hR) (fun R _ => ?_) fun R hR => ?_
  · change R.κ ≤ _; omega
  · have g1 := R.time_of_le (finalSt_length hR)
    have g2 := R.time_of_le' (finalSt_length hR)
    have g3 := R.κ_time
    change R.κ + (finalSt R).2.2.length + (finalSt R).2.2.length * (R.κ + 1) ≤ _
    omega

/-- The program for the input of the last step. -/
theorem ctx_log : Computes rawL ctxL ctx Good Raw.κ Raw.time := by
  have ht := fun (R : Raw) (_ : Good R) => R.κ_time
  have h1 : Computes rawL (rowsL.prod degsL) (fun R => (rowsOf (R, finalSt R), degs R)) Good Raw.κ
      Raw.time := pairT rows_log degs_log.1
  have h2 : Computes rawL .nat Raw.unit Good Raw.κ Raw.time := toT unit_log ht
  have h3 : Computes rawL .nat Raw.κ Good Raw.κ Raw.time := toT (rκ self) ht
  exact pairT h3 (pairT h2 h1)

/-- The time for all rows. -/
theorem rows_time {R : Raw} (hR : Good R) : ((List.range R.n).map fun v =>
    (((rowsOf (R, finalSt R)).2 v).length + 1) * (R.κ + 1) + 1).sum ≤ 9 * (R.time + 1) := by
  rw [sum_range_map]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]
  have h2 : ∑ v ∈ Finset.range R.n, ((rowsOf (R, finalSt R)).2 v).length ≤
    2 * (finalSt R).2.2.length := (rows_spec hR).length_le
  have h3 := finalSt_length hR
  have h4 : R.n ≤ 1 * R.σ := by unfold Raw.σ; omega
  have h6 := R.time_of_le (show (∑ v ∈ Finset.range R.n, ((rowsOf (R, finalSt R)).2 v).length) + R.n ≤
    7 * R.σ by omega)
  have h7 := R.time_of_le' h4
  omega

/-- **The program of the pairing** takes `O(σ κ)` steps with `O(κ)` word operations each. -/
theorem pairRows_log : Computes rawL (Layout.prod .nat .nat).list.list pairRows Good Raw.κ Raw.time := by
  have hrange : Computes rawL Layout.nat.list (fun R => List.range R.n) Good Raw.κ Raw.time :=
    rangeT 1 (toT (rn self) fun R _ => R.κ_time) fun R _ => R.time_of_le' (by unfold Raw.σ; omega)
  have hmap : Computes (ctxL.prod Layout.nat.list) (Layout.prod .nat .nat).list.list
      (fun x => x.2.map fun v => diagRow x.1 v) (fun x => ∀ v ∈ x.2, ∃ n, CtxOk n x.1 ∧ v < n)
      (fun x => x.1.1)
      (fun x => (x.2.map fun v => ((x.1.2.2.1.2 v).length + 1) * (x.1.1 + 1) + 1).sum) :=
    Computes.map diagRow_log (fun x => x.1.1) fun _ _ _ _ => le_rfl
  have h0 : Computes rawL (ctxL.prod Layout.nat.list) (fun R => (ctx R, List.range R.n)) Good Raw.κ
      Raw.time := pairT ctx_log hrange
  have hsz : ∀ R : Raw, Good R → R.κ ≤ 9 * (R.κ + 1) := fun R _ => by omega
  have h := opT 9 hmap h0 (fun R hR v hv => ⟨R.n, ctxOk hR, List.mem_range.1 hv⟩) hsz
    fun R hR => rows_time hR
  exact h

/-- The number of entries. -/
theorem pairRows_count {R : Raw} (h : Good R) : ((pairRows R).map List.length).sum ≤ 7 * R.σ := by
  have h1 : ((pairRows R).map List.length).sum =
      ∑ v ∈ Finset.range R.n, (diagRow (ctx R) v).length := by
    unfold pairRows
    rw [List.map_map, sum_range_map]
    rfl
  have h2 : ∀ v, (diagRow (ctx R) v).length ≤ ((rowsOf (R, finalSt R)).2 v).length + 1 := fun v => by
    unfold diagRow
    split_ifs
    · exact length_insert_le ((rows_spec h).ok.keyed v) _ _
    · exact Nat.le_succ _
  rw [h1]
  refine (Finset.sum_le_sum fun v _ => h2 v).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have h3 := (rows_spec h).length_le
  have h4 := (lastOk h).length_le
  unfold Raw.σ
  dsimp only at h4
  omega

end PairProgram

end MinCostFlowRandomizedNearLinear
