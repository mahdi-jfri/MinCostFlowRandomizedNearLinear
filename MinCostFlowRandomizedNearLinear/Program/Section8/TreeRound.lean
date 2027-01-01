module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_17.Round
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeChoices
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeSample

/-!
# Helpers for Lemma 8.29: one round of Algorithm 7

The function `roundL` makes a round on lists. `roundL_eq` says that this is the round of `TreeRules.round` with
the choices `rules`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## The parts of a round -/

/-- The sides: left if the current bit of the name is `0`. -/
def sideList (name : List ℕ) (bit : ℕ) : List Bool := name.map fun k => !k.testBit bit

/-- The degrees of the vertices on the side `b`, and zero for the others. -/
def halfWeights (n : ℕ) (d : List ℕ) (side : List Bool) (b : Bool) : List ℕ :=
  (List.range n).map fun v => if side.getD v false == b then d.getD v 0 else 0

/-- The children of the candidates. -/
def newCand (n : ℕ) (cand : List ℕ) (low : List Bool) : List ℕ :=
  canon ((List.range n).map fun v => cand.getD v 0 + cand.getD v 0 + (low.getD v false).toNat)

/-- The number `2^(64 κ) 2 R`: the entries of `J` are multiples of its inverse. -/
def scale (c : Ctx) : ℕ := 2 ^ (64 * c.κ) * (2 * c.graph.R)

/-- The partner of `v` for the random number `a / 2^(128 κ)`. -/
def partnerL (c : Ctx) (a : ℕ) (d : List ℕ) (side low : List Bool) (rows : List (List (ℕ × ℕ))) (v : ℕ) : ℕ :=
  scan (markedFirst (fun u => low.getD u false == side.getD u false) (rows.getD v []))
    (a * 2 ^ Nat.size (d.getD v 0 - 1) * scale c) (128 * c.κ) v

/-- Every vertex takes the name of its partner. -/
def newNames (c : Ctx) (a : ℕ) (d : List ℕ) (side low : List Bool) (rows : List (List (ℕ × ℕ)))
    (name : List ℕ) : List ℕ :=
  (List.range c.n).map fun v => name.getD (partnerL c a d side low rows v) 0

/-- The next bit, if the random number is less than `1 / 8` and the current bit is not the last one. -/
def newBit (c : Ctx) (a bit : ℕ) : ℕ :=
  if decide (a * 2 ^ 3 < 2 ^ (128 * c.κ)) && decide (bit + 1 < c.κ) then bit + 1 else bit

variable {Out : Type} (B : Subroutines Out)

/-- One round on lists. The state has the candidates, the names, and the index of the current bit. -/
def roundL (c : Ctx) (pl : List (List ℕ)) (a : ℕ) (st : List ℕ × List ℕ × ℕ) : List ℕ × List ℕ × ℕ :=
  let d := degrees c (pl.getD (pl.length - 1) [])
  let side := sideList st.2.1 st.2.2
  let out := B.split (c, pl, st.1, 512 * c.rounds, halfWeights c.n d side true, halfWeights c.n d side false)
  let low := B.low out
  (newCand c.n st.1 low, newNames c a d side low (B.pair (c, pl, st.1, side, out)) st.2.1, newBit c a st.2.2)

/-- The state of a stage as lists. -/
noncomputable def stCode {n : ℕ} (s : StageState (Fin n)) : List ℕ × List ℕ × ℕ :=
  (labels s.cand, List.ofFn s.name, s.bit)

/-! ## The round on lists is the round of Algorithm 7 -/

theorem size_pred {d : ℕ} (hd : 0 < d) : Nat.size (d - 1) = Nat.clog 2 d := by
  refine le_antisymm (Nat.size_le.2 ?_) (Nat.clog_le_of_le_pow ?_)
  · have := Nat.le_pow_clog (b := 2) (by norm_num) d
    omega
  · have := Nat.lt_size_self (d - 1)
    omega

variable (c : Ctx) (hc : c.Ok) (h0 : 0 < c.n) {P : ℕ → Setoid (Fin c.n)} {i : ℕ}
  (hP : IsSequence c.graph P i) (s : StageState (Fin c.n))

theorem last_seq (hi : 1 ≤ i) : ((seq P i).map labels).getD (((seq P i).map labels).length - 1) [] =
    labels (P i) := by
  have h : i - 1 < i := by omega
  simp [seq, List.getD_eq_getElem?_getD, h, Nat.sub_add_cancel hi]

theorem sideList_eq : sideList (List.ofFn s.name) s.bit = List.ofFn (TreeRules.side s) := by
  rw [sideList, List.map_ofFn]
  rfl

/-- The stored form of the split of a round. -/
theorem code_round : code c (roundData c.graph P i s.cand (TreeRules.side s)) =
    (c, (seq P i).map labels, labels s.cand, 512 * c.rounds,
      halfWeights c.n (degrees c (labels (P i))) (List.ofFn (TreeRules.side s)) true,
      halfWeights c.n (degrees c (labels (P i))) (List.ofFn (TreeRules.side s)) false) := by
  have h1 : List.ofFn (roundData c.graph P i s.cand (TreeRules.side s)).νL =
      halfWeights c.n (degrees c (labels (P i))) (List.ofFn (TreeRules.side s)) true := by
    refine ofFn_eq_range_map _ _ fun v => ?_
    rw [getD_ofFn, degrees_getD]
    simp only [roundData]
    cases TreeRules.side s v <;> rfl
  have h2 : List.ofFn (roundData c.graph P i s.cand (TreeRules.side s)).νR =
      halfWeights c.n (degrees c (labels (P i))) (List.ofFn (TreeRules.side s)) false := by
    refine ofFn_eq_range_map _ _ fun v => ?_
    rw [getD_ofFn, degrees_getD]
    simp only [roundData]
    cases TreeRules.side s v <;> rfl
  rw [← h1, ← h2]
  rfl

theorem newCand_eq {S : SplitData (Fin c.n)} {f : SplitFlow (Fin c.n) (Fin c.e)} {low : List Bool}
    (h : ∀ v : Fin c.n, f.low {v} ↔ low.getD v false = true) :
    newCand c.n (labels S.cand) low = labels (S.children f) := by
  refine canon_eq _ _ fun v u => ?_
  change _ ↔ S.cand v u ∧ (f.low {v} ↔ f.low {u})
  rw [← labels_eq_iff, h, h]
  cases low.getD v false <;> cases low.getD u false <;> simp <;> omega

theorem newBit_eq (a : ℕ) : newBit c a s.bit =
    if (a : ℝ) / 2 ^ (128 * c.κ) < 1 / 8 ∧ s.bit + 1 < c.κ then s.bit + 1 else s.bit := by
  have h : (a : ℝ) / 2 ^ (128 * c.κ) < 1 / 8 ↔ a * 2 ^ 3 < 2 ^ (128 * c.κ) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
    rw [show (a : ℝ) * 8 = ((a * 2 ^ 3 : ℕ) : ℝ) by push_cast; ring]
    exact_mod_cast Iff.rfl
  simp only [newBit, h, Bool.and_eq_true, decide_eq_true_eq]

/-- An entry of the matrix in terms of the stored row. -/
theorem entry_eq (rows : List (List (ℕ × ℕ))) (v u : Fin c.n) :
    entry c rows v u = weightAt (rows.getD v []) u * (scale c : ℝ)⁻¹ := by
  unfold entry weightAt scale
  congr 1
  · rw [Nat.cast_list_sum, List.map_map]
    rfl
  · push_cast
    rfl

theorem sum_entry (rows : List (List (ℕ × ℕ))) (v : Fin c.n) (l : List (Fin c.n)) :
    (l.map (entry c rows v)).sum =
      ((l.map fun u : Fin c.n => weightAt (rows.getD v []) u).sum : ℕ) * (scale c : ℝ)⁻¹ := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, entry_eq]
    push_cast
    ring

include hc in
theorem scale_pos : 0 < scale c := by
  obtain ⟨ρ, h, -⟩ := Lemma8_17.R_eq hc.valid
  rw [scale, h]
  positivity

theorem getD_mem_or {α : Type*} (l : List (List α)) (v : ℕ) : l.getD v [] ∈ l ∨ l.getD v [] = [] := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[v]? with _ | a
  · exact .inr rfl
  · exact .inl (List.mem_of_getElem? h)

include hc hP in
/-- The search in the stored row finds the partner. -/
theorem partnerL_eq (a : ℕ) {low : List Bool} (v : Fin c.n)
    (hlow : ∀ v : Fin c.n, (flowOf B c (roundData c.graph P i s.cand (TreeRules.side s))).low {v} ↔
      low.getD v false = true) :
    partnerL c a (degrees c (labels (P i))) (List.ofFn (TreeRules.side s)) low
      (rowsOf B c P i s.cand (TreeRules.side s)) v =
      (((rules B c h0).partner P i s ((a : ℝ) / 2 ^ (128 * c.κ)) v : Fin c.n) : ℕ) := by
  classical
  obtain ⟨hpair, -, hrows, -⟩ := rowsOf_spec B c hc hP s.cand (TreeRules.side s)
  set rows := rowsOf B c P i s.cand (TreeRules.side s) with hrowsdef
  set f := flowOf B c (roundData c.graph P i s.cand (TreeRules.side s)) with hf
  have hrow : ((rows.getD v []).map Prod.fst).Pairwise (· < ·) ∧
      ∀ a ∈ rows.getD v [], a.1 < c.n ∧ 0 < a.2 := by
    rcases getD_mem_or rows v with h | h
    · exact hrows _ h
    · rw [h]
      exact ⟨List.Pairwise.nil, by simp⟩
  have hsc := scale_pos c hc
  have hsc' : (0 : ℝ) < scale c := by exact_mod_cast hsc
  -- The nonzero entries of the row are at vertices with positive degree.
  have hsupp : ∀ u : Fin c.n, weightAt (rows.getD v []) u ≠ 0 →
      0 < c.graph.crossing (P i) v ∧ 0 < c.graph.crossing (P i) u := fun u hu => by
    refine hpair.support v u ?_
    rw [entry_eq]
    exact mul_ne_zero (by exact_mod_cast hu) (inv_ne_zero hsc'.ne')
  rw [partnerL, degrees_getD]
  rcases Nat.eq_zero_or_pos (c.graph.crossing (P i) v) with hd | hd
  · -- A vertex outside `V_+` has an empty row and keeps its name.
    have hnil : rows.getD v [] = [] := by
      rw [row_eq hrow.1 hrow.2]
      have : (List.finRange c.n).filter (fun u : Fin c.n => decide (weightAt (rows.getD v []) u ≠ 0)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun u _ => ?_
        simp only [decide_eq_true_eq, not_not]
        by_contra h
        exact absurd (hsupp u h).1 (by omega)
      rw [this]
      rfl
    rw [Lemma8_17.partner_of_zero s (by positivity) hd, hnil]
    rfl
  · let marked : Fin c.n → Prop := IsMarked c.graph (P i) (TreeRules.side s) f
    let m : ℕ → Bool := fun u => if h : u < c.n then decide (marked ⟨u, h⟩) else false
    have hm : ∀ u : Fin c.n, m u = decide (marked u) := fun u => by
      simp only [m, u.2, dite_true]
    have h1 : markedFirst (fun u => low.getD u false == (List.ofFn (TreeRules.side s)).getD u false)
        (rows.getD v []) = markedFirst m (rows.getD v []) := by
      have h2 : ∀ a ∈ rows.getD v [],
          (low.getD a.1 false == (List.ofFn (TreeRules.side s)).getD a.1 false) = m a.1 := by
        intro a ha
        rw [row_eq hrow.1 hrow.2] at ha
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        have h3 := (hsupp u (by simpa using (List.mem_filter.mp hu).2)).2
        dsimp only
        rw [hm, getD_ofFn, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        change _ ↔ 0 < _ ∧ (f.low {u} ↔ _)
        rw [hlow u, Bool.eq_iff_iff]
        exact ⟨fun h => ⟨h3, h⟩, fun h => h.2⟩
      unfold markedFirst
      rw [List.filter_congr h2, List.filter_congr fun a ha => congrArg (!·) (h2 a ha)]
    rw [h1, @scan_markedFirst c.n (@instBEqOfDecidableEq _ fun a b => Classical.propDecidable (a = b)) _ _
      hrow.1 hrow.2 m]
    simp only [hm]
    change _ = (((_ : List (Fin c.n))[List.findIdx _ _]?).getD v : Fin c.n).val
    have hup : roundedDegree c.graph (P i) v = 2 ^ Nat.size (c.graph.crossing (P i) v - 1) := by
      rw [roundedDegree, Lemma8_17.up_natCast hd, size_pred hd]
    -- The two searches use the same comparison.
    have hcmp : ∀ S : ℕ, (a : ℝ) / 2 ^ (128 * c.κ) < S * (scale c : ℝ)⁻¹ / roundedDegree c.graph (P i) v ↔
        a * 2 ^ Nat.size (c.graph.crossing (P i) v - 1) * scale c < S * 2 ^ (128 * c.κ) := fun S => by
      rw [hup, ← div_eq_mul_inv, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [show (a : ℝ) * (scale c * 2 ^ Nat.size (c.graph.crossing (P i) v - 1)) =
        ((a * 2 ^ Nat.size (c.graph.crossing (P i) v - 1) * scale c : ℕ) : ℝ) by push_cast; ring]
      exact_mod_cast Iff.rfl
    simp only [← hcmp, ← sum_entry]
    rfl

include hc hP in
/-- **One round.** -/
theorem roundL_eq (a : ℕ) : roundL B c ((seq P i).map labels) a (stCode s) =
    stCode ((rules B c h0).round P i s ((a : ℝ) / 2 ^ (128 * c.κ))) := by
  have hi := hP.i_range.1
  obtain ⟨-, hlow⟩ := low_iff B c hc (Lemma8_17.roundData_isValid hP s.cand (TreeRules.side s))
  unfold roundL
  simp only [last_seq c hi]
  simp only [stCode, sideList_eq]
  rw [← code_round c s]
  refine Prod.ext ?_ (Prod.ext ?_ (newBit_eq c s a))
  · exact newCand_eq c (S := roundData c.graph P i s.cand (TreeRules.side s)) hlow
  · refine (ofFn_eq_range_map _ _ fun v => ?_).symm
    have h1 := partnerL_eq B c hc h0 hP s a v hlow
    rw [rowsOf] at h1
    rw [h1, getD_ofFn]
    rfl

end TreeProgram

end MinCostFlowRandomizedNearLinear
