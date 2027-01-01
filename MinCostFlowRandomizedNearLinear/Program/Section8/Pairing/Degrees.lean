module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Rows

/-!
# The degrees and the unit

The degrees `d(v)` and the unit of the amounts, for the diagonal of the matrix in Lemma 8.15.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

variable {X : Type*}

/-! ## The degrees -/

namespace Raw

variable (R : Raw)

/-- The block of `v` in the last partition. -/
def blk (v : ℕ) : ℕ := (R.parts.getD (R.parts.length - 1) []).getD v 0

/-- One end of the edge `e`. -/
def src (e : ℕ) : ℕ := (R.edges.getD e (0, 0)).1

/-- The other end of the edge `e`. -/
def tgt (e : ℕ) : ℕ := (R.edges.getD e (0, 0)).2

end Raw

/-- The degrees of the vertices. -/
abbrev DegMap := ℕ × (ℕ → ℕ)

/-- How the degrees are stored. -/
noncomputable def degsL : Layout DegMap := mapL .nat 0

/-- Add the weight of the edge `e` at its two ends, if they lie in different blocks. -/
def addDeg (R : Raw) (d : DegMap) (e : ℕ) : DegMap :=
  if decide (R.blk (R.src e) = R.blk (R.tgt e)) then d
  else (d.1, Function.update (Function.update d.2 (R.src e) (d.2 (R.src e) + R.w.getD e 0))
    (R.tgt e) (d.2 (R.tgt e) + R.w.getD e 0))

/-- What the edge `e` adds to the degree of `v`. -/
def degPart (R : Raw) (v e : ℕ) : ℕ :=
  if R.blk (R.src e) = R.blk (R.tgt e) then 0
  else if R.src e = v ∨ R.tgt e = v then R.w.getD e 0 else 0

/-- The degrees. -/
def degs (R : Raw) : DegMap :=
  (List.range R.edges.length).foldl (fun d e => addDeg R d e) (R.κ, fun _ => 0)

theorem degPart_le (R : Raw) (v e : ℕ) : degPart R v e ≤ R.w.getD e 0 := by
  unfold degPart; split_ifs <;> omega

theorem map_getD_range {l : List ℕ} {m : ℕ} (h : l.length = m) :
    (List.range m).map (fun e => l.getD e 0) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [h2]

theorem Good.sum_w_le {R : Raw} (h : Good R) {d r : List ℕ} {e : ℕ}
    (hl : List.range R.edges.length = d ++ e :: r) (v : ℕ) :
    (d.map (degPart R v)).sum + R.w.getD e 0 ≤ 2 ^ R.κ := by
  have h1 := h.w_sum
  rw [← map_getD_range h.w_length, hl, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h1
  have h2 : (d.map (degPart R v)).sum ≤ (d.map fun e => R.w.getD e 0).sum :=
    List.sum_le_sum fun e _ => degPart_le R v e
  omega

theorem Good.edge_ends {R : Raw} (h : Good R) {e : ℕ} (he : e < R.edges.length) :
    R.src e < R.n ∧ R.tgt e < R.n ∧ R.src e ≠ R.tgt e := h.edges_ok _ (getD_mem he (0, 0))

theorem Good.n_le {R : Raw} (h : Good R) : R.n ≤ 2 ^ R.κ := by have := h.size_le; omega

/-- The program for the degrees. -/
theorem degs_log : Computes rawL degsL degs Good Raw.κ Raw.time ∧
    ∀ R, Good R → (degs R).1 = R.κ ∧
      ∀ v, (degs R).2 v = ((List.range R.edges.length).map (degPart R v)).sum := by
  have ht := fun (R : Raw) (_ : Good R) => R.κ_time
  have hσ : ∀ R : Raw, R.edges.length ≤ 1 * R.σ := fun R => by unfold Raw.σ; omega
  have h := computes_fold (A := rawL) (S := degsL) (B := .nat) (dom := Good) (size := Raw.κ)
    (t := Raw.time) (l := fun R => List.range R.edges.length) (s₀ := fun R => (R.κ, fun _ => 0))
    (f := fun z => addDeg z.1 z.2.1 z.2.2)
    (dom' := fun z => Good z.1 ∧ z.2.2 < z.1.edges.length ∧ z.2.1.1 = z.1.κ ∧
      ∀ v, z.2.1.2 v + z.1.w.getD z.2.2 0 ≤ 2 ^ z.1.κ)
    (fun R d D => D.1 = R.κ ∧ ∀ v, D.2 v = (d.map (degPart R v)).sum) ?_ (toT (mapEmpty _) ht)
    (rangeT 1 (toT (lengthL (rEdges self)) ht) fun R _ => R.time_of_le' (hσ R))
    (fun R _ => ⟨rfl, fun _ => rfl⟩) ?_
  · refine ⟨h.1.weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun R _ => ?_, h.2⟩
    have := R.time_of_le (hσ R)
    rw [List.length_range]; omega
  · let L := rawL.prod (degsL.prod .nat)
    let D : Raw × DegMap × ℕ → Prop := fun z => Good z.1 ∧ z.2.2 < z.1.edges.length ∧ z.2.1.1 = z.1.κ ∧
      ∀ v, z.2.1.2 v + z.1.w.getD z.2.2 0 ≤ 2 ^ z.1.κ
    have hR : TreeLog L rawL (fun z => z.1) D (fun z => z.1.κ) := fst self
    have hd : TreeLog L degsL (fun z => z.2.1) D (fun z => z.1.κ) := fst (snd self)
    have he : TreeLog L .nat (fun z => z.2.2) D (fun z => z.1.κ) := snd (snd self)
    have hedge := get (0, 0) (rEdges hR) he fun z hz => hz.2.1
    have hs : TreeLog L .nat (fun z => z.1.src z.2.2) D (fun z => z.1.κ) := fst hedge
    have ht : TreeLog L .nat (fun z => z.1.tgt z.2.2) D (fun z => z.1.κ) := snd hedge
    have hw := get 0 (rw' hR) he fun z hz => by rw [hz.1.w_length]; exact hz.2.1
    have hpos : ∀ z, D z → z.1.parts.length - 1 < z.1.parts.length := fun z hz => by
      have := List.length_pos_iff.2 hz.1.parts_ne; omega
    have hP := get [] (rParts hR) (sub 1 (lengthL (rParts hR)) (const 1) (fun z hz => ?_) fun z _ => ?_) hpos
    · have hb : ∀ {k : Raw × DegMap × ℕ → ℕ}, TreeLog L .nat k D (fun z => z.1.κ) →
          (∀ z, D z → k z < z.1.n) → TreeLog L .nat (fun z => z.1.blk (k z)) D (fun z => z.1.κ) :=
        fun hk hlt => get 0 hP hk fun z hz => by
          rw [hz.1.part_length _ (getD_mem (hpos z hz) [])]; exact hlt z hz
      have hends := fun z (hz : D z) => hz.1.edge_ends hz.2.1
      have h1 := hb hs fun z hz => (hends z hz).1
      have h2 := hb ht fun z hz => (hends z hz).2.1
      have h0 : ∀ dom, TreeLog ((treeL .nat).prod .nat) .nat (fun _ => 0) dom fun x => keyBits x.1 :=
        fun _ => const 0
      have hsm : ∀ {a s : ℕ}, a ≤ 2 ^ s → Small 1 s a := fun h => small_nat le_rfl
        (h.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
      have g1 := add 1 (mapGet hd hs h0 fun z hz => hz.2.2.1) hw
        (fun z hz => hsm (by have := hz.2.2.2 (z.1.src z.2.2); omega))
        fun z hz => hsm (by have := hz.2.2.2 (z.1.src z.2.2); omega)
      have g2 := add 1 (mapGet hd ht h0 fun z hz => hz.2.2.1) hw
        (fun z hz => hsm (by have := hz.2.2.2 (z.1.tgt z.2.2); omega))
        fun z hz => hsm (by have := hz.2.2.2 (z.1.tgt z.2.2); omega)
      have p1 := mapPut hd hs g1 (fun z hz => hz.2.2.1) fun z hz => (hends z hz).1.trans_le hz.1.n_le
      have p2 := mapPut p1 ht g2 (fun z hz => hz.2.2.1) fun z hz => (hends z hz).2.1.trans_le hz.1.n_le
      exact ite (eq h1 h2) (hd.mono (fun _ h => h.1) fun _ _ => rfl) (p2.mono (fun _ h => h.1) fun _ _ => rfl)
    · exact small_nat le_rfl (hz.1.parts_le.trans_lt
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
    · exact small_nat le_rfl (Nat.one_lt_two_pow (by omega))
  · rintro R hR d e r D hl ⟨h1, h2⟩
    have he : e < R.edges.length := List.mem_range.1 (by rw [hl]; simp)
    refine ⟨⟨hR, he, h1, fun v => ?_⟩, ?_, fun v => ?_⟩
    · dsimp only; rw [h2]; exact hR.sum_w_le hl v
    · dsimp only; unfold addDeg; split_ifs <;> exact h1
    · obtain ⟨-, -, hne⟩ := hR.edge_ends he
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← h2]
      dsimp only
      unfold addDeg degPart
      by_cases hc : R.blk (R.src e) = R.blk (R.tgt e)
      · simp [hc]
      · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
        by_cases hv : v = R.tgt e
        · subst hv; simp
        · rw [Function.update_of_ne hv]
          by_cases hv' : v = R.src e
          · subst hv'; simp
          · rw [Function.update_of_ne hv']; simp [Ne.symm hv, Ne.symm hv']

end PairProgram

end MinCostFlowRandomizedNearLinear
