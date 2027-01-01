module

public import MinCostFlowRandomizedNearLinear.Program.Section6.EntryList

/-!
# Lemma 5.6(b): the time for the list of the entries of `A`

Every node of a column tree gives at most three entries. The sign of the entry at a leaf is found by a search
in the row of `M`, which has at most `L` entries.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

/-- The data for the entries of `A`. -/
structure EntryIn where
  /-- The parameter `h`. -/
  h : ℕ
  /-- The exponent of `H`. -/
  lh : ℕ
  /-- The parameter `L`. -/
  L : ℕ
  /-- The number of rows. -/
  R : ℕ
  /-- The number of columns. -/
  C : ℕ
  /-- The nodes of the column trees. -/
  nodes : List TreeNode
  /-- The matrix. -/
  rows : SparseRows

/-- How a node is stored. -/
def nodeL : Layout TreeNode :=
  Layout.nat.prod (Layout.nat.option.prod (Layout.nat.option.prod .nat))

/-- How the data are stored. -/
def entryL : Layout EntryIn :=
  (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod
    (nodeL.list.prod SparseRows.layout)))))).comap fun q =>
      (q.h, q.lh, q.L, q.R, q.C, q.nodes, q.rows)

/-- What the program assumes. -/
structure EntryOk (q : EntryIn) : Prop where
  h_pos : 1 ≤ q.h
  lh_le : q.lh ≤ q.h
  R_le : q.R ≤ 2 ^ (4 * q.h)
  C_le : q.C ≤ 2 ^ (4 * q.h)
  K_le : q.nodes.length ≤ 2 ^ (4 * q.h)
  row_le : ∀ row ∈ q.rows, row.length ≤ q.L

section Parts

variable {Y : Type*} {B : Layout Y} {dom : EntryIn × Y → Prop} {t : EntryIn × Y → ℕ}

theorem parts : Computes (entryL.prod B) (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod (Layout.nat.prod
    (Layout.nat.prod (nodeL.list.prod SparseRows.layout)))))) (fun p => (p.1.h, p.1.lh, p.1.L, p.1.R, p.1.C,
      p.1.nodes, p.1.rows)) dom (fun p => p.1.h) t :=
  zero' (Computes.rewire _ (Fin.castAdd B.words) fun _ _ _ _ h => h.1)

variable (hd : ∀ p, dom p → EntryOk p.1)
include hd

omit hd in
theorem h_pe : PE (entryL.prod B) (fun p => p.1.h) dom fun p => p.1.h :=
  .of_le (fst' parts) fun _ _ => le_rfl

theorem lh_pe : PE (entryL.prod B) (fun p => p.1.lh) dom fun p => p.1.h :=
  .of_le (fst' (snd' parts)) fun p hp => (hd p hp).lh_le

theorem R_pn : PN (entryL.prod B) (fun p => p.1.R) dom fun p => p.1.h :=
  ⟨fst' (snd' (snd' (snd' parts))), 5, fun p hp => (hd p hp).R_le.trans_lt
    (Nat.pow_lt_pow_right (by norm_num) (by dsimp only; omega))⟩

theorem C_pn : PN (entryL.prod B) (fun p => p.1.C) dom fun p => p.1.h :=
  ⟨fst' (snd' (snd' (snd' (snd' parts)))), 5, fun p hp => (hd p hp).C_le.trans_lt
    (Nat.pow_lt_pow_right (by norm_num) (by dsimp only; omega))⟩

omit hd in
theorem nodes_comp' : Computes (entryL.prod B) nodeL.list (fun p => p.1.nodes) dom (fun p => p.1.h) t :=
  fst' (snd' (snd' (snd' (snd' (snd' parts)))))

omit hd in
theorem rows_comp' : Computes (entryL.prod B) SparseRows.layout (fun p => p.1.rows) dom
    (fun p => p.1.h) t :=
  snd' (snd' (snd' (snd' (snd' (snd' parts)))))

theorem K_pn : PN (entryL.prod B) (fun p => p.1.nodes.length) dom fun p => p.1.h :=
  ⟨length' nodes_comp', 5, fun p hp => (hd p hp).K_le.trans_lt
    (Nat.pow_lt_pow_right (by norm_num) (by dsimp only; omega))⟩

omit hd in
/-- The exponent of a node. -/
theorem ex_pe {nd : EntryIn × Y → TreeNode} (h : Computes (entryL.prod B) nodeL nd dom (fun p => p.1.h)
    fun p => p.1.h) : PE (entryL.prod B) (fun p => ex p.1.h (nd p)) dom fun p => p.1.h :=
  .minLeft (.cut ((h_pe).cmul 64) (snd' (snd' (snd' h)))) ((h_pe).cmul 64)

omit hd in
theorem cut4 {n : EntryIn × Y → ℕ} (h : Computes (entryL.prod B) .nat n dom (fun p => p.1.h)
    fun p => p.1.h) : PN (entryL.prod B) (fun p => cutN (4 * p.1.h) (n p)) dom fun p => p.1.h :=
  .cut ((h_pe).cmul 4) h

end Parts

section Entry

variable {dom : EntryIn × ℕ × TreeNode → Prop}
  (hd : ∀ p, dom p → EntryOk p.1 ∧ p.2.1 < p.1.nodes.length)
include hd

theorem a_pn : PN (entryL.prod (Layout.nat.prod nodeL)) (fun p => p.2.1) dom fun p => p.1.h :=
  ⟨fst' (snd' id'), 5, fun p hp => ((hd p hp).2.trans_le (hd p hp).1.K_le).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by dsimp only; omega))⟩

omit hd in
theorem nd_comp {t : EntryIn × ℕ × TreeNode → ℕ} : Computes (entryL.prod (Layout.nat.prod nodeL)) nodeL
    (fun p => p.2.2) dom (fun p => p.1.h) t := snd' (snd' id')

theorem diag_comp : Computes (entryL.prod (Layout.nat.prod nodeL)) (Layout.nat.prod (Layout.nat.prod .int))
    (fun p => diagE p.1.h (p.1.R + p.1.C) p.1.nodes.length p.2) dom (fun p => p.1.h) fun p => p.1.h := by
  have hd1 := fun p hp => (hd p hp).1
  have hB := (R_pn (B := Layout.nat.prod nodeL) hd1).add (C_pn hd1)
  exact pair' (hB.add (a_pn hd)).1 (pair' ((hB.add (K_pn hd1)).add (a_pn hd)).1
    (PI.neg ((PI.ofNat (PN.pow (((h_pe).cmul 65).sub (.const 4)))).congr
      (F' := fun p : EntryIn × ℕ × TreeNode => 2 ^ (65 * p.1.h - 4)) fun p => by push_cast; rfl)).1)

theorem up_comp : Computes (entryL.prod (Layout.nat.prod nodeL)) (Layout.nat.prod (Layout.nat.prod .int))
    (fun p => upE p.1.h p.1.R (p.1.R + p.1.C) p.1.nodes p.2) dom (fun p => p.1.h) fun p => p.1.h := by
  have hd1 := fun p hp => (hd p hp).1
  have hB := (R_pn (B := Layout.nat.prod nodeL) hd1).add (C_pn hd1)
  refine match' (F := fun p : EntryIn × ℕ × TreeNode => p.2.2.2.1)
    (G := fun q : (EntryIn × ℕ × TreeNode) × ℕ => (q.1.1.R + q.1.1.C + q.1.2.1,
      q.1.1.R + q.1.1.C + q.1.1.nodes.length + cutN (4 * q.1.1.h) q.2,
      (2 ^ (65 * q.1.1.h - 4 + (q.1.1.nodes[q.2]?).elim 0 (ex q.1.1.h) - ex q.1.1.h q.1.2.2) : ℤ)))
    (fst' (snd' nd_comp)) ?_ ?_
  · have hl : ∀ q : (EntryIn × ℕ × TreeNode) × ℕ, dom q.1 ∧ q.1.2.2.2.1 = some q.2 → dom q.1 :=
      fun q h => h.1
    have hp : PE ((entryL.prod (Layout.nat.prod nodeL)).prod .nat)
        (fun q : (EntryIn × ℕ × TreeNode) × ℕ => (q.1.1.nodes[q.2]?).elim 0 (ex q.1.1.h))
        (fun q => dom q.1 ∧ q.1.2.2.2.1 = some q.2) fun q => q.1.1.h := by
      have h1 : Computes ((entryL.prod (Layout.nat.prod nodeL)).prod .nat) nodeL.option
          (fun q : (EntryIn × ℕ × TreeNode) × ℕ => q.1.1.nodes[q.2]?)
          (fun q => dom q.1 ∧ q.1.2.2.2.1 = some q.2) (fun q => q.1.1.h) fun q => q.1.1.h :=
        getElem?' (lift' (B := .nat) (tm := fun p : EntryIn × ℕ × TreeNode => p.1.h) nodes_comp' hl) (snd' id')
      refine ⟨match' (G := fun r : ((EntryIn × ℕ × TreeNode) × ℕ) × TreeNode => ex r.1.1.1.h r.2) h1 ?_
        (PE.const 0).1, 64, fun q _ => ?_⟩
      · have h2 : ∀ r : ((EntryIn × ℕ × TreeNode) × ℕ) × TreeNode,
          ((dom r.1.1 ∧ r.1.1.2.2.2.1 = some r.1.2) ∧ r.1.1.1.nodes[r.1.2]? = some r.2) → dom r.1.1 :=
          fun r h => h.1.1
        have hh : PE (((entryL.prod (Layout.nat.prod nodeL)).prod .nat).prod nodeL)
            (fun r : ((EntryIn × ℕ × TreeNode) × ℕ) × TreeNode => r.1.1.1.h)
            (fun r => (dom r.1.1 ∧ r.1.1.2.2.2.1 = some r.1.2) ∧ r.1.1.1.nodes[r.1.2]? = some r.2)
            fun r => r.1.1.1.h :=
          .of_le (lift' (lift' (h_pe).1 hl) fun r h => h.1) fun _ _ => le_rfl
        exact (PE.minLeft (.cut (hh.cmul 64) (snd' (snd' (snd' (snd' id'))))) (hh.cmul 64)).1
      · dsimp only
        cases q.1.1.nodes[q.2]? with
        | none => exact Nat.zero_le _
        | some nd =>
          exact (min_le_right _ _).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have hhe : PE ((entryL.prod (Layout.nat.prod nodeL)).prod .nat)
        (fun q : (EntryIn × ℕ × TreeNode) × ℕ => q.1.1.h)
        (fun q => dom q.1 ∧ q.1.2.2.2.1 = some q.2) fun q => q.1.1.h :=
      .of_le (lift' (h_pe).1 hl) fun _ _ => le_rfl
    have hexe : PE ((entryL.prod (Layout.nat.prod nodeL)).prod .nat)
        (fun q : (EntryIn × ℕ × TreeNode) × ℕ => ex q.1.1.h q.1.2.2)
        (fun q => dom q.1 ∧ q.1.2.2.2.1 = some q.2) fun q => q.1.1.h :=
      ⟨lift' (ex_pe nd_comp).1 hl, 64, fun q _ =>
        (min_le_right _ _).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
    exact pair' ((hB.add (a_pn hd)).lift hl).1 (pair' (((hB.add (K_pn hd1)).lift hl).add
      (.cut (hhe.cmul 4) (snd' id'))).1 ((PI.ofNat (PN.pow ((((hhe.cmul 65).sub (.const 4)).add hp).sub
        hexe))).congr (F' := fun q : (EntryIn × ℕ × TreeNode) × ℕ =>
          2 ^ (65 * q.1.1.h - 4 + (q.1.1.nodes[q.2]?).elim 0 (ex q.1.1.h) - ex q.1.1.h q.1.2.2))
          fun p => by push_cast; rfl).1)
  · exact pair' (hB.add (a_pn hd)).1 (pair' ((R_pn hd1).add (cut4 (fst' nd_comp))).1
      ((PI.ofNat (PN.pow (((h_pe).cmul 65).sub (ex_pe nd_comp)))).congr
        (F' := fun p : EntryIn × ℕ × TreeNode => 2 ^ (65 * p.1.h - ex p.1.h p.2.2))
        fun p => by push_cast; rfl).1)

omit hd in
/-- The search for the sign. -/
theorem isNeg_comp {Z : Type*} {A : Layout Z} {domZ : Z → Prop} {q : Z → EntryIn} {i j : Z → ℕ}
    (hq : ∀ z, domZ z → EntryOk (q z)) (hr : ∀ {t}, Computes A SparseRows.layout (fun z => (q z).rows) domZ
      (fun z => (q z).h) t) (hh : PE A (fun z => (q z).h) domZ fun z => (q z).h)
    (hi : ∀ {t}, Computes A .nat i domZ (fun z => (q z).h) t) (hj : PN A j domZ fun z => (q z).h) :
    Computes A .bool (fun z => isNegAt (q z).h (q z).rows (i z) (j z)) domZ (fun z => (q z).h)
      fun z => ((q z).L + 1) * (q z).h := by
  have h0 : ∀ z, (q z).h ≤ ((q z).L + 1) * (q z).h := fun z => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h1 : Computes A (Layout.nat.prod (Layout.bool.prod .nat)).list
      (fun z => ((q z).rows[i z]?).getD []) domZ (fun z => (q z).h) fun z => ((q z).L + 1) * (q z).h :=
    congr' (match' (G := fun p : Z × List (ℕ × Bool × ℕ) => p.2) (getElem?' (B :=
      (Layout.nat.prod (Layout.bool.prod .nat)).list) hr hi) (snd' id') nil') fun z _ => by
        cases (q z).rows[i z]? <;> rfl
  have hlen : ∀ z, domZ z → (((q z).rows[i z]?).getD []).length ≤ (q z).L := by
    intro z hz
    cases h2 : (q z).rows[i z]? with
    | none => exact Nat.zero_le _
    | some row => exact (hq z hz).row_le row (List.mem_of_getElem? h2)
  refine foldl' (Lσ := .bool) (f := fun z b a => if b then true else negTest (q z).h (j z) a)
    (fun _ _ _ => True) (t := fun z _ => (q z).h) h1 (PB.const false |> fun h => slow' h 1 fun z _ => by
      have := h0 z; omega) ?_ (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) 2 fun z hz => ?_
  · have hl : ∀ p : Z × Bool × ℕ × Bool × ℕ, (domZ p.1 ∧ ∃ l₁ l₂, ((q p.1).rows[i p.1]?).getD [] =
      l₁ ++ p.2.2 :: l₂ ∧ True) → domZ p.1 := fun p h => h.1
    have hhe : PE (A.prod (Layout.bool.prod (Layout.nat.prod (Layout.bool.prod .nat))))
        (fun p : Z × Bool × ℕ × Bool × ℕ => (q p.1).h) (fun p => domZ p.1 ∧ ∃ l₁ l₂,
          ((q p.1).rows[i p.1]?).getD [] = l₁ ++ p.2.2 :: l₂ ∧ True) fun p => (q p.1).h :=
      .of_le (lift' hh.1 hl) fun _ _ => le_rfl
    have ha : PN (A.prod (Layout.bool.prod (Layout.nat.prod (Layout.bool.prod .nat))))
        (fun p : Z × Bool × ℕ × Bool × ℕ => cutN (4 * (q p.1).h) p.2.2.1) _ fun p => (q p.1).h :=
      .cut (hhe.cmul 4) (fst' (snd' (snd' id')))
    exact PB.ite₀ (fst' (snd' id')) (PB.const true) (PB.and (PB.le ha (hj.lift hl))
      (PB.and (PB.le (hj.lift hl) ha) (fst' (snd' (snd' (snd' id'))))))
  · simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    have h2 := Nat.mul_le_mul_right ((q z).h + 1) (hlen z hz)
    have h3 := Nat.mul_le_mul_left ((q z).L) (Nat.add_le_add_left (hq z hz).h_pos (q z).h)
    refine h2.trans (h3.trans ?_)
    rw [show (q z).L * ((q z).h + (q z).h) = 2 * ((q z).L * (q z).h) by ring]
    exact Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.add_assoc]; omega)

theorem leaf_comp : Computes (entryL.prod (Layout.nat.prod nodeL))
    (Layout.nat.prod (Layout.nat.prod .int)).option
    (fun p => leafE p.1.h p.1.lh (p.1.R + p.1.C) p.1.nodes.length p.1.rows p.2) dom (fun p => p.1.h)
      fun p => (p.1.L + 1) * p.1.h := by
  have hd1 := fun p hp => (hd p hp).1
  have hB := (R_pn (B := Layout.nat.prod nodeL) hd1).add (C_pn hd1)
  have h0 : ∀ z : EntryIn, z.h ≤ 1 * ((z.L + 1) * z.h + 1) := fun z => by
    have := Nat.le_mul_of_pos_left z.h (Nat.succ_pos z.L)
    rw [Nat.succ_eq_add_one] at this
    omega
  refine match' (F := fun p : EntryIn × ℕ × TreeNode => p.2.2.2.2.1)
    (G := fun q : (EntryIn × ℕ × TreeNode) × ℕ => some (cutN (4 * q.1.1.h) q.2,
      q.1.1.R + q.1.1.C + q.1.1.nodes.length + q.1.2.1,
      if isNegAt q.1.1.h q.1.1.rows q.2 (cutN (4 * q.1.1.h) q.1.2.2.1) then
        (-2 ^ (65 * q.1.1.h - 4 - q.1.1.lh) : ℤ) else 2 ^ (65 * q.1.1.h - 4 - q.1.1.lh)))
    (fst' (snd' (snd' nd_comp))) (some' ?_) none'
  have hl : ∀ q : (EntryIn × ℕ × TreeNode) × ℕ, dom q.1 ∧ q.1.2.2.2.2.1 = some q.2 → dom q.1 :=
    fun q h => h.1
  have hhe : PE ((entryL.prod (Layout.nat.prod nodeL)).prod .nat)
      (fun q : (EntryIn × ℕ × TreeNode) × ℕ => q.1.1.h)
      (fun q => dom q.1 ∧ q.1.2.2.2.2.1 = some q.2) fun q => q.1.1.h :=
    .of_le (lift' (h_pe).1 hl) fun _ _ => le_rfl
  have hle : PE ((entryL.prod (Layout.nat.prod nodeL)).prod .nat)
      (fun q : (EntryIn × ℕ × TreeNode) × ℕ => q.1.1.lh)
      (fun q => dom q.1 ∧ q.1.2.2.2.2.1 = some q.2) fun q => q.1.1.h :=
    .of_le (lift' (lh_pe hd1).1 hl) fun q hq => (hd _ hq.1).1.lh_le
  have hv : PI ((entryL.prod (Layout.nat.prod nodeL)).prod .nat)
      (fun q : (EntryIn × ℕ × TreeNode) × ℕ => 2 ^ (65 * q.1.1.h - 4 - q.1.1.lh))
      (fun q => dom q.1 ∧ q.1.2.2.2.2.1 = some q.2) fun q => q.1.1.h :=
    (PI.ofNat (PN.pow (((hhe.cmul 65).sub (.const 4)).sub hle))).congr fun p => by push_cast; rfl
  have hs := isNeg_comp (A := (entryL.prod (Layout.nat.prod nodeL)).prod .nat)
    (domZ := fun q : (EntryIn × ℕ × TreeNode) × ℕ => dom q.1 ∧ q.1.2.2.2.2.1 = some q.2)
    (q := fun q => q.1.1) (i := fun q => q.2) (j := fun q => cutN (4 * q.1.1.h) q.1.2.2.1)
    (fun q hq => hd1 _ hq.1) (zero' (lift' (B := .nat) (tm := fun _ => 0) rows_comp' hl)) hhe (snd' id')
    ((cut4 (fst' nd_comp)).lift hl)
  exact pair' (slow' (PN.cut (hhe.cmul 4) (snd' id')).1 1 fun q _ => h0 _)
    (pair' (slow' (((hB.add (K_pn hd1)).add (a_pn hd)).lift hl).1 1 fun q _ => h0 _)
      (ite' hs (slow' ((PI.neg hv).sub_dom fun _ h => h.1).1 1 fun q _ => h0 _)
        (slow' (hv.sub_dom fun _ h => h.1).1 1 fun q _ => h0 _)))

end Entry

/-- The time for the entries of `A`. -/
theorem entryList_comp : Computes entryL (Layout.nat.prod (Layout.nat.prod .int)).list
    (fun q => entryList q.h q.lh q.R q.C q.nodes q.rows) EntryOk (fun q => q.h)
    fun q => q.nodes.length * ((q.L + 1) * q.h) := by
  have hrep : ∀ (n b c : ℕ), 1 ≤ c → b ≤ c → n * (b + 1) ≤ 2 * (n * c + 1) := fun n b c h1 h2 => by
    calc n * (b + 1) ≤ n * (2 * c) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (n * c) := by ring
      _ ≤ _ := by omega
  have hpos : ∀ q, EntryOk q → 1 ≤ (q.L + 1) * q.h ∧ q.h ≤ (q.L + 1) * q.h := fun q hq =>
    ⟨Nat.mul_pos (Nat.succ_pos _) hq.h_pos, Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩
  have hn : ∀ {t : EntryIn → ℕ}, Computes entryL nodeL.list EntryIn.nodes EntryOk (fun q => q.h) t := by
    intro t
    exact fst' (F := fun q : EntryIn => (q.nodes, q.rows)) (snd' (F := fun q : EntryIn =>
      (q.C, q.nodes, q.rows)) (snd' (F := fun q : EntryIn => (q.R, q.C, q.nodes, q.rows))
      (snd' (F := fun q : EntryIn => (q.L, q.R, q.C, q.nodes, q.rows))
      (snd' (F := fun q : EntryIn => (q.lh, q.L, q.R, q.C, q.nodes, q.rows))
      (snd' (F := fun q : EntryIn => (q.h, q.lh, q.L, q.R, q.C, q.nodes, q.rows))
        (zero' (Computes.rewire _ id fun _ _ _ _ h => h)))))))
  have htab : Computes entryL (Layout.nat.prod nodeL).list (fun q => table q.nodes) EntryOk (fun q => q.h)
      fun q => q.nodes.length * ((q.L + 1) * q.h) := by
    refine map' (B := .nat) (l := fun q : EntryIn => List.range q.nodes.length)
      (f := fun q a => (a, (q.nodes[a]?).getD (0, none, none, 0))) (t := fun q _ => 0)
      (comp' (Computes.range fun _ => 0) (length' hn) 1 fun q hq => ⟨trivial, Nat.zero_le _, by
        have := Nat.le_mul_of_pos_right q.nodes.length (hpos q hq).1
        omega⟩) ?_ 2 fun q hq => ?_
    · have h1 : Computes (entryL.prod .nat) nodeL.list (fun p : EntryIn × ℕ => p.1.nodes)
          (fun p => EntryOk p.1 ∧ p.2 ∈ List.range p.1.nodes.length) (fun p => p.1.h) fun _ => 0 :=
        lift' (tm := fun _ => 0) hn fun p h => h.1
      refine pair' (snd' id') (getD' _ (getElem?' h1 (snd' id')) fun p hp => ?_)
      simpa using List.mem_range.1 hp.2
    · simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
      exact hrep _ _ _ (hpos q hq).1 (Nat.zero_le _)
  have hd : ∀ p : EntryIn × ℕ × TreeNode, EntryOk p.1 ∧ p.2 ∈ table p.1.nodes →
      EntryOk p.1 ∧ p.2.1 < p.1.nodes.length := by
    rintro ⟨q, t⟩ ⟨h1, h2⟩
    obtain ⟨a, ha, h3⟩ := List.mem_map.1 h2
    dsimp only at h3 ha ⊢
    rw [← h3]
    exact ⟨h1, List.mem_range.1 ha⟩
  have hlen : ∀ q : EntryIn, (table q.nodes).length = q.nodes.length := fun q => by simp [table]
  have h1 := map' (f := fun (q : EntryIn) t => diagE q.h (q.R + q.C) q.nodes.length t) (t := fun q _ => q.h)
    htab (diag_comp hd) 2 fun q hq => by
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen]
      exact hrep _ _ _ (hpos q hq).1 (hpos q hq).2
  have h2 := map' (f := fun (q : EntryIn) t => upE q.h q.R (q.R + q.C) q.nodes t) (t := fun q _ => q.h)
    htab (up_comp hd) 2 fun q hq => by
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen]
      exact hrep _ _ _ (hpos q hq).1 (hpos q hq).2
  have h3 : Computes entryL (Layout.nat.prod (Layout.nat.prod .int)).list (fun q => (table q.nodes).filterMap
      (leafE q.h q.lh (q.R + q.C) q.nodes.length q.rows)) EntryOk (fun q => q.h)
      fun q => q.nodes.length * ((q.L + 1) * q.h) :=
    comp' (F := fun q => (q, table q.nodes)) (Computes.filterMap (leaf_comp hd) (fun p => p.1.h)
      fun _ _ _ _ => le_rfl) (pair' id' htab) 2 fun q hq => ⟨fun y hy => ⟨hq, hy⟩, by dsimp only; omega, by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen]
        exact hrep _ _ _ (hpos q hq).1 le_rfl⟩
  have hle : ∀ q, EntryOk q → q.nodes.length ≤ q.nodes.length * ((q.L + 1) * q.h) := fun q hq =>
    Nat.le_mul_of_pos_right _ (hpos q hq).1
  have h4 := comp' (F := fun q : EntryIn => ((table q.nodes).map fun t => upE q.h q.R (q.R + q.C) q.nodes t,
    (table q.nodes).filterMap (leafE q.h q.lh (q.R + q.C) q.nodes.length q.rows)))
    (Computes.append _ fun _ => 0) (pair' h2 h3) 2 fun q hq => ⟨trivial, Nat.zero_le _, by
      have h5 := (table q.nodes).length_filterMap_le (leafE q.h q.lh (q.R + q.C) q.nodes.length q.rows)
      have h6 := hle q hq
      rw [hlen] at h5
      dsimp only
      rw [List.length_map, hlen]
      omega⟩
  exact comp' (F := fun q : EntryIn => ((table q.nodes).map fun t => diagE q.h (q.R + q.C) q.nodes.length t,
    ((table q.nodes).map fun t => upE q.h q.R (q.R + q.C) q.nodes t) ++
    (table q.nodes).filterMap (leafE q.h q.lh (q.R + q.C) q.nodes.length q.rows)))
    (Computes.append _ fun _ => 0) (pair' h1 h4) 3 fun q hq => ⟨trivial, Nat.zero_le _, by
      have h5 := (table q.nodes).length_filterMap_le (leafE q.h q.lh (q.R + q.C) q.nodes.length q.rows)
      have h6 := hle q hq
      rw [hlen] at h5
      dsimp only
      rw [List.length_append, List.length_map, List.length_map, hlen]
      omega⟩

end CalcProgram

end MinCostFlowRandomizedNearLinear
