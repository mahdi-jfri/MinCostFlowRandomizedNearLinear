module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeGraph

/-!
# Helpers for Lemma 8.29: the choices of the implementation

`Subroutines` holds what Lemmas 8.7 and 8.15 give: a program for one split and a program for the pairing, with
their properties. `rules` makes the choices `TreeRules` out of them. The split of `S` is a function of the
partitions `𝒫_1, …, 𝒫_i` only, so other values of `S.P` do not matter.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## Only the partitions `𝒫_1, …, 𝒫_i` matter -/

section Congr

variable {V E : Type*} [Fintype V] [Fintype E] {H : CutGraph V E} {P P' : ℕ → Setoid V} {i : ℕ}

theorem group_congr (h : ∀ j, 1 ≤ j → j ≤ i → P j = P' j) {j : ℕ} (hj : 1 ≤ j) (v : V) :
    group P i j v = group P' i j v := by
  classical
  ext u
  simp only [group, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun l => ?_
  constructor
  · intro h' h1 h2
    rw [← h l (hj.trans h1) h2]
    exact h' h1 h2
  · intro h' h1 h2
    rw [h l (hj.trans h1) h2]
    exact h' h1 h2

theorem nodes_congr (h : ∀ j, 1 ≤ j → j ≤ i → P j = P' j) (cand : Setoid V) (τ : ℕ) (νL νR : V → ℕ) :
    (SplitData.mk P i cand τ νL νR).nodes = (SplitData.mk P' i cand τ νL νR).nodes := by
  classical
  unfold SplitData.nodes
  refine Finset.biUnion_congr rfl fun j hj => ?_
  refine Finset.image_congr fun v _ => ?_
  dsimp only
  rw [group_congr h (Finset.mem_Icc.mp hj).1]

theorem isSplit_congr (h : ∀ j, 1 ≤ j → j ≤ i → P j = P' j) {cand : Setoid V} {τ : ℕ} {νL νR : V → ℕ}
    {f : SplitFlow V E} (hf : (SplitData.mk P i cand τ νL νR).IsSplit H f) :
    (SplitData.mk P' i cand τ νL νR).IsSplit H f := by
  have hn := nodes_congr h cand τ νL νR
  have hp : (SplitData.mk P i cand τ νL νR).IsParent = (SplitData.mk P' i cand τ νL νR).IsParent := by
    funext C C'
    simp only [SplitData.IsParent, hn]
  have hl : (SplitData.mk P i cand τ νL νR).linkCap H = (SplitData.mk P' i cand τ νL νR).linkCap H := by
    funext C
    unfold SplitData.linkCap
    by_cases hC : ∃ C', (SplitData.mk P' i cand τ νL νR).IsParent C' C
    · have hC' := hC
      rw [← hp] at hC'
      rw [ite_eq_left hC, ite_eq_left hC']
      rfl
    · have hC' := hC
      rw [← hp] at hC'
      rw [ite_eq_right hC, ite_eq_right hC']
  have ho : (SplitData.mk P i cand τ νL νR).netOutflow H f =
      (SplitData.mk P' i cand τ νL νR).netOutflow H f := by
    funext C
    unfold SplitData.netOutflow
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C'
    simp only [Finset.mem_filter, hn, hp]
  exact ⟨fun C hC => ho ▸ hf.conserve C (hn ▸ hC), hf.edge_le, fun C => hl ▸ hf.link_le C, hf.spoke_le,
    hf.left_ge, hf.right_ge, hf.edge_ge, fun C C' hC => hl ▸ hf.link_ge C C' (hp ▸ hC), hf.grid⟩

theorem isPairing_congr (hi : 1 ≤ i) (h : ∀ j, 1 ≤ j → j ≤ i → P j = P' j) {cand : Setoid V}
    {isLeft : V → Bool} {f : SplitFlow V E} {J : V → V → ℝ} (hJ : IsPairing H P i cand isLeft f J) :
    IsPairing H P' i cand isLeft f J := by
  have hPi := h i hi le_rfl
  have hz : ∀ z, atVertices P i z = atVertices P' i z := fun z => by
    funext v
    rw [atVertices, atVertices, group_congr h le_rfl]
  have hg : ∀ j, 1 ≤ j → groupsAt P i j = groupsAt P' i j := fun j hj => by
    classical
    unfold groupsAt
    exact Finset.image_congr fun v _ => group_congr h hj v
  have hF : ∀ z, forestVariation H P i z = forestVariation H P' i z := fun z => by
    classical
    unfold forestVariation
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hg j (Finset.mem_Ico.mp hj).1]
    refine Finset.sum_congr rfl fun C _ => ?_
    have h1 : (Finset.univ.filter fun v' => ∃ v ∈ C, v' ∈ group P i (j + 1) v) =
        Finset.univ.filter fun v' => ∃ v ∈ C, v' ∈ group P' i (j + 1) v := by
      refine Finset.filter_congr fun v' _ => exists_congr fun v => ?_
      rw [group_congr h (Nat.le_add_left 1 j)]
    congr 5
  refine ⟨hJ.symm, hJ.nonneg, hPi ▸ hJ.support, hJ.same_child, hPi ▸ hJ.row_sum, ?_, fun z => ?_, hJ.grid⟩
  · intro v hv
    rw [← hPi] at hv ⊢
    exact hJ.marked_sum v hv
  · have := hJ.cost z
    unfold priceSize at this ⊢
    rw [← hz, ← hF]
    exact this

end Congr

/-! ## Sequences as lists -/

/-- The partitions `𝒫_1, 𝒫_2, …` in a list. Outside the list the partition consists of single vertices. -/
def partAt {n : ℕ} (l : List (Setoid (Fin n))) (j : ℕ) : Setoid (Fin n) := l.getD (j - 1) ⊥

/-- The list `𝒫_1, …, 𝒫_i`. -/
def seq {n : ℕ} (P : ℕ → Setoid (Fin n)) (i : ℕ) : List (Setoid (Fin n)) :=
  (List.range i).map fun j => P (j + 1)

theorem length_seq {n : ℕ} (P : ℕ → Setoid (Fin n)) (i : ℕ) : (seq P i).length = i := by simp [seq]

theorem partAt_seq {n : ℕ} (P : ℕ → Setoid (Fin n)) {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
    partAt (seq P i) j = P j := by
  rw [partAt, seq, getD_range_map _ _ (by omega), Nat.sub_add_cancel hj]

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (v : Fin n) :
    (List.ofFn f).getD v d = f v := by
  simp [List.getD_eq_getElem?_getD]

/-! ## The two programs -/

/-- The stored input of a split. -/
abbrev SplitIn : Type := Ctx × List (List ℕ) × List ℕ × ℕ × List ℕ × List ℕ

/-- How the input of a split is stored. -/
def splitLayout : Layout SplitIn :=
  Ctx.layout.prod (Layout.nat.list.list.prod (Layout.nat.list.prod (Layout.nat.prod
    (Layout.nat.list.prod Layout.nat.list))))

/-- The time of a split. -/
def budget (c : Ctx) : ℕ := (c.n + c.e) * c.κ ^ 3 * c.graph.Q₀

/-- The data of Definition 8.6 for lists. -/
def dataOf {n : ℕ} (l : List (Setoid (Fin n))) (cand : Setoid (Fin n)) (τ : ℕ) (νL νR : List ℕ) :
    SplitData (Fin n) where
  P := partAt l
  i := l.length
  cand := cand
  τ := τ
  νL v := νL.getD v 0
  νR v := νR.getD v 0

/-- The inputs on which the program for a split works. -/
def SplitDom (x : SplitIn) : Prop :=
  x.1.Ok ∧ ∃ (l : List (Setoid (Fin x.1.n))) (cand : Setoid (Fin x.1.n)), x.2.1 = l.map labels ∧
    x.2.2.1 = labels cand ∧ (dataOf l cand x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).IsValid x.1.graph ∧
    x.2.2.2.2.1.length = x.1.n ∧ x.2.2.2.2.2.length = x.1.n

/-- Entry `J_{vv'}` of a stored matrix, in units of `2^(-64 κ) / (2 R)`. -/
noncomputable def entry (c : Ctx) (rows : List (List (ℕ × ℕ))) (v v' : Fin c.n) : ℝ :=
  (((rows.getD v []).filter fun a => a.1 = (v' : ℕ)).map fun a => (a.2 : ℝ)).sum *
    (2 ^ (64 * c.κ) * (2 * c.graph.R) : ℝ)⁻¹

/-- The programs of Lemmas 8.7 and 8.15 with their properties. `Out` is the type of stored flows. -/
structure Subroutines (Out : Type) where
  /-- How a flow is stored. -/
  outLayout : Layout Out
  /-- The flow of a split. -/
  split : SplitIn → Out
  /-- The low vertices of a stored flow. -/
  low : Out → List Bool
  /-- The matrix of a round. -/
  pair : Ctx × List (List ℕ) × List ℕ × List Bool × Out → List (List (ℕ × ℕ))
  /-- What it means that a flow is stored. -/
  Stores : (c : Ctx) → SplitData (Fin c.n) → SplitFlow (Fin c.n) (Fin c.e) → Out → Prop
  /-- The constant in the number of entries of the matrix. -/
  C : ℕ
  /-- The low vertices. -/
  low_spec : ∀ c S f out, Stores c S f out → c.n ≤ (low out).length ∧
    ∀ v : Fin c.n, f.low {v} ↔ (low out).getD v false = true
  /-- Lemma 8.7. -/
  split_spec : ∀ (c : Ctx) (l : List (Setoid (Fin c.n))) (cand : Setoid (Fin c.n)) (τ : ℕ) (νL νR : List ℕ),
    c.Ok → (dataOf l cand τ νL νR).IsValid c.graph → νL.length = c.n → νR.length = c.n →
    ∃ f, (dataOf l cand τ νL νR).IsSplit c.graph f ∧
      Stores c (dataOf l cand τ νL νR) f (split (c, l.map labels, labels cand, τ, νL, νR))
  /-- Lemma 8.15. -/
  pair_spec : ∀ (c : Ctx) (l : List (Setoid (Fin c.n))) (cand : Setoid (Fin c.n)) (isLeft : List Bool)
    (out : Out) (f : SplitFlow (Fin c.n) (Fin c.e)), c.Ok → IsSequence c.graph (partAt l) l.length →
    isLeft.length = c.n →
    (roundData c.graph (partAt l) l.length cand fun v => isLeft.getD v false).IsSplit c.graph f →
    Stores c (roundData c.graph (partAt l) l.length cand fun v => isLeft.getD v false) f out →
    IsPairing c.graph (partAt l) l.length cand (fun v => isLeft.getD v false) f
        (entry c (pair (c, l.map labels, labels cand, isLeft, out))) ∧
      (pair (c, l.map labels, labels cand, isLeft, out)).length = c.n ∧
      (∀ row ∈ pair (c, l.map labels, labels cand, isLeft, out),
        (row.map Prod.fst).Pairwise (· < ·) ∧ ∀ a ∈ row, a.1 < c.n ∧ 0 < a.2) ∧
      ((pair (c, l.map labels, labels cand, isLeft, out)).map List.length).sum ≤ C * (c.n + c.e)
  /-- The program for a split. -/
  computes_split : Computes splitLayout outLayout split SplitDom (fun x => x.1.κ) fun x => budget x.1
  /-- The program for the low vertices. -/
  computes_low : Computes outLayout Layout.bool.list low (fun _ => True) (fun _ => 0) fun _ => 0
  /-- The program for the pairing. -/
  computes_pair : Computes (Ctx.layout.prod (Layout.nat.list.list.prod (Layout.nat.list.prod
      (Layout.bool.list.prod outLayout)))) (Layout.nat.prod .nat).list.list pair
    (fun x => x.1.Ok ∧ ∃ (l : List (Setoid (Fin x.1.n))) (cand : Setoid (Fin x.1.n)),
      x.2.1 = l.map labels ∧ x.2.2.1 = labels cand ∧ IsSequence x.1.graph (partAt l) l.length ∧
      x.2.2.2.1.length = x.1.n ∧ ∃ f,
        (roundData x.1.graph (partAt l) l.length cand fun v => x.2.2.2.1.getD v false).IsSplit x.1.graph f ∧
        Stores x.1 (roundData x.1.graph (partAt l) l.length cand fun v => x.2.2.2.1.getD v false) f
          x.2.2.2.2)
    (fun x => x.1.κ) fun x => budget x.1

/-! ## The choices -/

section Rules

variable {Out : Type} (B : Subroutines Out) (c : Ctx)

/-- The stored form of a split. -/
noncomputable def code (S : SplitData (Fin c.n)) : SplitIn :=
  (c, (seq S.P S.i).map labels, labels S.cand, S.τ, List.ofFn S.νL, List.ofFn S.νR)

/-- The split without the partitions outside `1, …, i`. -/
def trim (S : SplitData (Fin c.n)) : SplitData (Fin c.n) :=
  ⟨partAt (seq S.P S.i), S.i, S.cand, S.τ, S.νL, S.νR⟩

theorem trim_eq (S : SplitData (Fin c.n)) :
    dataOf (seq S.P S.i) S.cand S.τ (List.ofFn S.νL) (List.ofFn S.νR) = trim c S := by
  unfold dataOf trim
  simp only [length_seq, getD_ofFn]

theorem trim_isValid {S : SplitData (Fin c.n)} (hS : S.IsValid c.graph) : (trim c S).IsValid c.graph := by
  refine ⟨?_, hS.i_range, hS.τ_eq, fun v => ?_, hS.sum_le⟩
  · change partAt (seq S.P S.i) 1 = ⊥
    rw [partAt_seq _ le_rfl hS.i_range.1, hS.bot]
  · change c.graph.crossing (partAt (seq S.P S.i) S.i) v ≤ _
    rw [partAt_seq _ hS.i_range.1 le_rfl]
    exact hS.degree_le v

theorem exists_flow (hc : c.Ok) {S : SplitData (Fin c.n)} (hS : S.IsValid c.graph) :
    ∃ f, (trim c S).IsSplit c.graph f ∧ B.Stores c (trim c S) f (B.split (code c S)) := by
  have := B.split_spec c (seq S.P S.i) S.cand S.τ (List.ofFn S.νL) (List.ofFn S.νR) hc
    (by rw [trim_eq]; exact trim_isValid c hS) (by simp) (by simp)
  rwa [trim_eq] at this

open Classical in
/-- The flow of a split. -/
noncomputable def flowOf (S : SplitData (Fin c.n)) : SplitFlow (Fin c.n) (Fin c.e) :=
  if h : ∃ f, (trim c S).IsSplit c.graph f ∧ B.Stores c (trim c S) f (B.split (code c S)) then h.choose
  else ⟨0, 0, 0, 0, fun _ => False⟩

theorem flowOf_spec (hc : c.Ok) {S : SplitData (Fin c.n)} (hS : S.IsValid c.graph) :
    (trim c S).IsSplit c.graph (flowOf B c S) ∧
      B.Stores c (trim c S) (flowOf B c S) (B.split (code c S)) := by
  have h := exists_flow B c hc hS
  rw [flowOf, dite_eq_left h]
  exact h.choose_spec

theorem flowOf_isSplit (hc : c.Ok) {S : SplitData (Fin c.n)} (hS : S.IsValid c.graph) :
    S.IsSplit c.graph (flowOf B c S) :=
  isSplit_congr (fun _ h1 h2 => partAt_seq _ h1 h2) (flowOf_spec B c hc hS).1

/-- The stored matrix of a round. -/
noncomputable def rowsOf (P : ℕ → Setoid (Fin c.n)) (i : ℕ) (cand : Setoid (Fin c.n)) (isLeft : Fin c.n → Bool) :
    List (List (ℕ × ℕ)) :=
  B.pair (c, (seq P i).map labels, labels cand, List.ofFn isLeft,
    B.split (code c (roundData c.graph P i cand isLeft)))

open Classical in
/-- The choices of the implementation: the marked and then the unmarked vertices in a row, both by their
numbers, the vertex itself as its name, and the least vertex as the first one of a set. -/
noncomputable def rules (h0 : 0 < c.n) : TreeRules c.graph where
  split := flowOf B c
  pair P i cand isLeft := entry c (rowsOf B c P i cand isLeft)
  order marked _ := ((List.finRange c.n).filter fun u => decide (marked u)) ++
    (List.finRange c.n).filter fun u => !decide (marked u)
  name v := v
  first C := if h : C.Nonempty then C.min' h else ⟨0, h0⟩

theorem ofFn_getD {n : ℕ} (g : Fin n → Bool) : (fun v : Fin n => (List.ofFn g).getD v false) = g :=
  funext fun v => getD_ofFn g false v

theorem trim_roundData {P : ℕ → Setoid (Fin c.n)} {i : ℕ} (hi : 1 ≤ i) (cand : Setoid (Fin c.n))
    (isLeft : Fin c.n → Bool) :
    roundData c.graph (partAt (seq P i)) (seq P i).length cand (fun v => (List.ofFn isLeft).getD v false) =
      trim c (roundData c.graph P i cand isLeft) := by
  rw [ofFn_getD, length_seq]
  unfold trim roundData
  dsimp only
  rw [partAt_seq _ hi le_rfl]

/-- What Lemma 8.15 says about the stored matrix. -/
theorem rowsOf_spec (hc : c.Ok) {P : ℕ → Setoid (Fin c.n)} {i : ℕ} (hP : IsSequence c.graph P i)
    (cand : Setoid (Fin c.n)) (isLeft : Fin c.n → Bool) :
    IsPairing c.graph P i cand isLeft (flowOf B c (roundData c.graph P i cand isLeft))
        (entry c (rowsOf B c P i cand isLeft)) ∧
      (rowsOf B c P i cand isLeft).length = c.n ∧
      (∀ row ∈ rowsOf B c P i cand isLeft,
        (row.map Prod.fst).Pairwise (· < ·) ∧ ∀ a ∈ row, a.1 < c.n ∧ 0 < a.2) ∧
      ((rowsOf B c P i cand isLeft).map List.length).sum ≤ B.C * (c.n + c.e) := by
  have hi := hP.i_range.1
  obtain ⟨h1, h2⟩ := flowOf_spec B c hc (Lemma8_17.roundData_isValid hP cand isLeft)
  have hseq : IsSequence c.graph (partAt (seq P i)) (seq P i).length := by
    rw [length_seq]
    exact ⟨by rw [partAt_seq _ le_rfl hi, hP.bot], hP.i_range⟩
  obtain ⟨h3, h4⟩ := B.pair_spec c (seq P i) cand (List.ofFn isLeft) _ _ hc hseq (by simp)
    (by rw [trim_roundData c hi]; exact h1) (by rw [trim_roundData c hi]; exact h2)
  refine ⟨?_, h4⟩
  rw [ofFn_getD, length_seq] at h3
  exact isPairing_congr hi (fun j hj hji => partAt_seq _ hj hji) h3

theorem rules_isValid (hc : c.Ok) (h0 : 0 < c.n) : (rules B c h0).IsValid where
  split S hS := flowOf_isSplit B c hc hS
  pair P i cand isLeft hP := (rowsOf_spec B c hc hP cand isLeft).1
  order_mem marked v := by
    classical
    refine ⟨List.Nodup.append ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).filter _) ?_, ?_⟩
    · intro u hu hu'
      have h3 := (List.mem_filter.mp hu).2
      have h4 := (List.mem_filter.mp hu').2
      rw [h3] at h4
      exact absurd h4 (by simp)
    · intro u
      by_cases h : marked u <;> simp [rules, h]
  order_marked marked v := by
    classical
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.pairwise_of_forall_mem_list fun a ha b _ _ => by simpa using (List.mem_filter.mp ha).2
    · exact List.pairwise_of_forall_mem_list fun a _ b hb h => by
        have := (List.mem_filter.mp hb).2
        simp [h] at this
    · intro a ha b _ _
      simpa using (List.mem_filter.mp ha).2
  name_injective := Fin.val_injective
  name_lt v := v.2.trans (hc.lt_pow (by omega))
  first_mem C hC := by
    change (if h : C.Nonempty then C.min' h else ⟨0, h0⟩) ∈ C
    rw [dite_eq_left hC]
    exact C.min'_mem hC

/-- The stored low vertices are the low vertices of the flow. -/
theorem low_iff (hc : c.Ok) {S : SplitData (Fin c.n)} (hS : S.IsValid c.graph) :
    c.n ≤ (B.low (B.split (code c S))).length ∧
      ∀ v : Fin c.n, (flowOf B c S).low {v} ↔ (B.low (B.split (code c S))).getD v false = true :=
  B.low_spec c _ _ _ (flowOf_spec B c hc hS).2

theorem code_dom (hc : c.Ok) {S : SplitData (Fin c.n)} (hS : S.IsValid c.graph) : SplitDom (code c S) :=
  ⟨hc, seq S.P S.i, S.cand, rfl, rfl, by
    change (dataOf (seq S.P S.i) S.cand S.τ (List.ofFn S.νL) (List.ofFn S.νR)).IsValid c.graph
    rw [trim_eq]
    exact trim_isValid c hS, by simp [code], by simp [code]⟩

end Rules

end TreeProgram

end MinCostFlowRandomizedNearLinear
