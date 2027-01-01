module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Bits
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Components
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Paths

/-!
# Lemma 5.3: the output is right

The components as `Pieces`, and the tests of the output as the leaf sets of the nonroot nodes of all trees.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

open TestMath
open TestMath.Pieces (Nodes)

section Pieces

variable (X : TestInput)

/-- The labels of the components with at least two vertices. -/
abbrev Comps : Type := {c : Fin X.G.n // 1 < (verts X c).length}

/-- A component as an input of Lemma 8.29, written with the lists `verts` and `edgeIds`. -/
abbrev piece (c : ℕ) : CutInput :=
  cutInput (kappa X.h) (verts X c).length ((edgeIds X c).map fun e => (edgeData X e).2)

theorem m_piece (c : ℕ) : (piece X c).G.m = (edgeIds X c).length := by
  rw [piece, m_cutInput (data_lt X), List.length_map]

/-- The vertex with the number `i` in the component `c`. -/
def pieceVert (c : Comps X) (i : Fin (piece X c.1).G.n) : Fin X.G.n :=
  ⟨(verts X c.1)[(i : ℕ)]'i.isLt, ((mem_verts X).mp (List.getElem_mem _)).1⟩

/-- The edge with the number `e` in the component `c`. -/
def pieceEdge (c : Comps X) (e : Fin (piece X c.1).G.m) : Fin X.G.m :=
  ⟨(edgeIds X c.1)[(e : ℕ)]'(e.isLt.trans_eq (m_piece X _)), ((mem_edgeIds X).mp (List.getElem_mem _)).1⟩

theorem lab_pieceVert (c : Comps X) (i : Fin (piece X c.1).G.n) : lab X (pieceVert X c i) = c.1 :=
  ((mem_verts X).mp (List.getElem_mem i.isLt)).2

theorem pieceEdge_spec (c : Comps X) (e : Fin (piece X c.1).G.m) :
    tail X (pieceEdge X c e) ≠ head X (pieceEdge X c e) ∧ lab X (tail X (pieceEdge X c e)) = c.1 :=
  ((mem_edgeIds X).mp (List.getElem_mem (e.isLt.trans_eq (m_piece X _)))).2

/-- The components of the graph with at least two vertices. -/
noncomputable def pieces (hX : X.IsValid) : Pieces X.G.graph X.scale (2 ^ (20 * X.h))
    (fun c : Comps X => (piece X c.1).G.n) (fun c : Comps X => (piece X c.1).G.m) where
  H c := (piece X c.1).toCutGraph
  vert := pieceVert X
  edge := pieceEdge X
  valid c := by
    have := (compInput_isValid hX c.1.isLt c.2).cutGraph
    rwa [compInput_eq X c.1.isLt] at this
  vert_injective := by
    rintro ⟨c, i⟩ ⟨c', i'⟩ h
    have h : pieceVert X c i = pieceVert X c' i' := h
    obtain rfl : c = c' := Subtype.ext (Fin.ext (by rw [← lab_pieceVert X c i, h, lab_pieceVert]))
    have h1 := (nodup_verts X c.1).getElem_inj_iff.mp (congrArg Fin.val h)
    rw [Fin.ext h1]
  edge_injective := by
    rintro ⟨c, i⟩ ⟨c', i'⟩ h
    have h : pieceEdge X c i = pieceEdge X c' i' := h
    obtain rfl : c = c' := Subtype.ext (Fin.ext (by
      rw [← (pieceEdge_spec X c i).2, h, (pieceEdge_spec X c' i').2]))
    have h1 := (nodup_edgeIds X c.1).getElem_inj_iff.mp (congrArg Fin.val h)
    rw [Fin.ext h1]
  src c e := by
    have h1 := (src_cutInput (κ := kappa X.h) (data_lt X) e).1
    rw [List.getElem_map] at h1
    obtain ⟨h2, h3⟩ := place_spec X (tail_lt X (pieceEdge X c e).isLt)
    refine Fin.ext ((tail_eq X _).symm.trans (h3.symm.trans ?_))
    change _ = (verts X c.1)[_]
    congr 1
    · rw [(pieceEdge_spec X c e).2]
    · exact h1.symm
  tgt c e := by
    have h1 := (src_cutInput (κ := kappa X.h) (data_lt X) e).2
    rw [List.getElem_map] at h1
    obtain ⟨h2, h3⟩ := place_spec X (head_lt X (pieceEdge X c e).isLt)
    refine Fin.ext ((head_eq X _).symm.trans (h3.symm.trans ?_))
    change _ = (verts X c.1)[_]
    congr 1
    · rw [lab_edge X (pieceEdge X c e).isLt, (pieceEdge_spec X c e).2]
    · exact h1.symm
  cover e he := by
    have h1 : tail X e ≠ head X e := by
      rw [tail_eq, head_eq]
      exact fun h => he (Fin.ext h)
    have hc := (lab_spec X (tail_lt X e.isLt)).1
    obtain ⟨i, hi, h2⟩ := List.getElem_of_mem ((mem_edgeIds X).mpr ⟨e.isLt, h1, rfl⟩)
    obtain ⟨p1, p2⟩ := place_spec X (tail_lt X e.isLt)
    obtain ⟨p3, p4⟩ := place_spec X (head_lt X e.isLt)
    have h3 : place X (tail X e) ≠ place X (head X e) := fun h => h1 (p2.symm.trans (Eq.trans (by
      congr 1; rw [lab_edge X e.isLt]) p4))
    rw [lab_edge X e.isLt] at p3
    exact ⟨⟨⟨_, hc⟩, by dsimp only; omega⟩, ⟨i, hi.trans_eq (m_piece X _).symm⟩, Fin.ext h2⟩
  a_pos e := zpow_pos two_pos _
  s_pos := by positivity
  weight c e := by
    have he : (e : ℕ) < (edgeIds X c.1).length := e.isLt.trans_eq (m_piece X _)
    rw [← weight_eq hX]
    congr 1
    change ((((edgeIds X c.1).map fun e => (edgeData X e).2).map Prod.snd).getD e 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using he)]
    simp only [List.getElem_map, Option.getD_some]
    rfl

end Pieces

/-! ## The list of all nonroot nodes -/

/-- A list `L` without repetition that lists the values of an injective function gives numbers to the
arguments. -/
theorem exists_numbering {Q Z : Type*} (ν : Q → Z) (hν : Function.Injective ν) (L : List Z)
    (hL : L.Nodup) (h : ∀ z, z ∈ L ↔ ∃ q, ν q = z) :
    ∃ J : Fin L.length ≃ Q, ∀ j, ν (J j) = L[j] := by
  choose g hg using fun j : Fin L.length => (h L[j]).mp (List.getElem_mem j.isLt)
  refine ⟨Equiv.ofBijective g ⟨fun j j' hj => ?_, fun q => ?_⟩, hg⟩
  · have h1 : L[j] = L[j'] := by rw [← hg j, ← hg j', hj]
    exact Fin.ext (hL.getElem_inj_iff.mp h1)
  · obtain ⟨j, hj, h1⟩ := List.getElem_of_mem ((h (ν q)).mpr ⟨q, rfl⟩)
    exact ⟨⟨j, hj⟩, hν ((hg ⟨j, hj⟩).trans h1)⟩

section Tests

variable {X : TestInput} (hX : X.IsValid) (tree : CutInput × List Bool → List (Option ℕ)) (β : List Bool)
  (T : ∀ c : Comps X, CutTree (Fin (piece X c.1).G.n))
  (hT : ∀ c, StoresTree (T c) (tree (compInput X c.1, β)))
  (hdepth : ∀ c v, (T c).depth v ≤ kappa X.h)

include hdepth hT

/-- The tests of the output are the sets `C_x` for the nonroot nodes `x` of all trees, each of them once. -/
theorem allTests_spec : ∃ J : Fin (allTests tree X β).length ≃ Nodes T,
    ∀ j, (allTests tree X β)[j].Nodup ∧ (∀ v ∈ (allTests tree X β)[j], v < X.G.n) ∧
      vertexSet X.G.n (allTests tree X β)[j] = (pieces X hX).testOf T (J j) := by
  classical
  choose num hleaf hpar' using hT
  have hpar : ∀ c x, (tree (compInput X c.1, β)).getD (num c x) none =
      ((T c).parent x).map fun x' => (num c x' : ℕ) := fun c x => by
    rw [← hpar' c x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (num c x).isLt]
    rfl
  -- a nonroot node is a pair of a label and a number
  let L : List (ℕ × ℕ) := (List.range X.G.n).flatMap fun c => if 1 < (verts X c).length then
    ((List.range (tree (compInput X c, β)).length).filter fun x =>
      ((tree (compInput X c, β)).getD x none).isSome).map fun x => (c, x) else []
  let g : ℕ × ℕ → List ℕ := fun p => ((List.range (verts X p.1).length).filter fun v =>
    decide (p.2 ∈ nodePath (kappa X.h) (tree (compInput X p.1, β)) v)).map fun v => (verts X p.1).getD v 0
  let ν : Nodes T → ℕ × ℕ := fun q => ((q.1.1 : ℕ), (num q.1 q.2 : ℕ))
  have hpath := fun (c : Comps X) (v : Fin (piece X c.1).G.n) =>
    nodePath_spec (hpar c) (hleaf c) v (hdepth c v)
  have htests : allTests tree X β = L.map g := by
    unfold allTests
    rw [List.map_flatMap]
    refine List.flatMap_congr fun c hc => ?_
    have hc := List.mem_range.mp hc
    unfold compTests
    rw [getD_comps X hc]
    by_cases h : 1 < (verts X c).length
    · rw [ite_eq_left (by simpa using h), ite_eq_left h,
        treeTests_eq _ _ _ fun v hv => (hpath ⟨⟨c, hc⟩, h⟩ ⟨v, hv⟩).1, List.map_map]
      rfl
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]
      rfl
  have hL : L.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun c _ => ?_, ?_⟩
    · split_ifs
      · exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
      · exact List.nodup_nil
    · refine List.nodup_range.imp fun {c c'} hcc => ?_
      intro p hp hp'
      dsimp only at hp hp'
      split_ifs at hp hp'
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp
        obtain ⟨_, -, h⟩ := List.mem_map.mp hp'
        exact hcc (Prod.mk.inj h).1.symm
      all_goals simp at hp hp'
  have hmem : ∀ p, p ∈ L ↔ ∃ q, ν q = p := by
    rintro ⟨c, x⟩
    simp only [L, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨c', hc, h⟩
      split_ifs at h with h2
      · obtain ⟨x', hx, h⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := List.mem_filter.mp hx
        let c'' : Comps X := ⟨⟨c', hc⟩, h2⟩
        obtain ⟨y, hy⟩ := (num c'').surjective ⟨x', List.mem_range.mp h3⟩
        have hy' : (num c'' y : ℕ) = x' := congrArg Fin.val hy
        refine ⟨⟨c'', y, fun h => ?_⟩, Prod.ext rfl hy'⟩
        have h5 := hpar c'' y
        rw [((T c'').parent_none y).mpr h, hy'] at h5
        have h4 : ((tree (compInput X c', β)).getD x' none).isSome = true := h4
        rw [show (tree (compInput X c', β)).getD x' none = none from h5] at h4
        cases h4
      · cases h
    · rintro ⟨⟨c', y, hy⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨c'.1, c'.1.isLt, ?_⟩
      rw [ite_eq_left c'.2]
      refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_range.mpr (num c' y).isLt, ?_⟩, rfl⟩
      obtain ⟨y', hy'⟩ : ∃ y', (T c').parent y = some y' :=
        Option.ne_none_iff_exists'.mp fun h => hy (((T c').parent_none y).mp h)
      have h5 := hpar c' y
      rw [hy'] at h5
      rw [h5]
      rfl
  have hν : Function.Injective ν := by
    rintro ⟨c, x, hx⟩ ⟨c', x', hx'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : c = c' := Subtype.ext (Fin.ext h1)
    obtain rfl : x = x' := (num c).injective (Fin.ext h2)
    rfl
  obtain ⟨J, hJ⟩ := exists_numbering ν hν L hL hmem
  have hlen : (allTests tree X β).length = L.length := by rw [htests, List.length_map]
  refine ⟨(finCongr hlen).trans J, fun j => ?_⟩
  have e : (allTests tree X β)[j] = g (ν (J (finCongr hlen j))) := by
    rw [hJ]
    have : (allTests tree X β)[j] = (L.map g)[(j : ℕ)]'(by rw [← htests]; exact j.isLt) :=
      List.getElem_of_eq htests _
    rw [this, List.getElem_map]
    rfl
  rw [e]
  change _ ∧ _ ∧ _ = (pieces X hX).testOf T (J (finCongr hlen j))
  obtain ⟨c, x, hx⟩ := J (finCongr hlen j)
  have hget : ∀ v : ℕ, ∀ hv : v < (verts X c.1).length, (verts X c.1).getD v 0 = (verts X c.1)[v] :=
    fun v hv => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · refine List.Nodup.map_on (fun v hv v' hv' h => ?_) (List.nodup_range.filter _)
    have h1 := List.mem_range.mp (List.mem_filter.mp hv).1
    have h2 := List.mem_range.mp (List.mem_filter.mp hv').1
    have h : (verts X c.1).getD v 0 = (verts X c.1).getD v' 0 := h
    rw [hget v h1, hget v' h2] at h
    exact (nodup_verts X c.1).getElem_inj_iff.mp h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have h1 := List.mem_range.mp (List.mem_filter.mp hi).1
    change (verts X c.1).getD i 0 < _
    rw [hget i h1]
    exact ((mem_verts X).mp (List.getElem_mem h1)).1
  · ext v
    simp only [vertexSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ v ∈ (pieces X hX).lift c ((T c).leaves x)
    unfold TestMath.Pieces.lift
    rw [Finset.mem_image]
    constructor
    · intro hv
      obtain ⟨i, hi, h⟩ := List.mem_map.mp hv
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
      have h1 := List.mem_range.mp h1
      refine ⟨⟨i, h1⟩, ((hpath c ⟨i, h1⟩).2 x).mp (of_decide_eq_true h2), Fin.ext ?_⟩
      exact (hget i h1).symm.trans h
    · rintro ⟨i, hi, rfl⟩
      refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,
        decide_eq_true (((hpath c i).2 x).mpr hi)⟩, hget i i.isLt⟩

omit hdepth hT in
theorem getD_memberLists {n : ℕ} {tests : List (List ℕ)} (h : ∀ S ∈ tests, S.Nodup) {v : ℕ} (hv : v < n) :
    (memberLists n tests).getD v [] =
      (List.range tests.length).filter fun j => decide (v ∈ tests.getD j []) := by
  rw [memberLists, getD_bucket _ hv, values_flatMap _ _ (fun j => j) fun j hj => ?_]
  · exact List.map_id' _
  · have hj := List.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact h _ (List.getElem_mem hj)

include hX in
/-- The output is a list of tests as in Lemma 5.3. -/
theorem isTestList (hbranch : ∀ c, (T c).IsBranching) : (testOutput tree X β).IsTestList X := by
  classical
  have hspec := allTests_spec hX tree β T hT hdepth
  set tests := allTests tree X β with htests
  obtain ⟨J, hJ⟩ := hspec
  have : Nonempty (Fin X.G.n) := ⟨⟨0, hX.n_pos⟩⟩
  have hnodup : ∀ S ∈ tests, S.Nodup ∧ ∀ v ∈ S, v < X.G.n := fun S hS => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hS
    exact ⟨(hJ ⟨j, hj⟩).1, (hJ ⟨j, hj⟩).2.1⟩
  have hget : ∀ j : Fin tests.length, tests.getD j [] = tests[j] := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]
    rfl
  have hmember : ∀ {v : ℕ}, v < X.G.n → (memberLists X.G.n tests).getD v [] =
      (List.range tests.length).filter fun j => decide (v ∈ tests.getD j []) := fun hv =>
    getD_memberLists (fun S hS => (hnodup S hS).1) hv
  have hmem : ∀ (v : Fin X.G.n) (j : Fin tests.length),
      (j : ℕ) ∈ (memberLists X.G.n tests).getD v [] ↔ v ∈ vertexSet X.G.n tests[j] := fun v j => by
    rw [hmember v.isLt, List.mem_filter, List.mem_range, decide_eq_true_eq, hget]
    simp [vertexSet]
  have hlt : ∀ v < X.G.n, ((memberLists X.G.n tests).getD v []).Nodup ∧
      ∀ j ∈ (memberLists X.G.n tests).getD v [], j < tests.length := fun v hv => by
    rw [hmember hv]
    exact ⟨List.nodup_range.filter _, fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1⟩
  refine ⟨fun j => ?_, ?_, hnodup, by simp [testOutput, memberLists], ?_, hmem, ?_, ?_, ?_⟩
  · have h1 := (pieces X hX).isTest_testOf hbranch (J j)
    rw [← (hJ j).2.2] at h1
    exact h1
  · have h1 := (pieces X hX).card_nodes_lt hbranch
    rw [← Fintype.card_congr J, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1
  · -- "Each vertex lies in at most `κ₀ ≤ κ` tests."
    intro l hl
    change l ∈ memberLists X.G.n tests at hl
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hl
    have hv' : v < X.G.n := by simpa [memberLists] using hv
    have e : (memberLists X.G.n tests)[v]'hv = (memberLists X.G.n tests).getD v [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
      rfl
    change ((memberLists X.G.n tests)[v]'hv).Nodup ∧ ((memberLists X.G.n tests)[v]'hv).length ≤ _ ∧
      ∀ j ∈ (memberLists X.G.n tests)[v]'hv, j < tests.length
    rw [e]
    refine ⟨(hlt v hv').1, ?_, (hlt v hv').2⟩
    have h1 : ((memberLists X.G.n tests).getD v []).length =
        Nat.card {q : Nodes T // (⟨v, hv'⟩ : Fin X.G.n) ∈ (pieces X hX).testOf T q} := by
      rw [← List.toFinset_card_of_nodup (hlt v hv').1, ← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.ofBijective (fun j => ⟨J ⟨j.1, (hlt v hv').2 _ (by simpa using j.2)⟩, ?_⟩)
        ⟨fun j j' h => ?_, fun q => ?_⟩)
      · rw [← (hJ _).2.2]
        exact (hmem ⟨v, hv'⟩ ⟨j.1, _⟩).mp (by simpa using j.2)
      · exact Subtype.ext (congrArg Fin.val (J.injective (congrArg Subtype.val h)))
      · have h2 := q.2
        rw [← J.apply_symm_apply q.1, ← (hJ _).2.2] at h2
        exact ⟨⟨J.symm q.1, by simpa using (hmem ⟨v, hv'⟩ _).mpr h2⟩, Subtype.ext (J.apply_symm_apply q.1)⟩
    rw [h1]
    by_cases h2 : ∃ c i, (pieces X hX).vert c i = ⟨v, hv'⟩
    · obtain ⟨c, i, h2⟩ := h2
      rw [← h2, TestMath.Pieces.card_testOf]
      exact hdepth c i
    · have h3 : IsEmpty {q : Nodes T // (⟨v, hv'⟩ : Fin X.G.n) ∈ (pieces X hX).testOf T q} :=
        ⟨fun q => (pieces X hX).not_mem_testOf (fun c i h => h2 ⟨c, i, h⟩) q.1 q.2⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
  · simp [testOutput, crossingLists]
  · intro l hl
    obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp hl
    obtain ⟨e, he', rfl, rfl⟩ := (mem_ends X).mp he
    obtain ⟨h1, h2⟩ := hlt _ (tail_lt X he')
    obtain ⟨h3, h4⟩ := hlt _ (head_lt X he')
    refine ⟨List.Nodup.append (h1.filter _) (h3.filter _) fun j hj hj' => ?_, fun j hj => ?_⟩
    · exact of_decide_eq_true (List.mem_filter.mp hj').2 (List.mem_filter.mp hj).1
    · rcases List.mem_append.mp hj with h | h
      · exact h2 j (List.mem_filter.mp h).1
      · exact h4 j (List.mem_filter.mp h).1
  · intro e j
    have h1 : (testOutput tree X β).crossing.getD e [] =
        symmDiffList ((memberLists X.G.n tests).getD (tail X e) [])
          ((memberLists X.G.n tests).getD (head X e) []) := by
      simp [testOutput, crossingLists, tail, head, List.getD_eq_getElem?_getD, htests]
    have h2 := hmem (X.G.graph.src e) j
    have h3 := hmem (X.G.graph.tgt e) j
    rw [← tail_eq] at h2
    rw [← head_eq] at h3
    rw [h1, symmDiffList, List.mem_append, List.mem_filter, List.mem_filter, decide_eq_true_eq,
      decide_eq_true_eq]
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ ¬(X.G.graph.src e ∈ vertexSet X.G.n tests[j] ↔ X.G.graph.tgt e ∈ vertexSet X.G.n tests[j])
    rw [h2, h3]
    tauto

end Tests

end TestProgram

end MinCostFlowRandomizedNearLinear
