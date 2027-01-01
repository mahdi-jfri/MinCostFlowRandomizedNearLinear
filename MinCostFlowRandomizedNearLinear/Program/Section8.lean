module

public import MinCostFlowRandomizedNearLinear.Paper.Section8
public import MinCostFlowRandomizedNearLinear.Program.Data
public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Correct
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeProgram
public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Assemble

/-!
# The programs of Section 8

One split (Lemma 8.7), the pairing (Lemma 8.15), and Algorithms 6 and 7 (Lemma 8.29) on the word RAM.

The analysis in Section 8 treats the flow of a split and the matrix of a pairing as functions of the
partitions, the candidates and the sides (`TreeRules`). So a program must return the same flow whenever it
gets the same partitions. This is why a partition is stored in one fixed way: for every vertex, the least
vertex in its block.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-! ## The graph and the partitions -/

/-- The input of Section 8 as it is stored (Definition 8.1). -/
structure CutInput where
  /-- The parameter `κ`. -/
  κ : ℕ
  /-- The number `m` of rounds in a transition. -/
  rounds : ℕ
  /-- The graph `H`. -/
  G : NetGraph
  /-- The weights `w`. -/
  w : List ℕ

namespace CutInput

/-- The graph with weights and parameters of Definition 8.1. -/
def toCutGraph (X : CutInput) : CutGraph (Fin X.G.n) (Fin X.G.m) where
  graph := X.G.graph
  w e := X.w.getD e 0
  κ := X.κ
  m := X.rounds

/-- The assumptions of Definition 8.1. -/
structure IsValid (X : CutInput) : Prop where
  /-- What Definition 8.1 assumes. -/
  cutGraph : X.toCutGraph.IsValid
  /-- One weight for each edge. -/
  w_length : X.w.length = X.G.m

/-- The size `σ`. -/
def size (X : CutInput) : ℕ := X.G.n + X.G.m

/-- How the input is stored. -/
def layout : Layout CutInput :=
  (Layout.nat.prod (Layout.nat.prod (NetGraph.layout.prod Layout.nat.list))).comap fun X =>
    (X.κ, X.rounds, X.G, X.w)

end CutInput

open Classical in
/-- A partition of the vertices `0, …, n - 1` is stored as a list: for every vertex the least vertex in its
block. -/
noncomputable def blockList {n : ℕ} (P : Setoid (Fin n)) : List ℕ :=
  List.ofFn fun v : Fin n => Nat.find (p := fun a => ∃ v' : Fin n, (v' : ℕ) = a ∧ P v v')
    ⟨v, v, rfl, P.refl v⟩

/-- How a partition is stored. -/
noncomputable def partitionLayout (n : ℕ) : Layout (Setoid (Fin n)) :=
  Layout.nat.list.comap blockList

/-- The partitions `𝒫_1, 𝒫_2, …` in a list. Outside the list the partition consists of single vertices. -/
def partitionAt {n : ℕ} (l : List (Setoid (Fin n))) (j : ℕ) : Setoid (Fin n) :=
  l.getD (j - 1) ⊥

/-! ## One split -/

/-- The input of one split as it is stored (Definition 8.6). -/
structure SplitInput where
  /-- The graph `H`. -/
  H : CutInput
  /-- The partitions `𝒫_1, …, 𝒫_i`. -/
  parts : List (Setoid (Fin H.G.n))
  /-- The candidates. -/
  cand : Setoid (Fin H.G.n)
  /-- The factor `τ`. -/
  τ : ℕ
  /-- The left weights. -/
  νL : List ℕ
  /-- The right weights. -/
  νR : List ℕ

/-- The result of one split as it is stored. All amounts are in units of `2^(-64 κ) / R`. The nodes of the
split network have numbers, and vertex `v` has the number `v`. -/
structure SplitOutput where
  /-- The amount on every edge of `H`. -/
  edge : List ℤ
  /-- The number of a node, the number of its parent, and the amount on the link between them. -/
  links : List (ℕ × ℕ × ℤ)
  /-- The amount on every left spoke. -/
  left : List ℤ
  /-- The amount on every right spoke. -/
  right : List ℤ
  /-- Whether a node is low. The node with the number `x` has the entry `x`. -/
  low : List Bool

namespace SplitInput

/-- The data of Definition 8.6. -/
noncomputable def toSplitData (X : SplitInput) : SplitData (Fin X.H.G.n) where
  P := partitionAt X.parts
  i := X.parts.length
  cand := X.cand
  τ := X.τ
  νL v := X.νL.getD v 0
  νR v := X.νR.getD v 0

/-- The assumptions of Lemma 8.7. -/
structure IsValid (X : SplitInput) : Prop where
  /-- What Definition 8.1 assumes. -/
  H : X.H.IsValid
  /-- What Definition 8.6 assumes. -/
  splitData : X.toSplitData.IsValid X.H.toCutGraph
  /-- One left weight for each vertex. -/
  νL_length : X.νL.length = X.H.G.n
  /-- One right weight for each vertex. -/
  νR_length : X.νR.length = X.H.G.n

/-- How the input is stored. -/
noncomputable def layout : Layout SplitInput :=
  (CutInput.layout.prod (Layout.nat.list.list.prod (Layout.nat.list.prod (Layout.nat.prod
    (Layout.nat.list.prod Layout.nat.list))))).comap fun X =>
    (X.H, X.parts.map blockList, blockList X.cand, X.τ, X.νL, X.νR)

end SplitInput

namespace SplitOutput

/-- The unit `2^(-64 κ) / R` of all amounts. -/
noncomputable def unit (H : CutInput) : ℝ :=
  (2 ^ (64 * H.κ) * H.toCutGraph.R)⁻¹

/-- `out` stores the flow `f` in the split network `S`: the numbers of the nodes stand for their leaf sets,
and there is one link for every node with a parent. -/
structure Stores (H : CutInput) (S : SplitData (Fin H.G.n)) (f : SplitFlow (Fin H.G.n) (Fin H.G.m))
    (out : SplitOutput) : Prop where
  /-- One amount for each edge. -/
  edge_length : out.edge.length = H.G.m
  /-- The amounts on the edges. -/
  edge : ∀ e : Fin H.G.m, f.edge e = out.edge.getD e 0 * unit H
  /-- One amount for each left spoke. -/
  left_length : out.left.length = H.G.n
  /-- The amounts on the left spokes. -/
  left : ∀ v : Fin H.G.n, f.left v = out.left.getD v 0 * unit H
  /-- One amount for each right spoke. -/
  right_length : out.right.length = H.G.n
  /-- The amounts on the right spokes. -/
  right : ∀ v : Fin H.G.n, f.right v = out.right.getD v 0 * unit H
  /-- One truth value for each number of a node. -/
  low_length : out.low.length = 2 * H.G.n
  /-- The low vertices. -/
  low : ∀ v : Fin H.G.n, f.low {v} ↔ out.low.getD v false = true
  /-- The links: `node x` is the leaf set of the node with the number `x`. The list `low` says for every node
  whether it is low. -/
  links : ∃ node : ℕ → Finset (Fin H.G.n), (∀ v : Fin H.G.n, node v = {v}) ∧
    (∀ x < 2 * H.G.n, ∀ x' < 2 * H.G.n, node x = node x' → node x ∈ S.nodes → x = x') ∧
    (∀ x < 2 * H.G.n, node x ∈ S.nodes → (f.low (node x) ↔ out.low.getD x false = true)) ∧
    (out.links.map Prod.fst).Nodup ∧
    (∀ a ∈ out.links, a.1 < 2 * H.G.n ∧ a.2.1 < 2 * H.G.n ∧ S.IsParent (node a.2.1) (node a.1) ∧
      f.link (node a.1) = a.2.2 * unit H) ∧
    ∀ C C', S.IsParent C' C → ∃ a ∈ out.links, node a.1 = C

/-- How the output is stored. -/
def layout : Layout SplitOutput :=
  (Layout.int.list.prod ((Layout.nat.prod (Layout.nat.prod .int)).list.prod (Layout.int.list.prod
    (Layout.int.list.prod Layout.bool.list)))).comap fun X =>
    (X.edge, X.links, X.left, X.right, X.low)

end SplitOutput

namespace SplitProgram

/-! The link between the stored input and the tables in `Program/Section8/Split`. -/

theorem length_blockList {n : ℕ} (P : Setoid (Fin n)) : (blockList P).length = n := List.length_ofFn

/-- The entry of a vertex is a vertex of its block. -/
theorem blockList_spec {n : ℕ} (P : Setoid (Fin n)) (v : Fin n) :
    ∃ v' : Fin n, (v' : ℕ) = (blockList P).getD v 0 ∧ P v v' := by
  classical
  have h : (blockList P).getD v 0 = Nat.find (p := fun a => ∃ v' : Fin n, (v' : ℕ) = a ∧ P v v')
      ⟨v, v, rfl, P.refl v⟩ := by
    unfold blockList
    rw [getD_of_lt (by rw [List.length_ofFn]; exact v.2), List.getElem_ofFn]
  rw [h]
  exact Nat.find_spec (p := fun a => ∃ v' : Fin n, (v' : ℕ) = a ∧ P v v') ⟨v, v, rfl, P.refl v⟩

/-- Two vertices are in the same block if and only if their entries are equal. -/
theorem blockList_iff {n : ℕ} (P : Setoid (Fin n)) (v v' : Fin n) :
    P v v' ↔ (blockList P).getD v 0 = (blockList P).getD v' 0 := by
  classical
  constructor
  · intro h
    unfold blockList
    rw [getD_of_lt (by rw [List.length_ofFn]; exact v.2), getD_of_lt (by rw [List.length_ofFn]; exact v'.2),
      List.getElem_ofFn, List.getElem_ofFn]
    refine Nat.find_congr' fun {a} => exists_congr fun x => and_congr_right fun _ => ?_
    exact ⟨fun h1 => P.trans (P.symm h) h1, fun h1 => P.trans h h1⟩
  · intro h
    obtain ⟨x, hx, h1⟩ := blockList_spec P v
    obtain ⟨y, hy, h2⟩ := blockList_spec P v'
    have : x = y := Fin.ext (by rw [hx, hy, h])
    exact P.trans h1 (this ▸ P.symm h2)

theorem blockList_lt {n : ℕ} (P : Setoid (Fin n)) : ∀ a ∈ blockList P, a < n := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < n := by rwa [length_blockList] at hi
  obtain ⟨x, hx, -⟩ := blockList_spec P ⟨i, hi'⟩
  rw [← getD_of_lt (d := 0) hi, ← hx]; exact x.2

/-- The stored numbers of an input. -/
noncomputable def toRaw (X : SplitInput) : Raw where
  κ := X.H.κ
  rounds := X.H.rounds
  n := X.H.G.n
  edges := X.H.G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))
  w := X.H.w
  parts := X.parts.map blockList
  cand := blockList X.cand
  τ := X.τ
  νL := X.νL
  νR := X.νR

theorem agrees {X : SplitInput} (h : X.IsValid) : Agrees (toRaw X) X.H.toCutGraph X.toSplitData where
  hH := h.H.cutGraph
  hS := h.splitData
  n_eq := rfl
  m_eq := List.length_map _
  κ_eq := rfl
  rounds_eq := rfl
  src_eq e := by
    change _ = ((X.H.G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))).getD e (0, 0)).1
    rw [getD_of_lt (by rw [List.length_map]; exact e.2), List.getElem_map]; rfl
  tgt_eq e := by
    change _ = ((X.H.G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))).getD e (0, 0)).2
    rw [getD_of_lt (by rw [List.length_map]; exact e.2), List.getElem_map]; rfl
  w_length := h.H.w_length
  w_eq _ := rfl
  parts_length := List.length_map _
  part_length p hp := by
    obtain ⟨P, -, rfl⟩ := List.mem_map.1 hp
    exact length_blockList P
  part_lt p hp := by
    obtain ⟨P, -, rfl⟩ := List.mem_map.1 hp
    exact blockList_lt P
  prt_iff a ha v v' := by
    have ha' : a < X.parts.length := ha
    have h1 : (X.parts.map blockList).getD a [] = blockList (X.parts.getD a ⊥) := by
      rw [getD_of_lt (by rw [List.length_map]; exact ha'), List.getElem_map, getD_of_lt ha']
    change X.parts.getD a ⊥ v v' ↔ ((X.parts.map blockList).getD a []).getD v 0 =
      ((X.parts.map blockList).getD a []).getD v' 0
    rw [h1]; exact blockList_iff _ v v'
  cand_length := length_blockList _
  cand_lt := blockList_lt _
  cnd_iff v v' := blockList_iff _ v v'
  τ_eq := rfl
  νL_length := h.νL_length
  νR_length := h.νR_length
  νL_eq _ := rfl
  νR_eq _ := rfl

end SplitProgram

/-- **Lemma 8.7** (One split). One program computes, for every split network, a flow and low nodes with the
properties (a), (b) and (c), whose amounts are multiples of `2^(-64 κ) / R`, in `O(σ κ³ Q₀)` word
operations on words of `Ω(κ)` bits. -/
theorem lemma_8_7_program : ∃ F : SplitInput → SplitOutput,
    (∀ X, X.IsValid → ∃ f, X.toSplitData.IsSplit X.H.toCutGraph f ∧
      (F X).Stores X.H X.toSplitData f) ∧
    Computes SplitInput.layout SplitOutput.layout F SplitInput.IsValid (fun X => X.H.κ)
      (fun X => X.H.size * X.H.κ ^ 3 * X.H.toCutGraph.Q₀) := by
  obtain ⟨F, hF, hC⟩ := SplitProgram.computes_raw
  let out : SplitInput → SplitOutput := fun X =>
    ⟨((SplitProgram.toRaw X).output F).1, ((SplitProgram.toRaw X).output F).2.1,
      ((SplitProgram.toRaw X).output F).2.2.1, ((SplitProgram.toRaw X).output F).2.2.2.1,
      ((SplitProgram.toRaw X).output F).2.2.2.2⟩
  refine ⟨out, fun X hX => ?_, ?_⟩
  · obtain ⟨f, h1, h2⟩ := SplitProgram.output_spec' (SplitProgram.agrees hX) hF
    exact ⟨f, h1, ⟨h2.edge_length, h2.edge, h2.left_length, h2.left, h2.right_length, h2.right, h2.low_length, h2.low,
      h2.links⟩⟩
  · have hV : ∀ X : SplitInput, X.IsValid → (SplitProgram.toRaw X).IsValid := fun X hX =>
      ⟨_, _, _, _, SplitProgram.agrees hX⟩
    have h1 : Computes SplitInput.layout SplitProgram.Raw.layout SplitProgram.toRaw SplitInput.IsValid
        (fun X => X.H.κ) fun _ => 0 := Computes.rewire _ id fun _ _ _ _ h => h
    have h2 : Computes SplitInput.layout SplitProgram.outLayout (fun X => (SplitProgram.toRaw X).output F)
        SplitInput.IsValid (fun X => X.H.κ) fun X => 0 + (SplitProgram.toRaw X).T :=
      Computes.comp hC h1 hV fun _ _ => le_rfl
    have h3 : Computes SplitInput.layout SplitOutput.layout out SplitInput.IsValid (fun X => X.H.κ)
        fun X => 0 + (SplitProgram.toRaw X).T := h2
    refine h3.weaken (2 ^ 62) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun X hX => ?_
    have h4 : (SplitProgram.toRaw X).T ≤ _ := SplitProgram.T_le (hV X hX)
    have h5 : (SplitProgram.toRaw X).sz = X.H.size := by
      change X.H.G.n + (X.H.G.edges.map _).length = X.H.G.n + X.H.G.edges.length
      rw [List.length_map]
    have h6 : (SplitProgram.toRaw X).Q = X.H.toCutGraph.Q₀ := by
      rw [CutGraph.Q₀_eq]
      change 2 ^ 32 * (X.H.κ * (X.H.κ * X.H.κ)) * X.H.rounds = 2 ^ 32 * X.H.κ ^ 3 * X.H.rounds
      ring
    rw [h5, h6] at h4
    rw [Nat.zero_add]
    exact h4.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-! ## Pairing -/

/-- The input of the pairing as it is stored: a round (Definition 8.10) and its flow. -/
structure PairInput where
  /-- The graph `H`. -/
  H : CutInput
  /-- The partitions `𝒫_1, …, 𝒫_i`. -/
  parts : List (Setoid (Fin H.G.n))
  /-- The candidates. -/
  cand : Setoid (Fin H.G.n)
  /-- Whether a vertex is on the left side. -/
  isLeft : List Bool
  /-- The flow of the round. -/
  flow : SplitOutput

namespace PairInput

/-- The side of a vertex. -/
def side (X : PairInput) (v : Fin X.H.G.n) : Bool :=
  X.isLeft.getD v false

/-- The split of the round. -/
noncomputable def toSplitData (X : PairInput) : SplitData (Fin X.H.G.n) :=
  roundData X.H.toCutGraph (partitionAt X.parts) X.parts.length X.cand X.side

/-- The assumptions of Lemma 8.15. -/
structure IsValid (X : PairInput) : Prop where
  /-- What Definition 8.1 assumes. -/
  H : X.H.IsValid
  /-- The partitions are as in Definition 8.4. -/
  parts : IsSequence X.H.toCutGraph (partitionAt X.parts) X.parts.length
  /-- One side for each vertex. -/
  isLeft_length : X.isLeft.length = X.H.G.n
  /-- The flow is one of Lemma 8.7. -/
  flow : ∃ f, X.toSplitData.IsSplit X.H.toCutGraph f ∧ X.flow.Stores X.H X.toSplitData f

/-- How the input is stored. -/
noncomputable def layout : Layout PairInput :=
  (CutInput.layout.prod (Layout.nat.list.list.prod (Layout.nat.list.prod (Layout.bool.list.prod
    SplitOutput.layout)))).comap fun X =>
    (X.H, X.parts.map blockList, blockList X.cand, X.isLeft, X.flow)

end PairInput

/-- The entry `J_{vv'}` of a matrix that is stored by rows. Row `v` is a list of pairs of a vertex `v'` and
the amount `J_{vv'}` in units of `2^(-64 κ) / (2 R)`. -/
noncomputable def pairEntry (H : CutInput) (rows : List (List (ℕ × ℕ))) (v v' : Fin H.G.n) : ℝ :=
  (((rows.getD v []).filter fun a => a.1 = (v' : ℕ)).map fun a => (a.2 : ℝ)).sum *
    (2 ^ (64 * H.κ) * (2 * H.toCutGraph.R) : ℝ)⁻¹

namespace PairProgram

/-- The numbers that store the input. -/
noncomputable def raw (X : PairInput) : Raw :=
  ((X.H.κ, X.H.rounds, (X.H.G.n, X.H.G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))), X.H.w),
    X.parts.map blockList, blockList X.cand, X.isLeft,
    X.flow.edge, X.flow.links, X.flow.left, X.flow.right, X.flow.low)

theorem getD_eq {α : Type*} {l : List α} {k : ℕ} {a : α} (h : k < l.length) : l.getD k a = l[k] := by
  simp [List.getD, h]

/-- A program for `F` is a program for `F ∘ g` on inputs `y` that are stored as `g y`. -/
theorem computes_comap {X Y Z : Type} {A : Layout X} {B : Layout Z} {F : X → Z} {dom : X → Prop}
    {size time : X → ℕ} (h : Computes A B F dom size time) (g : Y → X) :
    Computes (A.comap g) B (fun y => F (g y)) (fun y => dom (g y)) (fun y => size (g y))
      fun y => time (g y) := by
  obtain ⟨p, C, work, hp, hrun⟩ := h
  exact ⟨p, C, work, hp.consequence (fun _ _ _ _ _ ⟨y, h1, h2, h3⟩ => ⟨g y, h1, h2, h3⟩)
      fun _ _ => le_rfl,
    fun y v s w h1 h2 h3 => hrun (g y) v s w h1 h2 h3⟩

/-- Two vertices lie in the same block when the lists have the same entry for them. -/
theorem blockList_iff {n : ℕ} (P : Setoid (Fin n)) (v v' : Fin n) :
    (blockList P).getD v 0 = (blockList P).getD v' 0 ↔ P v v' := by
  classical
  have key : ∀ v : Fin n, ∃ u : Fin n, (u : ℕ) = (blockList P).getD v 0 ∧ P v u := fun v => by
    have h : (blockList P).getD v 0 = Nat.find (p := fun a => ∃ v' : Fin n, (v' : ℕ) = a ∧ P v v')
        ⟨v, v, rfl, P.refl v⟩ := by
      unfold blockList
      rw [getD_eq (by rw [List.length_ofFn]; exact v.isLt), List.getElem_ofFn]
    rw [h]
    exact Nat.find_spec (p := fun a => ∃ v' : Fin n, (v' : ℕ) = a ∧ P v v') ⟨v, v, rfl, P.refl v⟩
  constructor
  · intro h
    obtain ⟨u, hu, h1⟩ := key v
    obtain ⟨u', hu', h2⟩ := key v'
    have : u = u' := Fin.ext (by rw [hu, hu', h])
    subst this
    exact P.trans' h1 (P.symm' h2)
  · intro h
    unfold blockList
    rw [getD_eq (by rw [List.length_ofFn]; exact v.isLt),
      getD_eq (by rw [List.length_ofFn]; exact v'.isLt),
      List.getElem_ofFn, List.getElem_ofFn]
    have e : (fun a => ∃ u : Fin n, (u : ℕ) = a ∧ P v u) = fun a => ∃ u : Fin n, (u : ℕ) = a ∧ P v' u := by
      funext a
      exact propext (exists_congr fun u => and_congr_right fun _ =>
        ⟨fun q => P.trans' (P.symm' h) q, fun q => P.trans' h q⟩)
    simp only [Fin.eta, e]

/-- The numbers store the input. -/
theorem raw_reads {X : PairInput} (hX : X.IsValid) {f : SplitFlow (Fin X.H.G.n) (Fin X.H.G.m)}
    (h : X.flow.Stores X.H X.toSplitData f) :
    ∃ node, Reads X.H.G X.H.toCutGraph (partitionAt X.parts) X.parts.length X.toSplitData f node (raw X) := by
  obtain ⟨node, l1, l2, -, l3, l4, l5⟩ := h.links
  have hne : X.parts.length - 1 < X.parts.length := by
    have := hX.parts.i_range.1; omega
  refine ⟨node, ?_⟩
  exact
    { graph := rfl
      κ := rfl
      rounds := rfl
      n := rfl
      edges := rfl
      w_length := hX.H.w_length
      w := fun _ => rfl
      parts_length := List.length_map _
      part_length := fun Q hQ => by
        obtain ⟨P, -, rfl⟩ := List.mem_map.1 (show Q ∈ X.parts.map blockList from hQ)
        exact List.length_ofFn
      blk := fun v v' => by
        have e : (raw X).parts.getD ((raw X).parts.length - 1) [] =
            blockList (partitionAt X.parts X.parts.length) := by
          change (X.parts.map blockList).getD ((X.parts.map blockList).length - 1) [] = _
          unfold partitionAt
          rw [List.length_map, getD_eq (by rw [List.length_map]; exact hne),
            List.getElem_map, getD_eq hne]
        unfold Raw.blk
        rw [e]
        exact blockList_iff _ v v'
      edge_length := h.edge_length
      edge := h.edge
      left_length := h.left_length
      left := h.left
      right_length := h.right_length
      right := h.right
      low_length := by have := h.low_length; change X.H.G.n ≤ X.flow.low.length; omega
      low := h.low
      node_single := l1
      node_inj := l2
      links_nodup := l3
      links := l4
      links_all := l5 }

theorem raw_good {X : PairInput} (hX : X.IsValid) : Good (raw X) := by
  obtain ⟨f, hf, h⟩ := hX.flow
  obtain ⟨node, hr⟩ := raw_reads hX h
  exact hr.good hX.H.cutGraph hX.parts hf

/-- The graph has a vertex, so `σ + 1 ≤ 2 σ`. -/
theorem raw_size {X : PairInput} (hX : X.IsValid) : (raw X).σ ≤ 2 * X.H.size := by
  have h := hX.H.cutGraph.two_le
  rw [Fintype.card_fin] at h
  have e : (raw X).σ = X.H.G.n + (X.H.G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))).length + 1 := rfl
  rw [e, List.length_map]
  change _ ≤ 2 * (X.H.G.n + X.H.G.edges.length)
  omega

theorem raw_time {X : PairInput} (hX : X.IsValid) :
    (raw X).time ≤ 8 * (X.H.size * X.H.κ * X.H.κ + 1) := by
  have h : 32 ≤ X.H.κ := hX.H.cutGraph.κ_ge
  have h1 : (raw X).κ + 1 ≤ 2 * X.H.κ := by change X.H.κ + 1 ≤ _; omega
  calc (raw X).time ≤ 2 * X.H.size * (2 * X.H.κ) * (2 * X.H.κ) :=
        Nat.mul_le_mul (Nat.mul_le_mul (raw_size hX) h1) h1
    _ = 8 * (X.H.size * X.H.κ * X.H.κ) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

end PairProgram

/-- **Lemma 8.15** (Pairing). One program computes from the flow of a round a matrix `J` with the properties
(a) to (d), whose entries are multiples of `2^(-64 κ) / (2 R)`, and `O(σ)` of them are nonzero. It takes
`O(σ κ)` steps, "where a step changes a constant number of list entries". A step takes `O(κ)` word
operations, since the lists are kept in search trees. The entries of a row are sorted by the vertices. -/
theorem lemma_8_15_program : ∃ (F : PairInput → List (List (ℕ × ℕ))) (c : ℕ),
    (∀ X, X.IsValid →
      (∀ f, X.toSplitData.IsSplit X.H.toCutGraph f → X.flow.Stores X.H X.toSplitData f →
        IsPairing X.H.toCutGraph (partitionAt X.parts) X.parts.length X.cand X.side f
          (pairEntry X.H (F X))) ∧
      (F X).length = X.H.G.n ∧
      (∀ row ∈ F X, (row.map Prod.fst).Pairwise (· < ·) ∧ ∀ a ∈ row, a.1 < X.H.G.n ∧ 0 < a.2) ∧
      ((F X).map List.length).sum ≤ c * X.H.size) ∧
    Computes PairInput.layout (Layout.nat.prod .nat).list.list F PairInput.IsValid (fun X => X.H.κ)
      (fun X => X.H.size * X.H.κ * X.H.κ) := by
  refine ⟨fun X => PairProgram.pairRows (PairProgram.raw X), 14, fun X hX => ?_, ?_⟩
  · obtain ⟨f₀, hf₀, h₀⟩ := hX.flow
    obtain ⟨node₀, hr₀⟩ := PairProgram.raw_reads hX h₀
    obtain ⟨-, h2, h3⟩ := PairProgram.pairRows_spec hr₀ hX.H.cutGraph hX.parts hf₀
    refine ⟨fun f hf h => ?_, h2, h3, ?_⟩
    · obtain ⟨node, hr⟩ := PairProgram.raw_reads hX h
      exact (PairProgram.pairRows_spec hr hX.H.cutGraph hX.parts hf).1
    · have h4 := PairProgram.pairRows_count (PairProgram.raw_good hX)
      have h5 := PairProgram.raw_size hX
      change ((PairProgram.pairRows (PairProgram.raw X)).map List.length).sum ≤ _
      omega
  · have h : Computes PairInput.layout (Layout.nat.prod .nat).list.list
        (fun X => PairProgram.pairRows (PairProgram.raw X)) (fun X => PairProgram.Good (PairProgram.raw X))
        (fun X => (PairProgram.raw X).κ) (fun X => (PairProgram.raw X).time) :=
      PairProgram.computes_comap PairProgram.pairRows_log PairProgram.raw
    exact h.weaken 8 (fun _ hX => PairProgram.raw_good hX) (fun _ _ => rfl)
      (fun X _ => by change X.H.κ ≤ _; omega) fun _ hX => PairProgram.raw_time hX

/-! ## The cut tree -/

/-- The number of random bits of Algorithm 6: at most `κ` transitions of `m` rounds with `128 κ` bits. -/
def treeBits (X : CutInput) : ℕ :=
  128 * X.rounds * X.κ ^ 2

/-- The random numbers that Algorithm 6 makes from a list of bits. Round `r` of the transition from `𝒫_i`
uses the `128 κ` bits from position `(i m + r) 128 κ` on. -/
def outcomeOfBits {V E : Type*} [Fintype V] [Fintype E] (H : CutGraph V E) (β : List Bool) : Outcome H :=
  fun i r => ⟨Nat.ofBits fun b : Fin (128 * H.κ) => β.getD ((i * H.m + r) * (128 * H.κ) + b) false,
    Nat.ofBits_lt_two_pow _⟩

/-- `out` stores the tree `T`: the nodes have numbers, and the leaf of `v` has the number `v`. Entry `x` is
the number of the parent of node `x`, and `none` for the root. -/
def StoresTree {n : ℕ} (T : CutTree (Fin n)) (out : List (Option ℕ)) : Prop :=
  ∃ num : T.Node ≃ Fin out.length, (∀ v, (num (T.leaf v) : ℕ) = v) ∧
    ∀ x, out[num x] = (T.parent x).map fun x' => (num x' : ℕ)

/-! ### Helpers for Lemma 8.29

The files `Program/Section8/Tree….lean` prove the lemma for a tuple `Ctx` instead of `CutInput`, and for two
programs `Subroutines` that stand for Lemmas 8.7 and 8.15. Here both are put in. -/

namespace TreeProgram

/-- The tuple as an input of Section 8. -/
def toInput (c : Ctx) : CutInput := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

/-- The input of Section 8 as a tuple. -/
def ofInput (X : CutInput) : Ctx := (X.κ, X.rounds, X.G, X.w)

theorem Ctx.Ok.toInput {c : Ctx} (hc : c.Ok) : (toInput c).IsValid := ⟨hc.valid, hc.length⟩

/-- The partition with the given labels. -/
def ofLabels (n : ℕ) (l : List ℕ) : Setoid (Fin n) := Setoid.ker fun v : Fin n => l.getD v 0

theorem ofLabels_labels {n : ℕ} (P : Setoid (Fin n)) : ofLabels n (labels P) = P :=
  Setoid.ext fun v u => labels_eq_iff P v u

theorem map_ofLabels {n : ℕ} (l : List (Setoid (Fin n))) : (l.map labels).map (ofLabels n) = l := by
  rw [List.map_map]
  exact (List.map_congr_left fun P _ => ofLabels_labels P).trans (List.map_id l)

/-- The input of Lemma 8.7. -/
def toSplitInput (x : SplitIn) : SplitInput :=
  ⟨toInput x.1, x.2.1.map (ofLabels x.1.n), ofLabels x.1.n x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

theorem toSplitInput_eq (c : Ctx) (l : List (Setoid (Fin c.n))) (cand : Setoid (Fin c.n)) (τ : ℕ)
    (νL νR : List ℕ) :
    toSplitInput (c, l.map labels, labels cand, τ, νL, νR) = ⟨toInput c, l, cand, τ, νL, νR⟩ :=
  congrArg₂ (fun p q => (⟨toInput c, p, q, τ, νL, νR⟩ : SplitInput)) (map_ofLabels l) (ofLabels_labels cand)

/-- The stored input of the pairing. -/
abbrev PairIn : Type := Ctx × List (List ℕ) × List ℕ × List Bool × SplitOutput

/-- The input of Lemma 8.15. -/
def toPairInput (x : PairIn) : PairInput :=
  ⟨toInput x.1, x.2.1.map (ofLabels x.1.n), ofLabels x.1.n x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩

theorem toPairInput_eq (c : Ctx) (l : List (Setoid (Fin c.n))) (cand : Setoid (Fin c.n)) (isLeft : List Bool)
    (out : SplitOutput) :
    toPairInput (c, l.map labels, labels cand, isLeft, out) = ⟨toInput c, l, cand, isLeft, out⟩ :=
  congrArg₂ (fun p q => (⟨toInput c, p, q, isLeft, out⟩ : PairInput)) (map_ofLabels l) (ofLabels_labels cand)

theorem splitDom_isValid {x : SplitIn} (hx : SplitDom x) :
    (toSplitInput x).IsValid ∧ (toSplitInput x).parts.map blockList = x.2.1 ∧
      blockList (toSplitInput x).cand = x.2.2.1 := by
  obtain ⟨hc, l, cand, h1, h2, h3, h4, h5⟩ := hx
  have h : toSplitInput x = ⟨toInput x.1, l, cand, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩ := by
    refine Eq.trans ?_ (toSplitInput_eq x.1 l cand x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    rw [← h1, ← h2]
  rw [h, h1, h2]
  exact ⟨⟨hc.toInput, h3, h4, h5⟩, rfl, rfl⟩

/-- The program of Lemma 8.7 on tuples. -/
theorem computes_split_of {F : SplitInput → SplitOutput}
    (h : Computes SplitInput.layout SplitOutput.layout F SplitInput.IsValid (fun X => X.H.κ)
      fun X => X.H.size * X.H.κ ^ 3 * X.H.toCutGraph.Q₀) :
    Computes splitLayout SplitOutput.layout (fun x => F (toSplitInput x)) SplitDom (fun x => x.1.κ)
      fun x => budget x.1 :=
  app (F := toSplitInput) 1 h
    (relabel (A' := SplitInput.layout) (B := splitLayout) toSplitInput rfl self fun x hx v s hv => by
      obtain ⟨-, h1, h2⟩ := splitDom_isValid hx
      change splitLayout.Holds (x.1, (toSplitInput x).parts.map blockList, blockList (toSplitInput x).cand,
        x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2) v s
      rw [h1, h2]
      exact hv)
    (fun _ hx => (splitDom_isValid hx).1) (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl

/-- The inputs of the pairing. -/
def PairDom (x : PairIn) : Prop :=
  x.1.Ok ∧ ∃ (l : List (Setoid (Fin x.1.n))) (cand : Setoid (Fin x.1.n)),
    x.2.1 = l.map labels ∧ x.2.2.1 = labels cand ∧ IsSequence x.1.graph (partAt l) l.length ∧
    x.2.2.2.1.length = x.1.n ∧ ∃ f,
      (roundData x.1.graph (partAt l) l.length cand fun v => x.2.2.2.1.getD v false).IsSplit x.1.graph f ∧
      x.2.2.2.2.Stores (toInput x.1)
        (roundData x.1.graph (partAt l) l.length cand fun v => x.2.2.2.1.getD v false) f

theorem pairDom_isValid {x : PairIn} (hx : PairDom x) :
    (toPairInput x).IsValid ∧ (toPairInput x).parts.map blockList = x.2.1 ∧
      blockList (toPairInput x).cand = x.2.2.1 := by
  obtain ⟨hc, l, cand, h1, h2, h3, h4, h5⟩ := hx
  have h : toPairInput x = ⟨toInput x.1, l, cand, x.2.2.2.1, x.2.2.2.2⟩ := by
    refine Eq.trans ?_ (toPairInput_eq x.1 l cand x.2.2.2.1 x.2.2.2.2)
    rw [← h1, ← h2]
  rw [h, h1, h2]
  exact ⟨⟨hc.toInput, h3, h4, h5⟩, rfl, rfl⟩

/-- How the input of the pairing is stored. -/
def pairLayout : Layout PairIn :=
  Ctx.layout.prod (Layout.nat.list.list.prod (Layout.nat.list.prod (Layout.bool.list.prod
    SplitOutput.layout)))

/-- The program of Lemma 8.15 on tuples. -/
theorem computes_pair_of {F : PairInput → List (List (ℕ × ℕ))}
    (h : Computes PairInput.layout (Layout.nat.prod .nat).list.list F PairInput.IsValid (fun X => X.H.κ)
      fun X => X.H.size * X.H.κ * X.H.κ) :
    Computes pairLayout (Layout.nat.prod .nat).list.list (fun x => F (toPairInput x)) PairDom
      (fun x => x.1.κ) fun x => budget x.1 :=
  app (F := toPairInput) 1 h
    (relabel (A' := PairInput.layout) (B := pairLayout) toPairInput rfl self fun x hx v s hv => by
      obtain ⟨-, h1, h2⟩ := pairDom_isValid hx
      change pairLayout.Holds (x.1, (toPairInput x).parts.map blockList, blockList (toPairInput x).cand,
        x.2.2.2.1, x.2.2.2.2) v s
      rw [h1, h2]
      exact hv)
    (fun _ hx => (pairDom_isValid hx).1) (fun _ _ => le_mul_succ _ le_rfl) fun x hx => by
      have h1 : x.1.κ ^ 2 ≤ x.1.κ ^ 3 := hx.1.sq_le_cube
      have h2 : (x.1.n + x.1.e) * x.1.κ * x.1.κ ≤ x.1.base := by
        rw [Nat.mul_assoc, ← pow_two]
        exact Nat.mul_le_mul_left _ h1
      have h3 := base_le_budget hx.1
      change (x.1.n + x.1.e) * x.1.κ * x.1.κ ≤ _
      omega

theorem computes_low_of : Computes SplitOutput.layout Layout.bool.list SplitOutput.low (fun _ => True)
    (fun _ => 0) fun _ => 0 :=
  snd (snd (snd (snd (relabel (B := SplitOutput.layout)
    (A' := Layout.int.list.prod ((Layout.nat.prod (Layout.nat.prod .int)).list.prod (Layout.int.list.prod
      (Layout.int.list.prod Layout.bool.list))))
    (fun X : SplitOutput => (X.edge, X.links, X.left, X.right, X.low)) rfl self fun _ _ _ _ h => h))))

/-- The two programs of Lemmas 8.7 and 8.15. -/
theorem exists_subroutines : Nonempty (Subroutines SplitOutput) := by
  obtain ⟨F, hF, hFc⟩ := lemma_8_7_program
  obtain ⟨G, C, hG, hGc⟩ := lemma_8_15_program
  exact ⟨{
    outLayout := SplitOutput.layout
    split := fun x => F (toSplitInput x)
    low := SplitOutput.low
    pair := fun x => G (toPairInput x)
    Stores := fun c S f out => out.Stores (toInput c) S f
    C := C
    low_spec := fun c S f out h =>
      ⟨(Nat.le_mul_of_pos_left c.n two_pos).trans_eq h.low_length.symm, h.low⟩
    split_spec := fun c l cand τ νL νR hc hS hL hR => by
      rw [toSplitInput_eq]
      exact hF ⟨toInput c, l, cand, τ, νL, νR⟩ ⟨hc.toInput, hS, hL, hR⟩
    pair_spec := fun c l cand isLeft out f hc hP hl hf hs => by
      rw [toPairInput_eq]
      obtain ⟨h1, h2⟩ := hG ⟨toInput c, l, cand, isLeft, out⟩ ⟨hc.toInput, hP, hl, f, hf, hs⟩
      exact ⟨h1 f hf hs, h2⟩
    computes_split := computes_split_of hFc
    computes_low := computes_low_of
    computes_pair := computes_pair_of hGc }⟩

/-- Both ways to read random numbers from the bits agree. -/
theorem outcome_eq (X : CutInput) (hX : X.IsValid) {β : List Bool} (hβ : β.length = treeBits X) :
    outcomeOfBits X.toCutGraph β = outcome (ofInput X) β := by
  funext i r
  refine Fin.ext (number_take β _ _ ?_).symm
  have hi : (i : ℕ) < X.κ := i.2.trans_le hX.cutGraph.κ₀_le
  exact (bits_le_length (c := ofInput X) hi r.2).trans_eq hβ.symm

end TreeProgram

/-- **Lemma 8.29.** One program is an implementation of Algorithms 6 and 7: there are choices `𝓡` as in
Lemmas 8.7 and 8.15, such that for all random bits its output is the output of Algorithm 6 with these
choices. By `lemma_8_29_tree` it is a cut tree in which every node with children has at least two of them and
every leaf has at most `κ₀` nonroot nodes above it. The program takes `O(m σ κ⁴ Q₀)` word operations on
words of `Ω(κ)` bits and uses at most `128 m κ²` random bits. -/
theorem lemma_8_29 : ∃ F : CutInput × List Bool → List (Option ℕ),
    (∀ X, X.IsValid → ∃ 𝓡 : TreeRules X.toCutGraph, 𝓡.IsValid ∧
      ∀ β, β.length = treeBits X → ∃ T : CutTree (Fin X.G.n),
        𝓡.IsOutput (outcomeOfBits X.toCutGraph β) T ∧ StoresTree T (F (X, β))) ∧
    Computes (CutInput.layout.prod .bits) Layout.nat.option.list F
      (fun x => x.1.IsValid ∧ x.2.length = treeBits x.1) (fun x => x.1.κ)
      (fun x => x.1.rounds * x.1.size * x.1.κ ^ 4 * x.1.toCutGraph.Q₀) := by
  obtain ⟨B⟩ := TreeProgram.exists_subroutines
  refine ⟨fun x => TreeProgram.treeL B (TreeProgram.ofInput x.1, x.2), fun X hX => ?_, ?_⟩
  · have hc : (TreeProgram.ofInput X).Ok := ⟨hX.cutGraph, hX.w_length⟩
    have h0 : 0 < (TreeProgram.ofInput X).n := by have := hc.two_le; omega
    refine ⟨TreeProgram.rules B (TreeProgram.ofInput X) h0, TreeProgram.rules_isValid B _ hc h0,
      fun β hβ => ?_⟩
    rw [TreeProgram.outcome_eq X hX hβ]
    exact TreeProgram.treeL_spec B _ hc h0 β
  · refine TreeProgram.app (F := fun x : CutInput × List Bool => (TreeProgram.ofInput x.1, x.2)) 1
      (TreeProgram.computes_treeL B) (TreeProgram.relabel
        (A' := TreeProgram.Ctx.layout.prod Layout.bool.list) (B := CutInput.layout.prod .bits)
        (fun x : CutInput × List Bool => (TreeProgram.ofInput x.1, x.2)) rfl TreeProgram.self
        fun _ _ _ _ h => h)
      (fun x hx => ⟨⟨hx.1.cutGraph, hx.1.w_length⟩, hx.2⟩) (fun _ _ => TreeProgram.le_mul_succ _ le_rfl)
      fun x _ => ?_
    have h : x.1.κ * (x.1.rounds * ((x.1.G.n + x.1.G.m) * x.1.κ ^ 3 * x.1.toCutGraph.Q₀)) =
        x.1.rounds * (x.1.G.n + x.1.G.m) * x.1.κ ^ 4 * x.1.toCutGraph.Q₀ := by ring
    exact h.le.trans (TreeProgram.le_mul_succ _ le_rfl)

end MinCostFlowRandomizedNearLinear
