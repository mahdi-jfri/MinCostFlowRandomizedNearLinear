module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_12
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_15.Walks

/-!
# From the flow of a round to records between terminals

The parts "Pairs" and "Unmarked vertices" of the proof of Lemma 8.15. The hub is cut into one terminal
`inr v` for each spoke. A node `C` of the network is `inl C`. `exists_terminal_records` gives the records
that remain when all nodes are eliminated.

Every record stands for a walk in `splitGraph`, the network with its flow. What we need about the remaining records
comes from their walks: every walk stays in one candidate (`walk_same_cand`), no walk goes from a high to a
low node (`walk_low`), and the cost of the records follows from the triangle inequality along every walk
(`cost_le`).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open scoped Classical
open FlowRecord Lemma8_15

variable {V E : Type*} [Fintype V] [Fintype E]

namespace SplitData

variable {H : CutGraph V E} {S : SplitData V}

theorem nodes_same_cand {C : Finset V} (hC : C ∈ S.nodes) {v v' : V} (hv : v ∈ C) (hv' : v' ∈ C) :
    S.cand v v' := by
  obtain ⟨j, x, _, _, rfl⟩ := mem_nodes.1 hC
  exact S.cand.trans (S.cand.symm (mem_block.1 (Finset.mem_inter.1 hv).2))
    (mem_block.1 (Finset.mem_inter.1 hv').2)

theorem nonempty_of_mem_nodes {C : Finset V} (hC : C ∈ S.nodes) : C.Nonempty := by
  obtain ⟨j, x, _, _, rfl⟩ := mem_nodes.1 hC
  exact ⟨x, self_mem_trace j x⟩

end SplitData

section Terminals

variable {H : CutGraph V E} {P : ℕ → Setoid V} {i : ℕ} {cand : Setoid V} {isLeft : V → Bool}
  {f : SplitFlow V E}

/-- The amount that the spoke of `v` brings into `v`, with a sign. In a round one of the two terms is
zero, since `v` has at most one spoke. -/
noncomputable def spoke (f : SplitFlow V E) (v : V) : ℝ :=
  f.left v - f.right v

/-- What we know about the spoke of `v`. -/
structure SpokeFacts (H : CutGraph V E) (P : Setoid V) (isLeft : V → Bool) (f : SplitFlow V E)
    (v : V) : Prop where
  abs_le : |spoke f v| ≤ 5 / 4 * H.crossing P v
  high_left : isLeft v = true → ¬f.low {v} → 3 / 4 * (H.crossing P v : ℝ) ≤ spoke f v
  low_right : isLeft v = false → f.low {v} → 3 / 4 * (H.crossing P v : ℝ) ≤ -spoke f v

theorem spokeFacts (hf : (roundData H P i cand isLeft).IsSplit H f) (v : V) :
    SpokeFacts H (P i) isLeft f v := by
  obtain ⟨h1, h2⟩ := hf.spoke_le v
  have h3 := hf.left_ge v
  have h4 := hf.right_ge v
  unfold roundData at h1 h2 h3 h4
  have hs : spoke f v = f.left v - f.right v := rfl
  cases h : isLeft v
  · simp only [h, Bool.false_eq_true, ite_false, Nat.cast_zero, mul_zero] at h1 h2 h3 h4
    have h0 := abs_nonpos_iff.1 h1
    refine ⟨by rw [hs, h0, zero_sub, abs_neg]; exact h2, by simp [h], fun _ hl => ?_⟩
    rw [hs, h0]; linarith [h4 hl]
  · simp only [h, ite_true, Nat.cast_zero, mul_zero] at h1 h2 h3 h4
    have h0 := abs_nonpos_iff.1 h2
    refine ⟨by rw [hs, h0, sub_zero]; exact h1, fun _ hl => ?_, by simp [h]⟩
    rw [hs, h0]; linarith [h3 hl]

omit [Fintype V] in
theorem SpokeFacts.pos {P : Setoid V} {v : V} (h : SpokeFacts H P isLeft f v) (hs : spoke f v ≠ 0) :
    0 < H.crossing P v := by
  by_contra h0
  have h1 : H.crossing P v = 0 := by omega
  have h2 := h.abs_le
  rw [h1, Nat.cast_zero, mul_zero] at h2
  exact hs (abs_nonpos_iff.1 h2)

/-- The leaf set of a node, and `{v}` for the terminal of `v`. -/
def leafSet : Finset V ⊕ V → Finset V
  | .inl C => C
  | .inr v => {v}

/-- Only sources have outgoing records. -/
def CanSend (S : SplitData V) (f : SplitFlow V E) : Finset V ⊕ V → Prop
  | .inl C => C ∈ S.nodes
  | .inr v => 0 < spoke f v

/-- Only sinks have incoming records. -/
def CanReceive (S : SplitData V) (f : SplitFlow V E) : Finset V ⊕ V → Prop
  | .inl C => C ∈ S.nodes
  | .inr v => spoke f v < 0

/-- What a walk in the network gives for its two ends: it starts at a node or a source, it ends at a node or
a sink, it stays in one candidate, and it does not go from a high to a low node. -/
def WalkRel (S : SplitData V) (f : SplitFlow V E) (a b : Finset V ⊕ V) : Prop :=
  CanSend S f a ∧ CanReceive S f b ∧ (leafSet b).Nonempty ∧
    (∀ v ∈ leafSet a, ∀ v' ∈ leafSet b, S.cand v v') ∧ (f.low (leafSet b) → f.low (leafSet a))

/-- The records at the start: one for every edge, link and spoke with a nonzero amount. -/
noncomputable def firstRecords (H : CutGraph V E) (S : SplitData V) (f : SplitFlow V E) :
    Multiset (FlowRecord (Finset V ⊕ V)) :=
  ∑ e, ofArc (.inl {H.graph.src e}) (.inl {H.graph.tgt e}) (f.edge e) +
    ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C, ofArc (.inl C) (.inl C') (f.link C) +
    ∑ v, ofArc (.inr v) (.inl {v}) (spoke f v)

/-- The grid of the amounts of a flow. -/
noncomputable def flowGrid (H : CutGraph V E) : ℝ :=
  (2 ^ (64 * H.κ) * H.R : ℝ)⁻¹

namespace Lemma8_15

/-- An edge with a nonzero amount lies inside a candidate. -/
theorem edge_same_cand {S : SplitData V} (hf : S.IsSplit H f) {e : E} (h0 : f.edge e ≠ 0) :
    S.cand (H.graph.src e) (H.graph.tgt e) := by
  by_contra hc
  have := hf.edge_le e
  rw [SplitData.edgeCap, ite_eq_right hc, mul_zero] at this
  exact h0 (abs_nonpos_iff.1 this)

/-! ## The network as a graph with arcs -/

/-- The network with its flow. The arcs are the edges, the links, given by the two nodes `(C, C')`, and the
spokes. A pair that is not a link has amount zero, so no walk uses it. -/
noncomputable def splitGraph (H : CutGraph V E) (S : SplitData V) (f : SplitFlow V E) :
    FlowGraph (Finset V ⊕ V) (E ⊕ (Finset V × Finset V) ⊕ V) where
  src := Sum.elim (fun e => .inl {H.graph.src e}) (Sum.elim (fun p => .inl p.1) .inr)
  tgt := Sum.elim (fun e => .inl {H.graph.tgt e}) (Sum.elim (fun p => .inl p.2) fun v => .inl {v})
  amount := Sum.elim f.edge (Sum.elim (fun p => if S.IsParent p.2 p.1 then f.link p.1 else 0) (spoke f))

omit [Fintype E] in
/-- A sum over all pairs of sets that counts only the links. -/
theorem sum_links {M : Type*} [AddCommMonoid M] (S : SplitData V) (g : Finset V → Finset V → M)
    (hg : ∀ C C', ¬S.IsParent C' C → g C C' = 0) :
    ∑ p : Finset V × Finset V, g p.1 p.2 =
      ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C, g C C' := by
  rw [Fintype.sum_prod_type]
  symm
  refine (Finset.sum_congr rfl fun C _ => ?_).trans (Finset.sum_subset (Finset.subset_univ _) ?_)
  · refine Finset.sum_subset (Finset.subset_univ _) fun C' _ h => hg C C' fun h' => h ?_
    exact Finset.mem_filter.2 ⟨h'.2.1, h'⟩
  · exact fun C _ h => Finset.sum_eq_zero fun C' _ => hg C C' fun h' => h h'.1

/-- Without the walks, the first records are `firstRecords`. -/
theorem forget_first (H : CutGraph V E) (S : SplitData V) (f : SplitFlow V E) :
    forget (firstWalks (splitGraph H S f)) = firstRecords H S f := by
  have h := sum_links S (fun C C' => ofArc (Sum.inl C : Finset V ⊕ V) (.inl C')
    (if S.IsParent C' C then f.link C else 0)) fun C C' h => by simp [h, ofArc]
  rw [forget_firstWalks, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  refine congrArg₂ _ (congrArg₂ _ rfl (h.trans ?_)) rfl
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun C' hC' => ?_
  rw [ite_eq_left (Finset.mem_filter.1 hC').2]

/-- The properties of one arc, in the direction of the flow. An edge or link has its two ends in one
candidate. By Lemma 8.7(c) the flow between low and high nodes goes from low to high. -/
theorem arc_walkRel {S : SplitData V} (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i) (hf : S.IsSplit H f)
    {a : E ⊕ (Finset V × Finset V) ⊕ V} (h0 : (splitGraph H S f).amount a ≠ 0) :
    (leafSet ((splitGraph H S f).start a)).Nonempty ∧
      WalkRel S f ((splitGraph H S f).start a) ((splitGraph H S f).stop a) := by
  have hnode : ∀ v, {v} ∈ S.nodes := SplitData.singleton_mem_nodes h1 hi
  refine FlowGraph.start_stop (p := fun x y => (leafSet x).Nonempty ∧ WalkRel S f x y) h0 ?_ ?_ <;>
    rcases a with e | ⟨C, C'⟩ | v <;> intro h
  · -- An edge, with the flow.
    have h : 0 < f.edge e := h
    refine ⟨Finset.singleton_nonempty _, hnode _, hnode _, Finset.singleton_nonempty _, ?_, fun hl => ?_⟩
    · intro v hv v' hv'
      rw [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 hv']
      exact edge_same_cand hf h.ne'
    · by_contra hh
      have := (hf.edge_ge e).2 hh hl
      linarith [SplitData.edgeCap_nonneg (H := H) (S := S) e]
  · -- A link, with the flow.
    by_cases hpar : S.IsParent C' C
    · have h : 0 < f.link C := by simpa [splitGraph, hpar] using h
      refine ⟨SplitData.nonempty_of_mem_nodes hpar.1, hpar.1, hpar.2.1,
        SplitData.nonempty_of_mem_nodes hpar.2.1, ?_, fun hl => ?_⟩
      · exact fun v hv v' hv' => SplitData.nodes_same_cand hpar.2.1 (hpar.2.2.1.1 hv) hv'
      · by_contra hh
        have := (hf.link_ge C C' hpar).2 hh hl
        linarith [SplitData.linkCap_nonneg (H := H) (S := S) C]
    · exact absurd (by simp [splitGraph, hpar]) h0
  · -- The spoke of a source.
    refine ⟨Finset.singleton_nonempty _, h, hnode v, Finset.singleton_nonempty _, ?_, id⟩
    intro x hx y hy
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
  · -- An edge, against the flow.
    have h : f.edge e < 0 := h
    refine ⟨Finset.singleton_nonempty _, hnode _, hnode _, Finset.singleton_nonempty _, ?_, fun hl => ?_⟩
    · intro v hv v' hv'
      rw [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 hv']
      exact S.cand.symm (edge_same_cand hf h.ne)
    · by_contra hh
      have := (hf.edge_ge e).1 hl hh
      linarith [SplitData.edgeCap_nonneg (H := H) (S := S) e]
  · -- A link, against the flow.
    by_cases hpar : S.IsParent C' C
    · have h : f.link C < 0 := by simpa [splitGraph, hpar] using h
      refine ⟨SplitData.nonempty_of_mem_nodes hpar.2.1, hpar.2.1, hpar.1,
        SplitData.nonempty_of_mem_nodes hpar.1, ?_, fun hl => ?_⟩
      · exact fun v hv v' hv' => SplitData.nodes_same_cand hpar.2.1 hv (hpar.2.2.1.1 hv')
      · by_contra hh
        have := (hf.link_ge C C' hpar).1 hl hh
        linarith [SplitData.linkCap_nonneg (H := H) (S := S) C]
    · exact absurd (by simp [splitGraph, hpar]) h0
  · -- The spoke of a sink.
    refine ⟨Finset.singleton_nonempty _, hnode v, h, Finset.singleton_nonempty _, ?_, id⟩
    intro x hx y hy
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]

/-! ## The walks in the network -/

section Walks

variable {S : SplitData V} (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i) (hf : S.IsSplit H f)
  {x y : Finset V ⊕ V} {l : List (E ⊕ (Finset V × Finset V) ⊕ V)}

include h1 hi hf

/-- "The network without the hub has no connection between different candidates, so each walk stays in one
candidate": every node that the walk reaches lies in the candidate of its first end. -/
theorem walk_same_cand (h : (splitGraph H S f).IsWalk x l y) :
    ∀ a ∈ l, ∀ v ∈ leafSet x, ∀ v' ∈ leafSet ((splitGraph H S f).stop a), S.cand v v' := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h0, rfl, h2⟩ := h
    obtain ⟨-, -, -, ⟨u, hu⟩, hcand, -⟩ := arc_walkRel h1 hi hf h0
    intro a ha v hv v' hv'
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hcand v hv v' hv'
    · exact S.cand.trans (hcand v hv u hu) (ih h2 a ha u hu v' hv')

/-- "Flow between low and high nodes goes from low to high. So no walk goes from a high to a low node": if the
walk reaches a low node, then its first end is low. -/
theorem walk_low (h : (splitGraph H S f).IsWalk x l y) :
    ∀ a ∈ l, f.low (leafSet ((splitGraph H S f).stop a)) → f.low (leafSet x) := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h0, rfl, h2⟩ := h
    obtain ⟨-, -, -, -, -, hlow⟩ := arc_walkRel h1 hi hf h0
    intro a ha hl
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hlow hl
    · exact hlow (ih h2 a ha hl)

/-- The two ends of a walk. It leaves its first end and reaches its last end along the flow, so a terminal at
the first end is a source and a terminal at the last end is a sink. -/
theorem walk_walkRel (h : (splitGraph H S f).IsWalk x l y) (hne : x ≠ y) : WalkRel S f x y := by
  obtain ⟨a, _, ha, hx⟩ := h.exists_start hne
  obtain ⟨b, hb, hb0, hy⟩ := h.exists_stop hne
  have hcand := walk_same_cand h1 hi hf h b hb
  have hlow := walk_low h1 hi hf h b hb
  obtain ⟨-, hsend, -⟩ := arc_walkRel h1 hi hf ha
  obtain ⟨-, -, hrec, hnon, -⟩ := arc_walkRel h1 hi hf hb0
  rw [hx] at hsend
  rw [hy] at hcand hlow hrec hnon
  exact ⟨hsend, hrec, hnon, hcand, hlow⟩

end Walks

/-- "By the triangle inequality along every walk and Lemma 8.7(a)", the cost of the records is at most
`5/4` times the variation in the network. -/
theorem cost_le {S : SplitData V} (hf : S.IsSplit H f)
    {W : Multiset (WalkRecord (Finset V ⊕ V) (E ⊕ (Finset V × Finset V) ⊕ V))}
    (hW : StandsForWalks (splitGraph H S f) W) (ζ : Finset V → ℝ) :
    total (fun a b => |Sum.elim ζ (fun v => ζ {v}) a - Sum.elim ζ (fun v => ζ {v}) b|) (forget W) ≤
      5 / 4 * S.networkVariation H (fun _ => True) ζ := by
  refine (hW.total_le _).trans ?_
  have h := sum_links S (fun C C' => |if S.IsParent C' C then f.link C else 0| * |ζ C - ζ C'|)
    fun C C' h => by simp [h]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  unfold SplitData.networkVariation
  simp only [splitGraph, Sum.elim_inl, Sum.elim_inr, sub_self, abs_zero, mul_zero,
    Finset.sum_const_zero, add_zero, and_true, Finset.filter_true]
  rw [h, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun C _ => ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf.edge_le e) (abs_nonneg _)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun C' hC' => ?_
    rw [← mul_assoc, ite_eq_left (Finset.mem_filter.1 hC').2]
    exact mul_le_mul_of_nonneg_right (hf.link_le C) (abs_nonneg _)

end Lemma8_15

/-- The first records have positive amounts on the grid and two different ends. -/
theorem firstRecords_isRecords (hH : H.IsValid) {S : SplitData V} (hf : S.IsSplit H f) :
    IsRecords (flowGrid H) (fun _ _ => True) (firstRecords H S f) := by
  have hof : ∀ {a b : Finset V ⊕ V} {α : ℝ}, a ≠ b → OnGrid (flowGrid H) α →
      IsRecords (flowGrid H) (fun _ _ => True) (ofArc a b α) := by
    intro a b α hne hg r hr
    rcases mem_ofArc hr with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨h, hne, hg, trivial⟩
    · obtain ⟨k, hk⟩ := hg
      exact ⟨neg_pos.2 h, hne.symm, ⟨-k, by rw [hk]; push_cast; ring⟩, trivial⟩
  intro r hr
  unfold firstRecords at hr
  simp only [Multiset.mem_add, Multiset.mem_sum, Finset.mem_univ, true_and] at hr
  rcases hr with (⟨e, hr⟩ | ⟨C, hC, C', hC', hr⟩) | ⟨v, hr⟩
  · exact hof (fun h => hH.ne e (Finset.singleton_injective (Sum.inl.inj h))) (hf.grid.1 e) r hr
  · exact hof (fun h => (Finset.mem_filter.1 hC').2.2.2.1.ne (Sum.inl.inj h)) (hf.grid.2.1 C) r hr
  · refine hof (by simp) ?_ r hr
    obtain ⟨⟨k, hk⟩, l, hl⟩ := hf.grid.2.2 v
    exact ⟨k - l, by rw [spoke, hk, hl]; unfold flowGrid; push_cast; ring⟩

/-- The net inflow of the first records, weighted by numbers that are `g` on the nodes and `t` at the
terminals. Inflow equals outflow at every node, so only the terminals count. -/
theorem firstRecords_net {S : SplitData V} (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i) (hf : S.IsSplit H f)
    (g : Finset V → ℝ) (t : V → ℝ) :
    total (fun a b => Sum.elim g t b - Sum.elim g t a) (firstRecords H S f) =
      -∑ v, spoke f v * t v := by
  have h := SplitData.sum_by_parts h1 hi hf g
  unfold firstRecords
  simp only [map_add, map_sum, total_ofArc_net, Sum.elim_inl, Sum.elim_inr]
  have e1 : ∑ e, f.edge e * (g {H.graph.tgt e} - g {H.graph.src e}) =
      -∑ e, f.edge e * (g {H.graph.src e} - g {H.graph.tgt e}) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C, f.link C * (g C' - g C) =
      -∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C, f.link C * (g C - g C') := by
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∑ v, spoke f v * (g {v} - t v) =
      -∑ v, (f.right v - f.left v) * g {v} - ∑ v, spoke f v * t v := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold spoke; ring
  rw [e1, e2, e3]
  linarith

/-- The records between terminals that remain when all nodes are eliminated. -/
structure IsTerminalRecords (H : CutGraph V E) (S : SplitData V) (f : SplitFlow V E)
    (L : Multiset (FlowRecord (Finset V ⊕ V))) : Prop where
  /-- Positive amounts on the grid. The ends are related as the walks of the records give it. -/
  isRecords : IsRecords (flowGrid H) (WalkRel S f) L
  /-- All records go from terminals to terminals. -/
  terminal : ∀ r ∈ L, ∃ v v', r.tail = .inr v ∧ r.head = .inr v'
  /-- The records at the terminal of `v` add up to the amount on the spoke of `v`. -/
  amount : ∀ v, total (fun a b => (if a = .inr v then 1 else 0) + if b = .inr v then 1 else 0) L =
    |spoke f v|
  /-- The triangle inequality along the walks. -/
  cost : ∀ ζ : Finset V → ℝ,
    total (fun a b => |Sum.elim ζ (fun v => ζ {v}) a - Sum.elim ζ (fun v => ζ {v}) b|) L ≤
      5 / 4 * S.networkVariation H (fun _ => True) ζ

/-- Records between terminals that arise from the first records by pairings. Every such record stands for a walk.
Its ends and its cost are read off from this walk. -/
theorem Lemma8_15.isTerminalRecords (hH : H.IsValid) {S : SplitData V} (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i)
    (hf : S.IsSplit H f) {L : Multiset (FlowRecord (Finset V ⊕ V))}
    (hstep : Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) (firstRecords H S f) L)
    (hterm : ∀ r ∈ L, ∃ v v', r.tail = .inr v ∧ r.head = .inr v') : IsTerminalRecords H S f L := by
  obtain ⟨k, k2, _, _⟩ := steps_keep (fun _ _ h => h) (fun _ _ _ _ _ => trivial)
    (firstRecords_isRecords hH hf) hstep
  -- The records with their walks.
  obtain ⟨W, -, hWL, hW⟩ := exists_walkSteps (firstWalks_standsForWalks (splitGraph H S f))
    ((forget_first H S f).symm ▸ hstep)
  have k1 : IsRecords (flowGrid H) (WalkRel S f) L := by
    intro r hr
    obtain ⟨p1, p2, p3, -⟩ := k r hr
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 (hWL.symm ▸ hr : r ∈ forget W)
    exact ⟨p1, p2, p3, walk_walkRel h1 hi hf (hW.walk w hw) p2⟩
  refine ⟨k1, hterm, fun v => ?_, fun ζ => hWL ▸ cost_le hf hW ζ⟩
  · -- The terminal of `v` is a source or a sink, but not both.
    have h := (k2 (Sum.elim (fun _ => 0) fun u => if u = v then 1 else 0)).trans
      (firstRecords_net h1 hi hf (fun _ => 0) fun u => if u = v then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rcases le_total 0 (spoke f v) with hs | hs
    · rw [abs_of_nonneg hs, ← neg_neg (spoke f v), ← h, ← total_neg_weight]
      refine total_congr fun r hr => ?_
      obtain ⟨u, u', e1, e2⟩ := hterm r hr
      obtain ⟨_, _, _, _, hc, _⟩ := k1 r hr
      rw [e2] at hc
      have hne : u' ≠ v := by
        rintro rfl
        exact absurd hc (not_lt.2 hs)
      simp [e1, e2, hne]
    · rw [abs_of_nonpos hs, ← h]
      refine total_congr fun r hr => ?_
      obtain ⟨u, u', e1, e2⟩ := hterm r hr
      obtain ⟨_, _, _, hc, _⟩ := k1 r hr
      rw [e1] at hc
      have hne : u ≠ v := by
        rintro rfl
        exact absurd hc (not_lt.2 hs)
      simp [e1, e2, hne]

theorem exists_terminal_records (hH : H.IsValid) {S : SplitData V} (h1 : S.P 1 = ⊥) (hi : 1 ≤ S.i)
    (hf : S.IsSplit H f) : ∃ L, Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B)
      (firstRecords H S f) L ∧ IsTerminalRecords H S f L := by
  have h0 := firstRecords_isRecords hH hf
  have hT : ∀ a b c : Finset V ⊕ V, True → True → True := fun _ _ _ _ _ => trivial
  -- Inflow equals outflow at every node.
  have hbal : ∀ x ∈ S.nodes.image (Sum.inl : Finset V → Finset V ⊕ V),
      netInflow x (firstRecords H S f) = 0 := by
    intro x hx
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.1 hx
    have h := firstRecords_net h1 hi hf (fun D => if D = C then 1 else 0) fun _ => 0
    simp only [mul_zero, Finset.sum_const_zero, neg_zero] at h
    rw [← h]
    refine total_congr fun r _ => ?_
    rcases r.tail with a | a <;> rcases r.head with b | b <;> simp
  obtain ⟨L, hstep, hno⟩ := eliminate_nodes _ hT h0 hbal
  refine ⟨L, hstep, isTerminalRecords hH h1 hi hf hstep fun r hr => ?_⟩
  -- The ends of `r` are ends of its walk, so each of them is a node or a terminal. No node is left.
  obtain ⟨k, -⟩ := steps_keep (fun _ _ h => h) hT h0 hstep
  obtain ⟨W, -, rfl, hW⟩ := exists_walkSteps (firstWalks_standsForWalks (splitGraph H S f))
    ((forget_first H S f).symm ▸ hstep)
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hr
  obtain ⟨hs, hc, -⟩ := walk_walkRel h1 hi hf (hW.walk w hw) (k _ hr).2.1
  have ht : ∃ v, w.tail = .inr v := by
    rcases h : w.tail with C | v
    · rw [h] at hs
      exact absurd h (hno _ (Finset.mem_image_of_mem _ hs) _ hr).1
    · exact ⟨v, rfl⟩
  have hh : ∃ v, w.head = .inr v := by
    rcases h : w.head with C | v
    · rw [h] at hc
      exact absurd h (hno _ (Finset.mem_image_of_mem _ hc) _ hr).2
    · exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := ht
  obtain ⟨v', hv'⟩ := hh
  exact ⟨v, v', hv, hv'⟩

end Terminals

end MinCostFlowRandomizedNearLinear
