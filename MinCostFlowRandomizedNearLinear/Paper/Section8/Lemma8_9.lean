module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_9.Basic

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The contribution of one edge or link with ends `x`, `y`, amount `b` and capacity `c`. Only ends that
satisfy `p` count. The flow between an end with `p` and one without `p` goes into the end with `p`. -/
theorem balance_scalar {b c x y : ℝ} {px py : Prop} [Decidable px] [Decidable py]
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : |b| ≤ 5 / 4 * c)
    (h1 : px → ¬py → 3 / 4 * c ≤ -b) (h2 : ¬px → py → 3 / 4 * c ≤ b) :
    b * ((if px then x else 0) - if py then y else 0) ≤
      5 / 4 * (if px ∧ py then c * |x - y| else 0) -
        3 / 4 * (if ¬(px ↔ py) then
          c * ((if px then x else 0) + if py then y else 0) else 0) := by
  by_cases p1 : px <;> by_cases p2 : py
  · simp only [p1, p2, ite_true, and_self, iff_self, not_true, ite_false, mul_zero, sub_zero]
    calc b * (x - y) ≤ |b| * |x - y| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 5 / 4 * c * |x - y| := by gcongr
      _ = _ := by ring
  · have := mul_le_mul_of_nonneg_right (h1 p1 p2) hx
    simp only [p1, p2, ite_true, and_false, iff_false, not_true, not_false_iff, ite_false]
    linarith
  · have := mul_le_mul_of_nonneg_right (h2 p1 p2) hy
    simp only [p1, p2, ite_true, and_true, iff_true, not_false_iff, ite_false]
    linarith
  · simp [p1, p2]

open scoped Classical in
/-- Both inequalities of Lemma 8.9 in one form. For the high nodes `b`, `l`, `r` are the net outflow
along edges, links and spokes, and for the low nodes they are the net inflow. -/
theorem balance_core {H : CutGraph V E} {S : SplitData V} (p : Finset V → Prop) (ζ : Finset V → ℝ)
    (hζ : ∀ C, 0 ≤ ζ C) (b : E → ℝ) (l : Finset V → ℝ) (r : V → ℝ) (νin νout : V → ℕ)
    (hsum : ∀ g : Finset V → ℝ, ∑ e, b e * (g {H.graph.src e} - g {H.graph.tgt e}) +
      ∑ v, r v * g {v} +
      ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C, l C * (g C - g C') = 0)
    (hb : ∀ e, |b e| ≤ 5 / 4 * S.edgeCap H e) (hl : ∀ C, |l C| ≤ 5 / 4 * S.linkCap H C)
    (hr : ∀ v, p {v} → r v ≤ 5 / 4 * νout v - 3 / 4 * νin v)
    (hb1 : ∀ e, p {H.graph.src e} → ¬p {H.graph.tgt e} → 3 / 4 * S.edgeCap H e ≤ -b e)
    (hb2 : ∀ e, ¬p {H.graph.src e} → p {H.graph.tgt e} → 3 / 4 * S.edgeCap H e ≤ b e)
    (hl1 : ∀ C C', S.IsParent C' C → p C → ¬p C' → 3 / 4 * S.linkCap H C ≤ -l C)
    (hl2 : ∀ C C', S.IsParent C' C → ¬p C → p C' → 3 / 4 * S.linkCap H C ≤ l C) :
    3 / 4 * (∑ v with p {v}, (νin v : ℝ) * ζ {v} + ∑ v with p {v}, S.τ * (H.weightOf (fun e =>
        H.IsEnd e v ∧ S.cand (H.graph.src e) (H.graph.tgt e) ∧
          ¬(p {H.graph.src e} ↔ p {H.graph.tgt e})) : ℝ) * ζ {v}) ≤
      5 / 4 * (∑ v with p {v}, (νout v : ℝ) * ζ {v} + S.networkVariation H p ζ) := by
  have h0 := hsum fun C => if p C then ζ C else 0
  -- The edges.
  have he : ∑ e, b e * ((if p {H.graph.src e} then ζ {H.graph.src e} else 0) -
        if p {H.graph.tgt e} then ζ {H.graph.tgt e} else 0) ≤
      5 / 4 * (∑ e with p {H.graph.src e} ∧ p {H.graph.tgt e},
        S.edgeCap H e * |ζ {H.graph.src e} - ζ {H.graph.tgt e}|) -
      3 / 4 * ∑ v with p {v}, S.τ * (H.weightOf (fun e =>
        H.IsEnd e v ∧ S.cand (H.graph.src e) (H.graph.tgt e) ∧
          ¬(p {H.graph.src e} ↔ p {H.graph.tgt e})) : ℝ) * ζ {v} := by
    have h1 : ∑ v with p {v}, S.τ * (H.weightOf (fun e =>
        H.IsEnd e v ∧ S.cand (H.graph.src e) (H.graph.tgt e) ∧
          ¬(p {H.graph.src e} ↔ p {H.graph.tgt e})) : ℝ) * ζ {v} =
        ∑ e, if ¬(p {H.graph.src e} ↔ p {H.graph.tgt e}) then S.edgeCap H e *
          ((if p {H.graph.src e} then ζ {H.graph.src e} else 0) +
            if p {H.graph.tgt e} then ζ {H.graph.tgt e} else 0) else 0 := by
      have h2 := H.sum_ends (fun e => S.cand (H.graph.src e) (H.graph.tgt e) ∧
        ¬(p {H.graph.src e} ↔ p {H.graph.tgt e})) (fun e he h => he.2 (by rw [h]))
        fun v => S.τ * if p {v} then ζ {v} else 0
      rw [Finset.sum_filter]
      refine (Finset.sum_congr rfl fun v _ => ?_).trans (h2.trans (Finset.sum_congr rfl fun e _ => ?_))
      · split_ifs <;> ring
      · unfold SplitData.edgeCap
        by_cases c1 : S.cand (H.graph.src e) (H.graph.tgt e) <;>
          by_cases c2 : (p {H.graph.src e} ↔ p {H.graph.tgt e})
        · simp only [c1, c2, not_true, and_false, ite_false]
        · simp only [c1, c2, not_false_iff, and_true, ite_true]; ring
        · simp only [c1, c2, not_true, and_false, ite_false]
        · simp only [c1, c2, not_false_iff, and_true, ite_true, ite_false]; ring
    rw [h1, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun e _ =>
      balance_scalar (hζ _) (hζ _) (hb e) (hb1 e) (hb2 e)
  -- The spokes.
  have hv : ∑ v, r v * (if p {v} then ζ {v} else 0) ≤
      5 / 4 * ∑ v with p {v}, (νout v : ℝ) * ζ {v} - 3 / 4 * ∑ v with p {v}, (νin v : ℝ) * ζ {v} := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : p {v}
    · have := mul_le_mul_of_nonneg_right (hr v h) (hζ {v})
      simp only [h, ite_true]
      linarith
    · simp [h]
  -- The links. The ones between a low and a high node are dropped.
  have hk : ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C,
        l C * ((if p C then ζ C else 0) - if p C' then ζ C' else 0) ≤
      5 / 4 * ∑ C ∈ S.nodes, ∑ C' ∈ S.nodes with S.IsParent C' C ∧ p C ∧ p C',
        S.linkCap H C * |ζ C - ζ C'| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun C _ => ?_
    rw [← Finset.filter_filter, Finset.sum_filter (fun C' => p C ∧ p C'), Finset.mul_sum]
    refine Finset.sum_le_sum fun C' hC' => ?_
    have hpar := (Finset.mem_filter.1 hC').2
    refine (balance_scalar (hζ _) (hζ _) (hl C) (hl1 C C' hpar) (hl2 C C' hpar)).trans ?_
    refine sub_le_self _ (mul_nonneg (by norm_num) ?_)
    have h1 := SplitData.linkCap_nonneg (H := H) (S := S) C
    have h2 := hζ C
    have h3 := hζ C'
    split_ifs <;> positivity
  unfold SplitData.networkVariation
  linarith

open scoped Classical in
/-- **Lemma 8.9.** Two inequalities for a flow as in Lemma 8.7 and prices `ζ ≥ 0` on the nodes. The
edges of `E_cut` have one low and one high end in the same candidate. -/
theorem lemma_8_9 {H : CutGraph V E} (hH : H.IsValid) {S : SplitData V} (hS : S.IsValid H)
    {f : SplitFlow V E} (hf : S.IsSplit H f) (ζ : Finset V → ℝ) (hζ : ∀ C, 0 ≤ ζ C) :
    let cutAt := fun (v : V) (e : E) => H.IsEnd e v ∧ S.cand (H.graph.src e) (H.graph.tgt e) ∧
      ¬(f.low {H.graph.src e} ↔ f.low {H.graph.tgt e})
    3 / 4 * (∑ v with ¬f.low {v}, (S.νL v : ℝ) * ζ {v} +
        ∑ v with ¬f.low {v}, S.τ * (H.weightOf (cutAt v) : ℝ) * ζ {v}) ≤
      5 / 4 * (∑ v with ¬f.low {v}, (S.νR v : ℝ) * ζ {v} +
        S.networkVariation H (fun C => ¬f.low C) ζ) ∧
    3 / 4 * (∑ v with f.low {v}, (S.νR v : ℝ) * ζ {v} +
        ∑ v with f.low {v}, S.τ * (H.weightOf (cutAt v) : ℝ) * ζ {v}) ≤
      5 / 4 * (∑ v with f.low {v}, (S.νL v : ℝ) * ζ {v} + S.networkVariation H f.low ζ) := by
  intro cutAt
  have hp := SplitData.sum_by_parts hS.bot hS.i_range.1 hf
  constructor
  · have h := balance_core (H := H) (S := S) (fun C => ¬f.low C) ζ hζ f.edge f.link
      (fun v => f.right v - f.left v) S.νL S.νR hp hf.edge_le hf.link_le
      (fun v hv => by
        have h1 := hf.left_ge v hv
        have h2 := (abs_le.1 (hf.spoke_le v).2).2
        linarith)
      (fun e h1 h2 => (hf.edge_ge e).2 h1 (not_not.1 h2))
      (fun e h1 h2 => (hf.edge_ge e).1 (not_not.1 h1) h2)
      (fun C C' hC h1 h2 => (hf.link_ge C C' hC).2 h1 (not_not.1 h2))
      (fun C C' hC h1 h2 => (hf.link_ge C C' hC).1 (not_not.1 h1) h2)
    have hc : ∀ v, H.weightOf (cutAt v) = H.weightOf (fun e => H.IsEnd e v ∧
        S.cand (H.graph.src e) (H.graph.tgt e) ∧
          ¬(¬f.low {H.graph.src e} ↔ ¬f.low {H.graph.tgt e})) := fun v => by
      simp only [cutAt, not_iff_not]
    simp only [hc]
    convert h
  · exact balance_core (H := H) (S := S) f.low ζ hζ (fun e => -f.edge e) (fun C => -f.link C)
      (fun v => f.left v - f.right v) S.νR S.νL
      (fun g => by
        have h := hp g
        simp only [neg_mul, Finset.sum_neg_distrib]
        have h2 : ∑ v, (f.left v - f.right v) * g {v} = -∑ v, (f.right v - f.left v) * g {v} := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring
        rw [h2]
        linarith)
      (fun e => by rw [abs_neg]; exact hf.edge_le e) (fun C => by rw [abs_neg]; exact hf.link_le C)
      (fun v hv => by
        have h1 := hf.right_ge v hv
        have h2 := (abs_le.1 (hf.spoke_le v).1).2
        linarith)
      (fun e h1 h2 => by rw [neg_neg]; exact (hf.edge_ge e).1 h1 h2)
      (fun e h1 h2 => (hf.edge_ge e).2 h1 h2)
      (fun C C' hC h1 h2 => by rw [neg_neg]; exact (hf.link_ge C C' hC).1 h1 h2)
      (fun C C' hC h1 h2 => (hf.link_ge C C' hC).2 h1 h2)

end MinCostFlowRandomizedNearLinear
