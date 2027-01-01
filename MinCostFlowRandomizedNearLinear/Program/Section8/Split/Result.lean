module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7
public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Box

/-!
# The output is a split (for Lemma 8.7)

The numbers that the program computes are the numbers of the paper's proof: the excesses, the numbers
`d_T(v)`, the greedy amounts, the low nodes, and the repaired flow. So `SplitData.repaired_isSplit` applies.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

variable {X : Raw} {H : CutGraph (Fin X.n) (Fin X.m)} {S : SplitData (Fin X.n)} {F : BoxInput → List ℤ}

/-- What a vertex sends to the hub, as a real number. -/
noncomputable def Raw.tR (X : Raw) (F : BoxInput → List ℤ) (v : Fin X.n) : ℝ := (X.t F v : ℝ) / 2 ^ (64 * X.κ)

theorem isOpen_iff (hκ : 1 ≤ X.κ) (g : ℤ) (u : ℕ) :
    X.isOpen g u = true ↔ (g : ℝ) / 2 ^ (64 * X.κ) + 1 / 8 ≤ u := by
  have h1 : (0 : ℝ) < 2 ^ (64 * X.κ) := by positivity
  have h2 : (2 : ℝ) ^ (64 * X.κ) = 2 ^ (64 * X.κ - 3) * 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have h3 : (g : ℝ) / 2 ^ (64 * X.κ) + 1 / 8 = (g + 2 ^ (64 * X.κ - 3)) / 2 ^ (64 * X.κ) := by
    rw [add_div]; congr 1
    rw [h2]; field_simp
  rw [h3, div_le_iff₀ h1]
  unfold Raw.isOpen
  rw [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  exact_mod_cast Iff.rfl

theorem mem_arcs {r a b : ℕ} : (a, b) ∈ X.arcs F r ↔
    (X.isOpen (X.G F r) (X.u r) = true ∧ X.ends r = (a, b)) ∨
      X.isOpen (-X.G F r) (X.u r) = true ∧ X.ends r = (b, a) := by
  unfold Raw.arcs
  rw [List.mem_append]
  refine or_congr ?_ ?_
  · split_ifs with h
    · rw [List.mem_singleton]; exact ⟨fun e => ⟨h, e.symm⟩, fun e => e.2.symm⟩
    · simp [h]
  · split_ifs with h
    · rw [List.mem_singleton]
      refine ⟨fun e => ⟨h, ?_⟩, fun e => by rw [e.2]⟩
      exact Prod.ext (congrArg Prod.snd e).symm (congrArg Prod.fst e).symm
    · simp [h]

theorem mem_adj {a b : ℕ} : b ∈ X.adj F a ↔ ∃ r < X.m + 2 * X.n, (a, b) ∈ X.arcs F r := by
  unfold Raw.adj
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨hp, hpa⟩ := List.mem_filter.1 hp
    obtain ⟨l, hl, hpl⟩ := List.mem_flatten.1 hp
    obtain ⟨r, hr, rfl⟩ := mem_tab.1 hl
    exact ⟨r, hr, by rw [← of_decide_eq_true hpa]; exact hpl⟩
  · rintro ⟨r, hr, h⟩
    exact List.mem_map.2 ⟨(a, b), List.mem_filter.2 ⟨List.mem_flatten.2 ⟨_, mem_tab.2 ⟨r, hr, rfl⟩, h⟩, by simp⟩, rfl⟩

namespace Agrees

theorem ends_link {c : ℕ} : X.ends (X.m + c) = (c, X.par c) := by
  unfold Raw.ends
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem ends_edge {e : ℕ} (h : e < X.m) : X.ends e = (X.src e, X.tgt e) := ite_eq_left h

theorem ends_lt (hA : Agrees X H S) {r : ℕ} (hr : r < X.m + 2 * X.n) :
    (X.ends r).1 < 2 * X.n ∧ (X.ends r).2 < 2 * X.n := by
  rcases Nat.lt_or_ge r X.m with h | h
  · rw [ends_edge h]
    have := hA.src_lt h
    have := hA.tgt_lt h
    exact ⟨by change X.src r < _; omega, by change X.tgt r < _; omega⟩
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ends_link]
    exact ⟨by change c < _; omega, hA.par_lt (by omega)⟩

theorem adj_lt (hA : Agrees X H S) {a b : ℕ} (h : b ∈ X.adj F a) : b < 2 * X.n := by
  obtain ⟨r, hr, h⟩ := mem_adj.1 h
  have h1 := hA.ends_lt hr
  rcases mem_arcs.1 h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h1
  exacts [h1.2, h1.1]

/-- The row `r` is open in a direction. -/
theorem isOpen_pos (hA : Agrees X H S) (r : S.Row (Fin X.m)) :
    X.isOpen (X.G F (X.idx S r)) (X.u (X.idx S r)) = true ↔ S.IsOpen H (X.g F S) r 1 := by
  rw [isOpen_iff (by have := hA.κ_ge; omega), hA.u_eq]
  unfold SplitData.IsOpen; rw [one_mul]; rfl

theorem isOpen_neg (hA : Agrees X H S) (r : S.Row (Fin X.m)) :
    X.isOpen (-X.G F (X.idx S r)) (X.u (X.idx S r)) = true ↔ S.IsOpen H (X.g F S) r (-1) := by
  rw [isOpen_iff (by have := hA.κ_ge; omega), hA.u_eq]
  unfold SplitData.IsOpen; rw [neg_one_mul, Int.cast_neg, neg_div]; rfl

theorem singleton_src (hA : Agrees X H S) (e : Fin X.m) : X.num {H.graph.src e} = X.src e := by
  rw [hA.num_singleton, hA.src_eq]

theorem singleton_tgt (hA : Agrees X H S) (e : Fin X.m) : X.num {H.graph.tgt e} = X.tgt e := by
  rw [hA.num_singleton, hA.tgt_eq]

/-- An open step of the paper is an open arc of the program. -/
theorem adj_of_step (hA : Agrees X H S) {x y : Finset (Fin X.n)} {r : S.Row (Fin X.m)} {s : ℝ}
    (h : S.Step H x y r s) (ho : S.IsOpen H (X.g F S) r s) : X.num y ∈ X.adj F (X.num x) := by
  have hl : ∀ {C C' : Finset (Fin X.n)} (h : S.IsParent C' C),
      X.ends (X.idx S (.inr (.inl ⟨C, h.1⟩))) = (X.num C, X.num C') := fun {C C'} h => by
    obtain ⟨⟨v, hv⟩, h1⟩ := hA.num_spec h.1
    have h2 := hA.par_ne hv (C := C') (by rw [h1]; exact h)
    obtain ⟨w, -, hw, -⟩ := hA.par_spec h2.1
    change X.ends (X.m + X.num C) = _
    rw [ends_link, ← h2.2, hA.num_node hw]
  have hlt : ∀ C : S.nodes, X.idx S (.inr (.inl C) : S.Row (Fin X.m)) < X.m + 2 * X.n := fun C => by
    have := hA.num_lt C.2
    change X.m + X.num C.1 < _; omega
  cases h with
  | edge_pos e =>
    refine mem_adj.2 ⟨e, by have := e.2; omega, mem_arcs.2 (.inl ⟨(hA.isOpen_pos (.inl e)).2 ho, ?_⟩)⟩
    rw [ends_edge e.2, hA.singleton_src, hA.singleton_tgt]
  | edge_neg e =>
    refine mem_adj.2 ⟨e, by have := e.2; omega, mem_arcs.2 (.inr ⟨(hA.isOpen_neg (.inl e)).2 ho, ?_⟩)⟩
    rw [ends_edge e.2, hA.singleton_src, hA.singleton_tgt]
  | link_pos h => exact mem_adj.2 ⟨_, hlt _, mem_arcs.2 (.inl ⟨(hA.isOpen_pos _).2 ho, hl h⟩)⟩
  | link_neg h => exact mem_adj.2 ⟨_, hlt _, mem_arcs.2 (.inr ⟨(hA.isOpen_neg _).2 ho, hl h⟩)⟩

/-- An open arc of the program at a node is an open step of the paper, or it does not leave the node. -/
theorem step_of_adj (hA : Agrees X H S) {a b : ℕ} (h : b ∈ X.adj F a) : b = a ∨
    (∃ v : Fin X.n, b ∈ X.path v) ∧ ∃ r s, S.Step H (X.node a) (X.node b) r s ∧ S.IsOpen H (X.g F S) r s := by
  obtain ⟨r, hr, h⟩ := mem_adj.1 h
  rcases Nat.lt_or_ge r X.m with hm | hm
  · right
    have h1 := (hA.isOpen_pos (F := F) (.inl ⟨r, hm⟩)).1
    have h2 := (hA.isOpen_neg (F := F) (.inl ⟨r, hm⟩)).1
    have e1 : X.node (X.src r) = {H.graph.src ⟨r, hm⟩} := by rw [← node_lt, hA.src_eq]
    have e2 : X.node (X.tgt r) = {H.graph.tgt ⟨r, hm⟩} := by rw [← node_lt, hA.tgt_eq]
    rcases mem_arcs.1 h with ⟨ho, h⟩ | ⟨ho, h⟩ <;> rw [ends_edge hm] at h <;> cases h
    · refine ⟨⟨⟨_, hA.tgt_lt hm⟩, mem_path.2 (.inl rfl)⟩, .inl ⟨r, hm⟩, 1, ?_, h1 ho⟩
      rw [e1, e2]; exact .edge_pos _
    · refine ⟨⟨⟨_, hA.src_lt hm⟩, mem_path.2 (.inl rfl)⟩, .inl ⟨r, hm⟩, -1, ?_, h2 ho⟩
      rw [e1, e2]; exact .edge_neg _
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
    by_cases hc : X.par c = c
    · left
      rcases mem_arcs.1 h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [ends_link, hc] at h <;> cases h <;> rfl
    · right
      obtain ⟨v, hv, hv', hP⟩ := hA.par_spec hc
      have e : X.idx S (.inr (.inl ⟨X.node c, hP.1⟩) : S.Row (Fin X.m)) = X.m + c := by
        change X.m + X.num (X.node c) = _
        rw [hA.num_node hv]
      have h1 := (hA.isOpen_pos (F := F) (.inr (.inl ⟨X.node c, hP.1⟩))).1
      have h2 := (hA.isOpen_neg (F := F) (.inr (.inl ⟨X.node c, hP.1⟩))).1
      rw [e] at h1 h2
      rcases mem_arcs.1 h with ⟨ho, h⟩ | ⟨ho, h⟩ <;> rw [ends_link] at h <;> cases h
      · exact ⟨⟨v, hv'⟩, _, 1, .link_pos hP, h1 ho⟩
      · exact ⟨⟨v, hv⟩, _, -1, .link_neg hP, h2 ho⟩

/-- **The low nodes** of the program are those of the paper. -/
theorem low_iff (hA : Agrees X H S) {c : ℕ} (hc : X.node c ∈ S.nodes) :
    X.low F c = true ↔ S.IsLow H (X.g F S) (X.node c) := by
  obtain ⟨v, hv⟩ := SplitData.nodes_nonempty hc
  have hnum : X.num (X.node c) = c := hA.num_node (Raw.mem_node.1 hv)
  have hst : ∀ a ∈ X.starts F, a < 2 * X.n := fun a ha => by
    have := List.mem_range.1 (List.mem_filter.1 ha).1; omega
  unfold Raw.low
  rw [search_iff hst fun a _ b h => hA.adj_lt h]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    have h1 := List.mem_range.1 h1
    have h3 : S.IsLow H (X.g F S) (X.node a) := by
      refine ⟨_, _, ?_, (hA.isOpen_pos (F := F) (.inr (.inr (.inl ⟨a, h1⟩)))).1 h2, .refl⟩
      rw [show X.node a = {⟨a, h1⟩} from node_lt ⟨a, h1⟩]
      exact .mk _
    clear hc hv hnum
    induction h with
    | refl => exact h3
    | tail _ h ih =>
      rcases hA.step_of_adj h with rfl | ⟨-, h⟩
      · exact ih
      · obtain ⟨x₀, r₀, h4, h5, h6⟩ := ih
        exact ⟨x₀, r₀, h4, h5, h6.tail h⟩
  · rintro ⟨x₀, r₀, h1, h2, h3⟩
    obtain ⟨w⟩ := h1
    refine ⟨w, List.mem_filter.2 ⟨List.mem_range.2 w.2, (hA.isOpen_pos (.inr (.inr (.inl w)))).2 h2⟩, ?_⟩
    rw [← hA.num_singleton w, ← hnum]
    exact h3.lift X.num fun x y ⟨r, s, h, ho⟩ => hA.adj_of_step h ho

/-! ### The excess and the greedy amounts -/

/-- The excess of a test. -/
theorem ex_eq (hA : Agrees X H S) (C : S.nodes) :
    (X.ex F (X.num C.1) : ℝ) / 2 ^ (64 * X.κ) = ∑ r, S.chi H r C * X.g F S r := by
  unfold Raw.ex
  rw [cast_csum, Finset.sum_div]
  simp only [mul_div_assoc]
  exact hA.sum_col C (fun x => x) rfl fun r => (X.G F r : ℝ) / 2 ^ (64 * X.κ)

/-- The sum of the amounts of the vertices of a node. -/
theorem ts_eq (hA : Agrees X H S) (C : S.nodes) :
    (X.ts F (X.num C.1) : ℝ) / 2 ^ (64 * X.κ) = ∑ v ∈ C.1, X.tR F v := by
  classical
  unfold Raw.ts
  rw [cast_csum, Finset.sum_div, Finset.sum_range, ← Finset.sum_subset (Finset.subset_univ C.1)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [ent_map (hA.path_nodup v), ite_eq_left ((hA.mem_path_num C.2 v).2 hv)]
    simp [Raw.tR]
  · intro v _ hv
    rw [ent_map (hA.path_nodup v), ite_eq_right fun h => hv ((hA.mem_path_num C.2 v).1 h)]
    simp

/-- The number `d_T(v)`. -/
theorem dT_eq (hA : Agrees X H S) (v : Fin X.n) : X.dT v = S.dT H v := by
  classical
  have h1 : ((csum X.m X.drow (fun e => (X.cw e : ℤ)) v : ℤ) : ℝ) = (S.dT H v : ℝ) := by
    rw [cast_csum, Finset.sum_range]
    unfold SplitData.dT CutGraph.weightOf
    rw [Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    have h2 := hA.cw_eq e
    by_cases hc : S.cand (H.graph.src e) (H.graph.tgt e)
    · rw [ite_eq_left hc] at h2
      have h3 : X.top (X.src e) = X.top (X.tgt e) ↔ S.P S.i (H.graph.src e) (H.graph.tgt e) := by
        rw [← hA.src_eq, ← hA.tgt_eq, hA.top_eq_iff, S.mem_cls]
        exact ⟨fun h => h.1 _ le_rfl le_rfl, fun h => ⟨fun l h1 h2 => by rwa [le_antisymm h2 h1], hc⟩⟩
      unfold Raw.drow
      by_cases hP : S.P S.i (H.graph.src e) (H.graph.tgt e)
      · rw [ite_eq_left (h3.2 hP), ite_eq_right fun h => h.2.2 hP]
        simp [ent]
      · rw [ite_eq_right fun h => hP (h3.1 h), h2]
        have hne : X.src e ≠ X.tgt e := fun h => hP (h3.1 (by rw [h]))
        have e1 : H.graph.src e = v ↔ X.src e = v := by rw [Fin.ext_iff, hA.src_eq]
        have e2 : H.graph.tgt e = v ↔ X.tgt e = v := by rw [Fin.ext_iff, hA.tgt_eq]
        unfold CutGraph.IsEnd
        rw [e1, e2]
        by_cases h4 : X.src e = v <;> by_cases h5 : X.tgt e = v
        · exact absurd (h4.trans h5.symm) hne
        all_goals simp [ent, hc, hP, h4, h5]
    · rw [ite_eq_right hc] at h2
      rw [h2, ite_eq_right fun h => hc h.1]
      simp
  have h2 : csum X.m X.drow (fun e => (X.cw e : ℤ)) v = (S.dT H v : ℤ) := by exact_mod_cast h1
  unfold Raw.dT
  rw [h2, Int.natAbs_natCast]

theorem bb_eq (hA : Agrees X H S) (v : Fin X.n) :
    (X.bb v : ℝ) / 2 ^ (64 * X.κ) = (S.τ * S.dT H v + S.ν v : ℕ) / 128 := by
  have h2 : (2 : ℝ) ^ (64 * X.κ) = 2 ^ (64 * X.κ - 7) * 128 := by
    have := hA.κ_ge
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_add]; congr 1; omega
  unfold Raw.bb SplitData.ν
  rw [hA.dT_eq, hA.τ_eq, ← hA.νL_eq, ← hA.νR_eq, h2]
  push_cast
  field_simp

/-- **The greedy amounts** have the properties of the first step of the repair. -/
theorem t_spec (hA : Agrees X H S) (hF : Solves F) :
    (∀ v, |X.tR F v| ≤ (S.τ * S.dT H v + S.ν v : ℕ) / 128) ∧
      (∀ v, OnGrid ((2 ^ (64 * H.κ))⁻¹) (X.tR F v)) ∧
      ∀ C : S.nodes, (¬∃ C', S.IsParent C' C.1) →
        ∑ v ∈ C.1, X.tR F v = -∑ r, S.chi H r C * X.g F S r := by
  classical
  have hW : (0 : ℝ) < 2 ^ (64 * X.κ) := by positivity
  refine ⟨fun v => ?_, fun v => ⟨X.t F v, by unfold Raw.tR; rw [hA.κ_eq]; rfl⟩, fun C hC => ?_⟩
  · rw [← hA.bb_eq]
    unfold Raw.tR
    rw [abs_div, abs_of_pos hW]
    refine div_le_div_of_nonneg_right ?_ hW.le
    have h := greedy_le (top := X.top) (b := X.bb) (x := fun c => -X.ex F c) (n := X.n) v.2
    have h' : |X.t F v| ≤ (X.bb v : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
    exact_mod_cast h'
  · obtain ⟨v₀, hv₀⟩ := SplitData.nodes_nonempty C.2
    have hCv := SplitData.eq_top_of_no_parent C.2 hC hv₀
    have hc : X.num C.1 = X.top v₀ := by
      have h1 : X.top v₀ ∈ X.path v₀ := top_mem _
      rw [← hA.num_node h1, hA.node_top, ← hCv]
    have hset : ∀ f : ℕ → ℝ, ∑ v ∈ Finset.range X.n with X.top v = X.num C.1, f v = ∑ v ∈ C.1, f v := fun f => by
      rw [Finset.sum_filter, Finset.sum_range, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      rw [Finset.mem_filter, hc, hA.top_eq_iff, hCv]
      constructor
      · rintro ⟨-, h⟩; rw [S.cls_eq_of_mem h]; exact S.self_mem_cls _ _
      · intro h; exact ⟨Finset.mem_univ _, by rw [S.cls_eq_of_mem h]; exact S.self_mem_cls _ _⟩
    have h1 := (hA.rough_spec hF).2.2.1 C
    rw [← hA.ex_eq, abs_div, abs_of_pos hW, div_le_iff₀ hW] at h1
    have h2 : |(X.ex F (X.num C.1) : ℝ)| ≤ ∑ v ∈ C.1, (X.bb v : ℝ) := by
      refine h1.trans ?_
      have h3 : ∀ v : Fin X.n, (X.bb v : ℝ) =
          (S.τ * S.dT H v + S.ν v : ℕ) / 128 * 2 ^ (64 * X.κ) := fun v => by
        rw [← hA.bb_eq, div_mul_cancel₀ _ hW.ne']
      simp only [h3]
      rw [← Finset.sum_mul, ← Finset.sum_div]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) hW.le
      have h4 := S.le_sum_bound (H := H) hA.hS v₀
      rw [← hCv] at h4
      exact_mod_cast h4
    have h3 : (-X.ex F (X.num C.1)).natAbs ≤ ∑ v ∈ Finset.range X.n with X.top v = X.num C.1, X.bb v := by
      rw [← hset fun v => (X.bb v : ℝ)] at h2
      rw [Int.natAbs_neg, ← Nat.cast_le (α := ℝ), Nat.cast_natAbs]
      push_cast
      exact h2
    have h4 := sum_greedy (n := X.n) (top := X.top) (b := X.bb) (x := fun c => -X.ex F c) (c := X.num C.1) h3
    have h5 : ∑ v ∈ C.1, (X.t F v : ℝ) = -(X.ex F (X.num C.1) : ℝ) := by
      rw [← hset fun v => (X.t F v : ℝ)]
      unfold Raw.t
      exact_mod_cast h4
    unfold Raw.tR
    rw [← Finset.sum_div, h5, neg_div, hA.ex_eq]

end Agrees

/-! ### The output -/

/-- The output stores the flow `f`. These are the conditions of `SplitOutput.Stores`. -/
structure StoresRaw {n m : ℕ} (κ : ℕ) (H : CutGraph (Fin n) (Fin m)) (S : SplitData (Fin n))
    (f : SplitFlow (Fin n) (Fin m)) (e : List ℤ) (links : List (ℕ × ℕ × ℤ)) (l r : List ℤ)
    (lowNodes : List Bool) : Prop where
  edge_length : e.length = m
  edge : ∀ i : Fin m, f.edge i = e.getD i 0 * (2 ^ (64 * κ) * H.R : ℝ)⁻¹
  left_length : l.length = n
  left : ∀ v : Fin n, f.left v = l.getD v 0 * (2 ^ (64 * κ) * H.R : ℝ)⁻¹
  right_length : r.length = n
  right : ∀ v : Fin n, f.right v = r.getD v 0 * (2 ^ (64 * κ) * H.R : ℝ)⁻¹
  low_length : lowNodes.length = 2 * n
  low : ∀ v : Fin n, f.low {v} ↔ lowNodes.getD v false = true
  links : ∃ node : ℕ → Finset (Fin n), (∀ v : Fin n, node v = {v}) ∧
    (∀ x < 2 * n, ∀ x' < 2 * n, node x = node x' → node x ∈ S.nodes → x = x') ∧
    (∀ x < 2 * n, node x ∈ S.nodes → (f.low (node x) ↔ lowNodes.getD x false = true)) ∧
    (links.map Prod.fst).Nodup ∧
    (∀ a ∈ links, a.1 < 2 * n ∧ a.2.1 < 2 * n ∧ S.IsParent (node a.2.1) (node a.1) ∧
      f.link (node a.1) = a.2.2 * (2 ^ (64 * κ) * H.R : ℝ)⁻¹) ∧
    ∀ C C', S.IsParent C' C → ∃ a ∈ links, node a.1 = C

theorem mem_outLinks {a : ℕ × ℕ × ℤ} : a ∈ X.outLinks F ↔
    ∃ c < 2 * X.n, X.par c ≠ c ∧ (c, X.par c, X.linkAmount F c) = a := by
  unfold Raw.outLinks
  rw [List.mem_filterMap]
  refine exists_congr fun c => ?_
  rw [List.mem_range]
  by_cases h : X.par c = c <;> simp [h]

theorem nodup_outLinks : ((X.outLinks F).map Prod.fst).Nodup := by
  unfold Raw.outLinks
  rw [List.map_filterMap]
  refine List.Nodup.filterMap (fun c c' b h h' => ?_) List.nodup_range
  by_cases h1 : X.par c = c <;> by_cases h2 : X.par c' = c' <;> simp_all

/-- **The output is a split.** -/
theorem output_spec (hA : Agrees X H S) (hF : Solves F) : ∃ f, S.IsSplit H f ∧
    StoresRaw X.κ H S f (X.output F).1 (X.output F).2.1 (X.output F).2.2.1 (X.output F).2.2.2.1
      (X.output F).2.2.2.2 := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hA.rough_spec hF
  obtain ⟨h5, h6, h7⟩ := hA.t_spec hF
  have hdiv : ∀ z : ℤ, (z : ℝ) * (2 ^ (64 * X.κ) * H.R : ℝ)⁻¹ = (z : ℝ) / 2 ^ (64 * X.κ) / H.R := fun z => by
    rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  refine ⟨_, SplitData.repaired_isSplit hA.hH hA.hS h1 h2 h3 h4 h5 h6 h7, ?_⟩
  refine ⟨length_tab _ _, fun e => ?_, length_tab _ _, fun v => ?_, length_tab _ _, fun v => ?_,
    length_tab _ _, fun v => ?_, X.node, Agrees.node_lt, ?_, fun x hx hx' => ?_, nodup_outLinks, ?_, ?_⟩
  · change X.g F S (.inl e) / H.R = ((tab X.m (X.G F)).getD e 0 : ℤ) * _
    rw [getD_tab _ _ e.2, hdiv]; rfl
  · change (X.g F S (.inr (.inr (.inl v))) - if S.νR v ≤ S.νL v then X.tR F v else 0) / H.R =
      ((tab X.n (X.leftAmount F)).getD v 0 : ℤ) * _
    rw [getD_tab _ _ v.2, hdiv]
    unfold Raw.leftAmount
    rw [hA.νR_eq, hA.νL_eq]
    by_cases h : X.nuL v < X.nuR v
    · rw [ite_eq_left h, ite_eq_right (not_le.2 h), sub_zero, sub_zero]; rfl
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h), Int.cast_sub, sub_div _ _ ((2 : ℝ) ^ _)]; rfl
  · change (-X.g F S (.inr (.inr (.inr v))) + if S.νR v ≤ S.νL v then 0 else X.tR F v) / H.R =
      ((tab X.n (X.rightAmount F)).getD v 0 : ℤ) * _
    rw [getD_tab _ _ v.2, hdiv]
    unfold Raw.rightAmount
    rw [hA.νR_eq, hA.νL_eq]
    by_cases h : X.nuL v < X.nuR v
    · rw [ite_eq_left h, ite_eq_right (not_le.2 h), Int.cast_sub, sub_div, neg_add_eq_sub]; rfl
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h), Int.cast_sub, sub_div, Int.cast_zero, zero_div, zero_sub,
        add_zero]
      rfl
  · change S.IsLow H (X.g F S) {v} ↔ (tab (2 * X.n) (X.low F)).getD v false = true
    have h8 := Agrees.node_lt (X := X) v
    rw [getD_tab _ _ (by have := v.2; omega), hA.low_iff (h8 ▸ SplitData.singleton_mem_split_nodes hA.hS v), h8]
  · intro x _ x' _ h hx
    obtain ⟨v, hv⟩ := SplitData.nodes_nonempty hx
    exact hA.node_inj hv h
  · change S.IsLow H (X.g F S) (X.node x) ↔ (tab (2 * X.n) (X.low F)).getD x false = true
    rw [getD_tab _ _ hx, hA.low_iff hx']
  · intro a ha
    obtain ⟨c, hc, hp, rfl⟩ := mem_outLinks.1 ha
    obtain ⟨v, hv, -, hP⟩ := hA.par_spec hp
    refine ⟨hc, hA.par_lt hc, hP, ?_⟩
    change (S.repaired H (X.g F S) (X.tR F) (S.IsLow H (X.g F S))).link (X.node c) = (X.linkAmount F c : ℤ) * _
    have h8 := SplitData.repaired_link (H := H) (X.g F S) (X.tR F) (S.IsLow H (X.g F S)) ⟨X.node c, hP.1⟩
    have h9 := hA.ex_eq (F := F) ⟨X.node c, hP.1⟩
    have h10 := hA.ts_eq (F := F) ⟨X.node c, hP.1⟩
    rw [h8, hdiv, ← h9, ← h10]
    change (((X.G F (X.m + X.num (X.node c)) : ℤ) : ℝ) / _ - _) / _ = _
    rw [hA.num_node hv]
    unfold Raw.linkAmount
    push_cast
    ring
  · intro C C' h
    obtain ⟨⟨v, hv⟩, h8⟩ := hA.num_spec h.1
    have h9 := (hA.par_ne hv (C := C') (by rw [h8]; exact h)).1
    exact ⟨_, mem_outLinks.2 ⟨_, hA.num_lt h.1, h9, rfl⟩, h8⟩

/-- The same for a graph whose numbers of vertices and edges are written in another way. -/
theorem output_spec' {X : Raw} {n m : ℕ} {H : CutGraph (Fin n) (Fin m)} {S : SplitData (Fin n)} (hA : Agrees X H S)
    (hF : Solves F) : ∃ f, S.IsSplit H f ∧
    StoresRaw X.κ H S f (X.output F).1 (X.output F).2.1 (X.output F).2.2.1 (X.output F).2.2.2.1
      (X.output F).2.2.2.2 := by
  obtain rfl := hA.n_eq
  obtain rfl := hA.m_eq
  exact output_spec hA hF

end SplitProgram

end MinCostFlowRandomizedNearLinear
