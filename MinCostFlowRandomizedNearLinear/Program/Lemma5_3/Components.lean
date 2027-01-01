module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Math
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Pipeline

/-!
# Lemma 5.3: the components are as Definition 8.1 assumes

"For a component with at least two vertices use the integral weights `w_e = N^20 a_e`, which are at most
`N^40`. Its size and its total weight are at most `N` and `N^41`. So `κ₀ ≤ κ`."
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

variable (X : TestInput)

/-- The tail of the edge `e`. -/
def tail (e : ℕ) : ℕ := ((ends X).getD e (0, 0)).1

/-- The head of the edge `e`. -/
def head (e : ℕ) : ℕ := ((ends X).getD e (0, 0)).2

/-- The label of the vertex `v`. -/
def lab (v : ℕ) : ℕ := (labs X).getD v 0

/-- The number of the vertex `v` in its component. -/
def place (v : ℕ) : ℕ := ((places X).getD v []).headD 0

/-- The vertices with the label `c`. -/
def verts (c : ℕ) : List ℕ := (List.range X.G.n).filter fun v => decide (lab X v = c)

/-- The edges with the label `c`, without loops. -/
def edgeIds (c : ℕ) : List ℕ :=
  (List.range X.G.m).filter fun e => decide (tail X e ≠ head X e ∧ lab X (tail X e) = c)

@[simp] theorem length_ends : (ends X).length = X.G.m := by simp [ends]

theorem tail_eq (e : Fin X.G.m) : tail X e = (X.G.graph.src e : ℕ) := by
  simp [tail, ends, NetGraph.graph, List.getD_eq_getElem?_getD]

theorem head_eq (e : Fin X.G.m) : head X e = (X.G.graph.tgt e : ℕ) := by
  simp [head, ends, NetGraph.graph, List.getD_eq_getElem?_getD]

theorem mem_ends {u v : ℕ} : (u, v) ∈ ends X ↔ ∃ e < X.G.m, tail X e = u ∧ head X e = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, by simpa using he, ?_⟩
    simp [tail, head, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, h]
  · rintro ⟨e, he, rfl, rfl⟩
    have he' : e < (ends X).length := by simpa using he
    exact ⟨e, he', by simp [tail, head, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he']⟩

theorem tail_lt {e : ℕ} (he : e < X.G.m) : tail X e < X.G.n := by
  rw [tail_eq X ⟨e, he⟩]
  exact Fin.isLt _

theorem head_lt {e : ℕ} (he : e < X.G.m) : head X e < X.G.n := by
  rw [head_eq X ⟨e, he⟩]
  exact Fin.isLt _

/-! ## The labels -/

theorem mem_nbrs {u v : ℕ} : u ∈ (nbrs X).getD v [] ↔ (v, u) ∈ ends X ∨ (u, v) ∈ ends X := by
  have hlt : ∀ {u v}, (u, v) ∈ ends X → u < X.G.n ∧ v < X.G.n := fun h => by
    obtain ⟨e, he, rfl, rfl⟩ := (mem_ends X).mp h
    exact ⟨tail_lt X he, head_lt X he⟩
  by_cases hv : v < X.G.n
  · rw [nbrs, getD_bucket _ hv, mem_values, List.mem_flatMap]
    constructor
    · rintro ⟨⟨a, b⟩, h, h'⟩
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h'
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨_, h, by simp⟩
      · exact ⟨_, h, by simp⟩
  · have h0 : (nbrs X).getD v [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [nbrs]; omega)]
      rfl
    rw [h0]
    constructor
    · intro h
      cases h
    · rintro (h | h)
      · exact absurd (hlt h).1 hv
      · exact absurd (hlt h).2 hv

/-- Two vertices lie in the same component. -/
def Joined : ℕ → ℕ → Prop := Relation.EqvGen fun a b => (a, b) ∈ ends X

theorem nbrs_lt : ∀ v, ∀ u ∈ (nbrs X).getD v [], u < X.G.n := fun v u hu => by
  rcases (mem_nbrs X).mp hu with h | h <;> obtain ⟨e, he, rfl, rfl⟩ := (mem_ends X).mp h
  · exact head_lt X he
  · exact tail_lt X he

theorem length_nbrs : (nbrs X).length = X.G.n := by simp [nbrs]

theorem lab_spec {v : ℕ} (hv : v < X.G.n) : lab X v < X.G.n ∧ Joined X (lab X v) v ∧
    ∀ u ∈ (nbrs X).getD v [], lab X u = lab X v :=
  labels_spec (R := Joined X) (nbrs_lt X)
    (fun _ _ hu => (mem_nbrs X).mpr ((mem_nbrs X).mp hu).symm) (Relation.EqvGen.is_equivalence _)
    (fun _ _ hu => ((mem_nbrs X).mp hu).elim (fun h => .rel _ _ h) fun h => .symm _ _ (.rel _ _ h))
    (length_nbrs X) hv

theorem lab_edge {e : ℕ} (he : e < X.G.m) : lab X (head X e) = lab X (tail X e) :=
  (lab_spec X (tail_lt X he)).2.2 _ ((mem_nbrs X).mpr (.inl ((mem_ends X).mpr ⟨e, he, rfl, rfl⟩)))

theorem joined_of_lab {u v : ℕ} (hu : u < X.G.n) (hv : v < X.G.n) (h : lab X u = lab X v) :
    Joined X u v :=
  .trans _ _ _ (.symm _ _ (lab_spec X hu).2.1) (h ▸ (lab_spec X hv).2.1)

/-! ## The lists of the components -/

theorem getD_comps {c : ℕ} (hc : c < X.G.n) : (comps X).getD c [] = verts X c := by
  rw [comps, getD_bucket _ hc, values, List.filterMap_map, verts, ← List.filterMap_eq_filter]
  refine List.filterMap_congr fun v _ => ?_
  change (if lab X v = c then some v else none) = _
  by_cases h : lab X v = c <;> simp [Option.guard, h]

theorem mem_verts {c v : ℕ} : v ∈ verts X c ↔ v < X.G.n ∧ lab X v = c := by
  simp [verts]

theorem nodup_verts (c : ℕ) : (verts X c).Nodup := List.nodup_range.filter _

theorem length_comps : (comps X).length = X.G.n := by simp [comps]

theorem comps_eq : comps X = (List.range X.G.n).map (verts X) := by
  refine List.ext_getElem (by simp [length_comps]) fun c h1 h2 => ?_
  have hc : c < X.G.n := by rwa [length_comps] at h1
  have := getD_comps X hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
  simpa using this

theorem place_spec {v : ℕ} (hv : v < X.G.n) : ∃ h : place X v < (verts X (lab X v)).length,
    (verts X (lab X v))[place X v] = v := by
  have hmem : ∀ i, i ∈ (places X).getD v [] ↔ ∃ h : i < (verts X (lab X v)).length,
      (verts X (lab X v))[i] = v := by
    intro i
    rw [places, getD_bucket _ hv, mem_values, comps_eq, List.mem_flatMap]
    constructor
    · rintro ⟨vs, hvs, h⟩
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hvs
      obtain ⟨i', hi', h⟩ := List.mem_map.mp h
      obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      have hi : i' < (verts X c).length := List.mem_range.mp hi'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h1
      have h1 : (verts X c)[i'] = v := h1
      have h2 : lab X v = c := ((mem_verts X).mp (h1 ▸ List.getElem_mem hi)).2
      subst h2
      exact ⟨hi, h1⟩
    · rintro ⟨hi, h⟩
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr (lab_spec X hv).1, rfl⟩,
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact Prod.ext h rfl
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem ((mem_verts X).mpr ⟨hv, rfl⟩)
  have h1 := (hmem i).mpr ⟨hi, h⟩
  refine (hmem _).mp ?_
  unfold place
  cases h2 : (places X).getD v [] with
  | nil => rw [h2] at h1; cases h1
  | cons a l => simp

theorem place_eq {c v i : ℕ} (hv : lab X v = c) {hi : i < (verts X c).length}
    (h : (verts X c)[i] = v) : place X v = i := by
  subst hv
  obtain ⟨h1, h2⟩ := place_spec X ((mem_verts X).mp (h ▸ List.getElem_mem hi)).1
  exact (nodup_verts X _).getElem_inj_iff.mp (h2.trans h.symm)

theorem getD_compEdges {c : ℕ} (hc : c < X.G.n) :
    (compEdges X).getD c [] = (edgeIds X c).map fun e => (edgeData X e).2 := by
  rw [compEdges, getD_bucket _ hc, values, List.filterMap_filterMap, edgeIds, ← List.filterMap_eq_filter,
    List.map_filterMap, length_ends]
  refine List.filterMap_congr fun e _ => ?_
  have h1 : (edgeData X e).1 = lab X (tail X e) := rfl
  change (Option.bind (if decide (tail X e = head X e) = true then none else some (edgeData X e)) _) = _
  by_cases h : tail X e = head X e
  · simp [h, Option.guard]
  · by_cases h' : lab X (tail X e) = c
    · simp [h, h', h1, Option.guard]
    · simp [h, h', h1, Option.guard]

theorem mem_edgeIds {c e : ℕ} :
    e ∈ edgeIds X c ↔ e < X.G.m ∧ tail X e ≠ head X e ∧ lab X (tail X e) = c := by
  simp [edgeIds]

theorem nodup_edgeIds (c : ℕ) : (edgeIds X c).Nodup := List.nodup_range.filter _

/-- The data of an edge are in range. -/
theorem data_lt {c : ℕ} : ∀ x ∈ (edgeIds X c).map fun e => (edgeData X e).2,
    x.1.1 < (verts X c).length ∧ x.1.2 < (verts X c).length := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1, -, rfl⟩ := (mem_edgeIds X).mp he
  refine ⟨(place_spec X (tail_lt X h1)).1, ?_⟩
  have h2 := (place_spec X (head_lt X h1)).1
  rw [lab_edge X h1] at h2
  exact h2

/-! ## The input of Lemma 8.29 -/

theorem compInput_eq {c : ℕ} (hc : c < X.G.n) : compInput X c =
    cutInput (kappa X.h) (verts X c).length ((edgeIds X c).map fun e => (edgeData X e).2) := by
  rw [compInput, getD_comps X hc, getD_compEdges X hc]

section CutInput

variable {κ nv : ℕ} {es : List ((ℕ × ℕ) × ℕ)} (hes : ∀ x ∈ es, x.1.1 < nv ∧ x.1.2 < nv)

include hes

theorem edges_cutInput : (cutInput κ nv es).G.edges =
    es.attach.map fun x => (⟨x.1.1.1, (hes x.1 x.2).1⟩, ⟨x.1.1.2, (hes x.1 x.2).2⟩) :=
  dite_eq_left hes

theorem edges_val : (cutInput κ nv es).G.edges.map (fun e => ((e.1 : ℕ), (e.2 : ℕ))) =
    es.map Prod.fst := by
  rw [edges_cutInput hes, List.map_map]
  have h : es.attach.map (Prod.fst ∘ Subtype.val) = es.map Prod.fst := by
    rw [← List.map_map, List.attach_map_subtype_val]
  exact h

theorem m_cutInput : (cutInput κ nv es).G.m = es.length := by
  have := congrArg List.length (edges_val (κ := κ) hes)
  simpa using this

theorem src_cutInput (e : Fin (cutInput κ nv es).G.m) :
    ((cutInput κ nv es).G.graph.src e : ℕ) = (es[(e : ℕ)]'(e.isLt.trans_eq (m_cutInput hes))).1.1 ∧
      ((cutInput κ nv es).G.graph.tgt e : ℕ) = (es[(e : ℕ)]'(e.isLt.trans_eq (m_cutInput hes))).1.2 := by
  have he : (e : ℕ) < es.length := e.isLt.trans_eq (m_cutInput hes)
  have h1 : ((cutInput κ nv es).G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))[(e : ℕ)]'(by simp) =
      (es.map Prod.fst)[(e : ℕ)]'(by simpa using he) := List.getElem_of_eq (edges_val hes) _
  rw [List.getElem_map, List.getElem_map] at h1
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

end CutInput

/-! ## The components are valid -/

section Valid

variable {X} (hX : X.IsValid)

include hX

theorem weight_le {e : ℕ} (he : e < X.G.m) : edgeWeight X e ≤ 2 ^ (40 * X.h) := by
  have h1 : X.a.getD e 0 ∈ X.a := by
    have : e < X.a.length := hX.a_length ▸ he
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    exact List.getElem_mem this
  have h2 := abs_le.mp (hX.a_range _ h1)
  refine Nat.pow_le_pow_right two_pos ?_
  push_cast
  omega

/-- `w_e = N^20 a_e`. -/
theorem weight_eq (e : Fin X.G.m) : (edgeWeight X e : ℝ) = 2 ^ (20 * X.h) * X.scale e := by
  have h1 : X.a.getD e 0 ∈ X.a := by
    have : (e : ℕ) < X.a.length := e.isLt.trans_eq hX.a_length.symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    exact List.getElem_mem this
  have h2 := abs_le.mp (hX.a_range _ h1)
  unfold edgeWeight TestInput.scale
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.natAbs_of_nonneg (by push_cast; omega),
    zpow_add₀ two_ne_zero, zpow_natCast]

omit hX in
theorem kappa_ge : 256 * X.h ≤ kappa X.h := Nat.le_pow_clog one_lt_two _

theorem compInput_isValid {c : ℕ} (hc : c < X.G.n) (h2 : 1 < (verts X c).length) :
    (compInput X c).IsValid := by
  rw [compInput_eq X hc]
  have hes := data_lt X (c := c)
  set es := (edgeIds X c).map fun e => (edgeData X e).2 with hesdef
  have hm : (cutInput (kappa X.h) (verts X c).length es).G.m = es.length := m_cutInput hes
  have hκ := kappa_ge (X := X)
  have hh := hX.h_ge
  have hdata : ∀ (i : ℕ) (hi : i < es.length), ∃ e, e < X.G.m ∧ tail X e ≠ head X e ∧
      lab X (tail X e) = c ∧ es[i] = ((place X (tail X e), place X (head X e)), edgeWeight X e) := by
    intro i hi
    obtain ⟨e, he, h⟩ := List.mem_map.mp (List.getElem_mem hi)
    obtain ⟨h3, h4, h5⟩ := (mem_edgeIds X).mp he
    exact ⟨e, h3, h4, h5, h.symm⟩
  have hw : ∀ e : Fin (cutInput (kappa X.h) (verts X c).length es).G.m,
      (cutInput (kappa X.h) (verts X c).length es).toCutGraph.w e =
        (es[(e : ℕ)]'(e.isLt.trans_eq hm)).2 := fun e => by
    change (es.map Prod.snd).getD e 0 = _
    have he : (e : ℕ) < es.length := e.isLt.trans_eq hm
    simp [List.getD_eq_getElem?_getD, he]
  refine ⟨⟨?_, ?_, ?_, ?_, ⟨_, rfl⟩, ?_, ?_, .inl rfl⟩, by rw [hm]; exact List.length_map _⟩
  · rw [Fintype.card_fin]
    exact h2
  · -- no loops
    intro e he
    obtain ⟨g1, g2⟩ := src_cutInput hes e
    obtain ⟨e', h3, h4, h5, h6⟩ := hdata e (e.isLt.trans_eq hm)
    rw [h6] at g1 g2
    have h7 : place X (tail X e') = place X (head X e') :=
      g1.symm.trans ((congrArg Fin.val he).trans g2)
    obtain ⟨p1, p2⟩ := place_spec X (tail_lt X h3)
    obtain ⟨p3, p4⟩ := place_spec X (head_lt X h3)
    refine h4 (p2.symm.trans (Eq.trans ?_ p4))
    congr 1
    rw [lab_edge X h3]
  · -- connected
    intro x y
    have key : ∀ u v, Joined X u v → (u < X.G.n ∧ lab X u = c ↔ v < X.G.n ∧ lab X v = c) ∧
        ∀ (i j : Fin (verts X c).length), (verts X c)[i] = u → (verts X c)[j] = v →
          Relation.EqvGen (fun a b => ∃ e,
            (cutInput (kappa X.h) (verts X c).length es).toCutGraph.graph.src e = a ∧
            (cutInput (kappa X.h) (verts X c).length es).toCutGraph.graph.tgt e = b) i j := by
      intro u v huv
      induction huv with
      | rel u v h =>
        obtain ⟨e, he, rfl, rfl⟩ := (mem_ends X).mp h
        refine ⟨?_, fun i j hi hj => ?_⟩
        · rw [lab_edge X he]
          exact and_congr_left fun _ => iff_of_true (tail_lt X he) (head_lt X he)
        · by_cases hl : tail X e = head X e
          · obtain rfl : i = j := Fin.ext ((nodup_verts X c).getElem_inj_iff.mp (hi.trans (hl.trans hj.symm)))
            exact .refl _
          · have hc' : lab X (tail X e) = c := ((mem_verts X).mp (hi ▸ List.getElem_mem i.isLt)).2
            have hmem : (edgeData X e).2 ∈ es := List.mem_map.mpr ⟨e, (mem_edgeIds X).mpr ⟨he, hl, hc'⟩, rfl⟩
            obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hmem
            obtain ⟨g1, g2⟩ := src_cutInput (κ := kappa X.h) hes ⟨k, hk.trans_eq hm.symm⟩
            refine .rel _ _ ⟨⟨k, hk.trans_eq hm.symm⟩, Fin.ext (g1.trans ?_), Fin.ext (g2.trans ?_)⟩
            · dsimp only
              rw [hk']
              exact place_eq X hc' hi
            · dsimp only
              rw [hk']
              exact place_eq X ((lab_edge X he).trans hc') hj
      | refl u =>
        refine ⟨Iff.rfl, fun i j hi hj => ?_⟩
        obtain rfl : i = j := Fin.ext ((nodup_verts X c).getElem_inj_iff.mp (hi.trans hj.symm))
        exact .refl _
      | symm u v _ ih => exact ⟨ih.1.symm, fun i j hi hj => .symm _ _ (ih.2 j i hj hi)⟩
      | trans u w v _ _ ih ih' =>
        refine ⟨ih.1.trans ih'.1, fun i j hi hj => ?_⟩
        have hu := (mem_verts X).mp (hi ▸ List.getElem_mem i.isLt)
        obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem ((mem_verts X).mpr (ih.1.mp hu))
        exact .trans _ _ _ (ih.2 i ⟨k, hk⟩ hi hk') (ih'.2 ⟨k, hk⟩ j hk' hj)
    have hx := (mem_verts X).mp (List.getElem_mem x.isLt)
    have hy := (mem_verts X).mp (List.getElem_mem y.isLt)
    exact (key _ _ (joined_of_lab X hx.1 hy.1 (hx.2.trans hy.2.symm))).2 x y rfl rfl
  · -- the weights are positive
    intro e
    obtain ⟨e', -, -, -, h6⟩ := hdata e (e.isLt.trans_eq hm)
    rw [hw, h6]
    exact Nat.two_pow_pos _
  · change 32 ≤ kappa X.h
    omega
  · -- `κ₀ ≤ κ`
    change Nat.clog 2 (2 ^ 16 * (Fintype.card (Fin (verts X c).length) + Fintype.card
      (Fin (cutInput (kappa X.h) (verts X c).length es).G.m) + _)) ≤ kappa X.h
    refine Nat.clog_le_of_le_pow ?_
    rw [Fintype.card_fin, Fintype.card_fin]
    have hsize := hX.size_le
    have l1 : (verts X c).length ≤ X.G.n := (List.length_filter_le _ _).trans_eq List.length_range
    have l2 : es.length ≤ X.G.m := by
      rw [hesdef, List.length_map]
      exact (List.length_filter_le _ _).trans_eq List.length_range
    have l3 : (cutInput (kappa X.h) (verts X c).length es).toCutGraph.W ≤ 2 ^ X.h * 2 ^ (40 * X.h) := by
      refine (Finset.sum_le_card_nsmul _ _ (2 ^ (40 * X.h)) fun e _ => ?_).trans ?_
      · obtain ⟨e', h3, -, -, h6⟩ := hdata e (e.isLt.trans_eq hm)
        rw [hw, h6]
        exact weight_le hX h3
      · rw [Finset.card_univ, Fintype.card_fin, hm, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)
    have l4 : 2 ^ X.h * 2 ^ (40 * X.h) = 2 ^ (41 * X.h) := by rw [← pow_add]; congr 1; ring
    have l5 : 2 ^ X.h ≤ 2 ^ (41 * X.h) := Nat.pow_le_pow_right two_pos (by omega)
    rw [l4] at l3
    refine le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left hm.le _) _)) ?_
    calc 2 ^ 16 * ((verts X c).length + es.length +
          (cutInput (kappa X.h) (verts X c).length es).toCutGraph.W)
        ≤ 2 ^ 16 * (2 * 2 ^ (41 * X.h)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (17 + 41 * X.h) := by rw [pow_add]; ring
      _ ≤ 2 ^ kappa X.h := Nat.pow_le_pow_right two_pos (by omega)

end Valid

end TestProgram

end MinCostFlowRandomizedNearLinear
