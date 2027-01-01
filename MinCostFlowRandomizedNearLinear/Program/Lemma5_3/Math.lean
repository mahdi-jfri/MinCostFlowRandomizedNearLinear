module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Trees

/-!
# Lemma 5.3: from cut trees of the components to tests

The proof of Lemma 5.3 from Lemma 8.3, without the program. `Pieces` says how the components of the graph
are given as graphs `H c` with their own vertices and edges. Components with one vertex are left out.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestMath

open Matrix TestTrees

set_option linter.unusedSectionVars false

variable {V E ι : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype ι]

/-- The components with at least two vertices, as graphs `H c` with weights `w_e = s a_e`. -/
structure Pieces (G : DirectedMultigraph V E) (a : E → ℝ) (s : ℝ) (nv ne : ι → ℕ) where
  /-- The component `c` as a graph of its own. -/
  H : ∀ c, CutGraph (Fin (nv c)) (Fin (ne c))
  /-- The vertices of a component in the whole graph. -/
  vert : ∀ c, Fin (nv c) → V
  /-- The edges of a component in the whole graph. -/
  edge : ∀ c, Fin (ne c) → E
  /-- Definition 8.1 for the component. -/
  valid : ∀ c, (H c).IsValid
  /-- Different vertices of components are different vertices of the graph. -/
  vert_injective : Function.Injective fun q : Σ c, Fin (nv c) => vert q.1 q.2
  /-- Different edges of components are different edges of the graph. -/
  edge_injective : Function.Injective fun q : Σ c, Fin (ne c) => edge q.1 q.2
  /-- The tail of an edge. -/
  src : ∀ c e, G.src (edge c e) = vert c ((H c).graph.src e)
  /-- The head of an edge. -/
  tgt : ∀ c e, G.tgt (edge c e) = vert c ((H c).graph.tgt e)
  /-- "We drop loops." All other edges lie in a component. -/
  cover : ∀ e, G.src e ≠ G.tgt e → ∃ c e', edge c e' = e
  /-- The scales are positive. -/
  a_pos : ∀ e, 0 < a e
  /-- The factor is positive. -/
  s_pos : 0 < s
  /-- The weights. -/
  weight : ∀ c e, ((H c).w e : ℝ) = s * a (edge c e)

namespace Pieces

variable {G : DirectedMultigraph V E} {a : E → ℝ} {s : ℝ} {nv ne : ι → ℕ} (P : Pieces G a s nv ne)

open scoped Classical in
/-- The vertices of the component `c` in `C`, as vertices of the whole graph. -/
noncomputable def lift (c : ι) (C : Finset (Fin (nv c))) : Finset V := C.image (P.vert c)

theorem vert_inj (c : ι) : Function.Injective (P.vert c) := fun i i' h => by
  have := P.vert_injective (a₁ := ⟨c, i⟩) (a₂ := ⟨c, i'⟩) h
  simpa using this

theorem edge_inj (c : ι) : Function.Injective (P.edge c) := fun i i' h => by
  have := P.edge_injective (a₁ := ⟨c, i⟩) (a₂ := ⟨c, i'⟩) h
  simpa using this

theorem vert_mem_lift {c : ι} {C : Finset (Fin (nv c))} {i : Fin (nv c)} :
    P.vert c i ∈ P.lift c C ↔ i ∈ C := by
  classical
  unfold lift
  rw [Finset.mem_image]
  exact ⟨fun ⟨i', h, e⟩ => P.vert_inj c e ▸ h, fun h => ⟨i, h, rfl⟩⟩

theorem vert_not_mem_lift {c c' : ι} (hc : c' ≠ c) {C : Finset (Fin (nv c))} {i : Fin (nv c')} :
    P.vert c' i ∉ P.lift c C := by
  classical
  unfold lift
  rw [Finset.mem_image]
  rintro ⟨i', -, e⟩
  exact hc (congrArg Sigma.fst (P.vert_injective (a₁ := ⟨c, i'⟩) (a₂ := ⟨c', i⟩) e)).symm

/-- The boundary of a set in a component consists of edges of the component. -/
theorem mem_boundary_lift {c : ι} {C : Finset (Fin (nv c))} {e : E} :
    e ∈ boundary G (P.lift c C) ↔
      ∃ e', P.edge c e' = e ∧ ¬((P.H c).graph.src e' ∈ C ↔ (P.H c).graph.tgt e' ∈ C) := by
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hne : G.src e ≠ G.tgt e := fun h' => h (by rw [h'])
    obtain ⟨c', e', rfl⟩ := P.cover e hne
    rw [P.src, P.tgt] at h
    by_cases hc : c' = c
    · subst hc
      rw [P.vert_mem_lift, P.vert_mem_lift] at h
      exact ⟨e', rfl, h⟩
    · exact absurd (iff_of_false (P.vert_not_mem_lift hc) (P.vert_not_mem_lift hc)) h
  · rintro ⟨e', rfl, h⟩
    rwa [P.src, P.tgt, P.vert_mem_lift, P.vert_mem_lift]

/-- The weight of a boundary in the component is `s` times its weight in the graph. -/
theorem cut_eq (c : ι) (C : Finset (Fin (nv c))) :
    ((P.H c).cut C : ℝ) = s * ∑ e ∈ boundary G (P.lift c C), a e := by
  classical
  have h : boundary G (P.lift c C) =
      (Finset.univ.filter fun e' => ¬((P.H c).graph.src e' ∈ C ↔ (P.H c).graph.tgt e' ∈ C)).image
        (P.edge c) := by
    ext e
    rw [P.mem_boundary_lift]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e', h1, h2⟩ => ⟨e', h2, h1⟩, fun ⟨e', h1, h2⟩ => ⟨e', h2, h1⟩⟩
  rw [h, Finset.sum_image fun _ _ _ _ h => P.edge_inj c h, Finset.mul_sum, CutGraph.cut,
    CutGraph.weightOf, Nat.cast_sum]
  refine Finset.sum_congr (by ext; simp) fun e _ => P.weight c e

/-- "Since the component is connected, `∂C_x ≠ ∅`, so `C_x` is a test." -/
theorem isTest (c : ι) {C : Finset (Fin (nv c))} (h : C.Nonempty) (h' : ∃ i, i ∉ C) :
    IsTest G (P.lift c C) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨i', hi'⟩ := h'
  by_contra hno
  have hcross : ∀ e', (P.H c).graph.src e' ∈ C ↔ (P.H c).graph.tgt e' ∈ C := fun e' => by
    by_contra h
    exact hno ⟨_, P.mem_boundary_lift.mpr ⟨e', rfl, h⟩⟩
  have : ∀ x y, Relation.EqvGen
      (fun a b => ∃ e, (P.H c).graph.src e = a ∧ (P.H c).graph.tgt e = b) x y → (x ∈ C ↔ y ∈ C) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      obtain ⟨e', rfl, rfl⟩ := h
      exact hcross e'
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  exact hi' ((this i i' ((P.valid c).connected i i')).mp hi)

/-- The variations of prices in the components add up to `s ‖a Bᵀ χ‖₁`, since both sides are zero on
loops. -/
theorem sum_variation (χ : V → ℝ) :
    ∑ c, (P.H c).variation (fun i => χ (P.vert c i)) = s * ∑ e, a e * |χ (G.tgt e) - χ (G.src e)| := by
  classical
  have h1 : ∀ c, (P.H c).variation (fun i => χ (P.vert c i)) =
      ∑ e', s * (a (P.edge c e') * |χ (G.tgt (P.edge c e')) - χ (G.src (P.edge c e'))|) := fun c => by
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [P.weight, P.src, P.tgt, abs_sub_comm, mul_assoc]
  rw [Finset.sum_congr rfl fun c _ => h1 c, ← Fintype.sum_sigma', Finset.mul_sum,
    ← Finset.sum_image (f := fun e => s * (a e * |χ (G.tgt e) - χ (G.src e)|))
      (g := fun q : Σ c, Fin (ne c) => P.edge q.1 q.2) fun _ _ _ _ h => P.edge_injective h]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
  have h2 : G.src e = G.tgt e := by
    by_contra h
    obtain ⟨c, e', rfl⟩ := P.cover e h
    exact he (Finset.mem_image.mpr ⟨⟨c, e'⟩, by simp, rfl⟩)
  rw [h2, sub_self, abs_zero, mul_zero, mul_zero]

section Trees

variable (T : ∀ c, CutTree (Fin (nv c)))

/-- The nonroot nodes of all trees. -/
abbrev Nodes : Type _ := Σ c, {x : (T c).Node // x ≠ (T c).root}

noncomputable instance : Fintype (Nodes T) :=
  open scoped Classical in inferInstanceAs (Fintype (Σ c, {x : (T c).Node // x ≠ (T c).root}))

/-- "The tests are the sets `C_x` for all nonroot nodes `x` of all trees." -/
noncomputable def testOf (q : Nodes T) : Finset V := P.lift q.1 ((T q.1).leaves q.2)

open scoped Classical in
/-- A sum over all nonroot nodes. -/
theorem sum_nodes (g : ∀ c, (T c).Node → (T c).Node → ℝ) :
    ∑ q : Nodes T, (((T q.1).parent q.2).elim 0 fun x' => g q.1 q.2 x') =
      ∑ c, ∑ x, ((T c).parent x).elim 0 fun x' => g c x x' := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => x ≠ (T c).root) (by simp)
    fun x => ((T c).parent x).elim 0 fun x' => g c x x']
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  have hx : x = (T c).root := by simpa using hx
  rw [((T c).parent_none x).mpr hx]
  rfl

variable {T} (hT : ∀ c, (T c).IsBranching)

include hT

theorem isTest_testOf (q : Nodes T) : IsTest G (P.testOf T q) :=
  P.isTest q.1 (leaves_nonempty _) (exists_not_mem_leaves (hT q.1) q.2.2)

include P in
/-- "A tree with `n'` leaves has fewer than `2 n'` nonroot nodes." -/
theorem card_nodes_lt [Nonempty V] : Fintype.card (Nodes T) < 2 * Fintype.card V := by
  classical
  have h1 : Fintype.card (Σ c, Fin (nv c)) ≤ Fintype.card V :=
    Fintype.card_le_of_injective _ P.vert_injective
  change @Fintype.card (Σ c, {x : (T c).Node // x ≠ (T c).root}) _ < _
  rw [Fintype.card_sigma] at h1 ⊢
  simp only [Fintype.card_fin] at h1
  have h2 : ∀ c, Fintype.card {x : (T c).Node // x ≠ (T c).root} + 2 ≤ 2 * nv c := fun c => by
    have h3 := card_nodes (hT c)
    have h4 : Fintype.card {x : (T c).Node // x ≠ (T c).root} + 1 = Fintype.card (T c).Node := by
      have h5 := Fintype.card_subtype_compl fun x : (T c).Node => x = (T c).root
      rw [Fintype.card_subtype_eq] at h5
      have h6 : 0 < Fintype.card (T c).Node := Fintype.card_pos_iff.mpr ⟨(T c).root⟩
      change Fintype.card {x : (T c).Node // ¬x = (T c).root} + 1 = _
      omega
    rw [Fintype.card_fin] at h3
    omega
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨c₀⟩⟩
  · have : 0 < Fintype.card V := Fintype.card_pos
    simpa using this
  · have h3 : ∑ c, Fintype.card {x : (T c).Node // x ≠ (T c).root} < ∑ c, 2 * nv c :=
      Finset.sum_lt_sum_of_nonempty ⟨c₀, Finset.mem_univ _⟩ fun c _ => by have := h2 c; omega
    rw [← Finset.mul_sum] at h3
    omega

omit hT in
/-- The tests that contain a vertex belong to the nonroot nodes above its leaf. -/
theorem card_testOf (c : ι) (i : Fin (nv c)) :
    Nat.card {q : Nodes T // P.vert c i ∈ P.testOf T q} = (T c).depth i := by
  classical
  rw [CutTree.depth, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun q => ?_) ?_ : _ ≃ {x // _}).symm
  · exact ⟨⟨c, q.1, q.2.2⟩, P.vert_mem_lift.mpr (mem_leaves.mpr q.2.1)⟩
  · constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      have := congrArg Subtype.val h
      simpa using this
    · rintro ⟨⟨c', x, hx⟩, h⟩
      by_cases hc : c = c'
      · subst hc
        exact ⟨⟨x, mem_leaves.mp (P.vert_mem_lift.mp h), hx⟩, rfl⟩
      · exact absurd h (P.vert_not_mem_lift hc)

omit hT in
/-- A vertex that is alone in its component lies in no test. -/
theorem not_mem_testOf {v : V} (hv : ∀ c i, P.vert c i ≠ v) (q : Nodes T) : v ∉ P.testOf T q := by
  classical
  intro h
  obtain ⟨i, -, h⟩ := Finset.mem_image.mp h
  exact hv _ _ h

variable (f : ∀ c, (Fin (nv c) → ℝ) →ₗ[ℝ] ((T c).Node → ℝ))

omit hT in
/-- The difference `χ̂_x - χ̂_{x'}` of the prices of a node and its parent. -/
noncomputable def drop : (V → ℝ) →ₗ[ℝ] (Nodes T → ℝ) where
  toFun χ q := ((T q.1).parent q.2).elim 0 fun x' =>
    f q.1 (fun i => χ (P.vert q.1 i)) q.2 - f q.1 (fun i => χ (P.vert q.1 i)) x'
  map_add' χ χ' := by
    funext q
    have h : (fun i => (χ + χ') (P.vert q.1 i)) =
      (fun i => χ (P.vert q.1 i)) + fun i => χ' (P.vert q.1 i) := rfl
    rw [Pi.add_apply, h, map_add]
    cases (T q.1).parent q.2 with
    | none => simp
    | some x' => simp only [Option.elim_some, Pi.add_apply]; ring
  map_smul' r χ := by
    funext q
    have h : (fun i => (r • χ) (P.vert q.1 i)) = r • fun i => χ (P.vert q.1 i) := rfl
    rw [Pi.smul_apply, h, map_smul]
    cases (T q.1).parent q.2 with
    | none => simp
    | some x' => simp only [Option.elim_some, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `π_x = V_x (χ̂_x - χ̂_{x'})` for the nonroot node `x` with parent `x'`. -/
noncomputable def coeff : (V → ℝ) →ₗ[ℝ] (Nodes T → ℝ) where
  toFun χ q := testScale G a (P.testOf T q) * P.drop f χ q
  map_add' χ χ' := by
    funext q
    rw [map_add, Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' r χ := by
    funext q
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul]
    ring

omit hT in
/-- "The sum of `π_x / V_x` over all tests that contain `v` telescopes along the path from the root to the
leaf `v`. It equals `χ_v` minus the price of the root." -/
theorem sum_drop (hf : ∀ c, (T c).IsExtensionRule (f c)) (χ : V → ℝ) (c : ι) (i : Fin (nv c)) :
    ∑ q, ind (P.testOf T q) (P.vert c i) * P.drop f χ q =
      χ (P.vert c i) - f c (fun i => χ (P.vert c i)) (T c).root := by
  classical
  let g := f c fun i => χ (P.vert c i)
  have h1 := telescope (T := T c) g ((T c).leaf i)
  have h2 : g ((T c).leaf i) = χ (P.vert c i) := hf c _ i
  rw [h2] at h1
  rw [← h1]
  have h3 : ∀ q : Nodes T, ind (P.testOf T q) (P.vert c i) * P.drop f χ q =
      ((T q.1).parent q.2).elim 0 fun x' => if P.vert c i ∈ P.lift q.1 ((T q.1).leaves q.2) then
        f q.1 (fun i => χ (P.vert q.1 i)) q.2 - f q.1 (fun i => χ (P.vert q.1 i)) x' else 0 := fun q => by
    change (if P.vert c i ∈ P.lift q.1 ((T q.1).leaves q.2) then (1 : ℝ) else 0) *
      ((T q.1).parent q.2).elim 0 _ = _
    cases (T q.1).parent q.2 with
    | none => simp
    | some x' => split_ifs <;> simp
  rw [Finset.sum_congr rfl fun q _ => h3 q, sum_nodes T fun c' x x' =>
    if P.vert c i ∈ P.lift c' ((T c').leaves x) then
      f c' (fun i => χ (P.vert c' i)) x - f c' (fun i => χ (P.vert c' i)) x' else 0,
    Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h4 : P.vert c i ∈ P.lift c ((T c).leaves x) ↔ (T c).IsAbove x ((T c).leaf i) := by
      rw [P.vert_mem_lift, mem_leaves]
    cases (T c).parent x with
    | none => simp
    | some x' => simp only [Option.elim_some, h4, g]
  · intro c' _ hc
    refine Finset.sum_eq_zero fun x _ => ?_
    cases (T c').parent x with
    | none => rfl
    | some x' => exact ite_eq_right (P.vert_not_mem_lift hc.symm)
  · exact fun h => absurd (Finset.mem_univ c) h

omit hT in
include P in
/-- The scale of a test is positive. -/
theorem testScale_pos {S : Finset V} (h : IsTest G S) : 0 < testScale G a S := by
  have h1 : 0 < ∑ e ∈ boundary G S, a e := Finset.sum_pos (fun e _ => P.a_pos e) h
  unfold testScale up
  rw [ite_eq_right (not_le.mpr h1)]
  exact mul_pos (by norm_num) (zpow_pos two_pos _)

omit hT in
theorem incidence_mulVec (χ : V → ℝ) (e : E) :
    ((incidence G)ᵀ *ᵥ χ) e = χ (G.tgt e) - χ (G.src e) := by
  simp [Matrix.mulVec, dotProduct, incidence, sub_mul, Finset.sum_sub_distrib]

/-- "By Definition 5.1, `M π = a Bᵀ χ`." -/
theorem representation (hf : ∀ c, (T c).IsExtensionRule (f c)) (χ : V → ℝ) :
    testMatrix G a (P.testOf T) *ᵥ P.coeff f χ = fun e => a e * ((incidence G)ᵀ *ᵥ χ) e := by
  funext e
  have h1 : (testMatrix G a (P.testOf T) *ᵥ P.coeff f χ) e = a e *
      (∑ q, ind (P.testOf T q) (G.tgt e) * P.drop f χ q -
        ∑ q, ind (P.testOf T q) (G.src e) * P.drop f χ q) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h2 := (P.testScale_pos (P.isTest_testOf hT q)).ne'
    change a e * ((incidence G)ᵀ *ᵥ ind (P.testOf T q)) e / testScale G a (P.testOf T q) *
      (testScale G a (P.testOf T q) * P.drop f χ q) = _
    rw [incidence_mulVec]
    field_simp
  rw [h1, incidence_mulVec]
  by_cases h : G.src e = G.tgt e
  · rw [h, sub_self, sub_self]
  · obtain ⟨c, e', rfl⟩ := P.cover e h
    rw [P.src, P.tgt, P.sum_drop f hf, P.sum_drop f hf]
    ring

/-- "We have `V_x ≤ 2^17 a(∂C_x) = 2^17 N^-20 w(∂C_x)`. So `‖π‖₁` is at most `2^17 N^-20` times the sum of
`|χ̂|_𝒯` over the trees." -/
theorem cost (χ : V → ℝ) : ∑ q, |P.coeff f χ q| ≤
    2 ^ 17 / s * ∑ c, (T c).variation (P.H c) (f c fun i => χ (P.vert c i)) := by
  classical
  have h1 := sum_nodes T fun c x x' => ((P.H c).cut ((T c).leaves x) : ℝ) *
    |f c (fun i => χ (P.vert c i)) x - f c (fun i => χ (P.vert c i)) x'|
  unfold CutTree.variation
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have hpos := P.testScale_pos (P.isTest_testOf hT q)
  have hsum : 0 < ∑ e ∈ boundary G (P.testOf T q), a e :=
    Finset.sum_pos (fun e _ => P.a_pos e) (P.isTest_testOf hT q)
  have h2 : testScale G a (P.testOf T q) ≤ 2 ^ 17 / s * (P.H q.1).cut ((T q.1).leaves q.2) := by
    rw [P.cut_eq]
    change _ ≤ 2 ^ 17 / s * (s * ∑ e ∈ boundary G (P.testOf T q), a e)
    rw [← mul_assoc, div_mul_cancel₀ _ P.s_pos.ne']
    unfold testScale up
    rw [ite_eq_right (not_le.mpr hsum)]
    have h3 := Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) hsum
    rw [Nat.cast_ofNat, zpow_sub_one₀ two_ne_zero] at h3
    linarith
  change |testScale G a (P.testOf T q) * P.drop f χ q| ≤ _
  rw [abs_mul, abs_of_pos hpos]
  have h4 : |P.drop f χ q| = ((T q.1).parent q.2).elim 0 fun x' =>
      |f q.1 (fun i => χ (P.vert q.1 i)) q.2 - f q.1 (fun i => χ (P.vert q.1 i)) x'| := by
    change |((T q.1).parent q.2).elim 0 _| = _
    cases (T q.1).parent q.2 with
    | none => simp
    | some x' => rfl
  have h5 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (P.drop f χ q))
  refine h5.trans_eq ?_
  rw [h4]
  cases (T q.1).parent q.2 with
  | none => simp
  | some x' => simp only [Option.elim_some]; ring

end Trees

end Pieces

end TestMath

end MinCostFlowRandomizedNearLinear
