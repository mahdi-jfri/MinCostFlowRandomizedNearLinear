module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Algorithms
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7.Rough
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7.Repair

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

namespace SplitData

variable {S : SplitData V} {H : CutGraph V E}

/-- The rough flow of the paper's proof of Lemma 8.7, from Lemma 7.1. -/
theorem exists_rough_split (hH : H.IsValid) (hS : S.IsValid H) :
    ∃ g : Row S E → ℝ, (∀ r, |g r| ≤ S.capR H r) ∧
      (∀ r, OnGrid ((2 ^ (64 * H.κ))⁻¹) (g r)) ∧
      (∀ C : S.nodes, |∑ r, S.chi H r C * g r| ≤ S.L H C.1 / 128) ∧
      ∀ ξ : Row S E → ℝ,
        (∀ r, ξ r = 0 ∨ ((ξ r = 1 ∨ ξ r = -1) ∧ ξ r * g r + 1 / 8 ≤ S.capR H r)) →
        (∀ C, ∑ r, S.chi H r C * ξ r = 0) →
        -(1 / 2) < ∑ v, ξ (.inr (.inr (.inr v))) := by
  classical
  have hcols : Fintype.card S.nodes ≤ Fintype.card (Row S E) :=
    Fintype.card_le_of_injective (fun C => (.inr (.inl C) : Row S E)) fun C C' h =>
      Sum.inl.inj (Sum.inr.inj h)
  have hpos : 1 ≤ Fintype.card (Row S E) := by
    have h2 := hH.two_le
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨v⟩ := this
    exact Fintype.card_pos_iff.2 ⟨.inr (.inr (.inl v))⟩
  obtain ⟨g, h1, h2, h3, h4⟩ := Rough.exists_rough (χ := S.chi H) (u := S.capR H)
    (right := S.IsRight) (fun r C => chi_values r C) hH.κ_ge hpos (card_rows_le hH) hcols
    (CutGraph.θ_powTwo hH) (CutGraph.le_θ hH) (CutGraph.θ_le hH)
    (fun r => by convert row_entries hS r) (capR_le hH hS) (cost_le hH hS)
  refine ⟨g, h1, h2, fun C => (h3 C).trans ?_, fun ξ hξ hξ0 => ?_⟩
  · -- the bound `eq:testerror` of the paper
    have hθ : 0 ≤ 2 * H.κ * H.θ :=
      mul_nonneg (by positivity) (le_trans (by positivity) (CutGraph.le_θ hH))
    have h5 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (boundary_le (H := H) C) (by norm_num : (0 : ℝ) ≤ 2 ^ 19)) hθ
    have h6 := mul_le_mul_of_nonneg_right (CutGraph.error_le hH)
      (Nat.cast_nonneg (S.L H C.1) : (0 : ℝ) ≤ _)
    linarith
  · refine (h4 ξ hξ hξ0).trans_le (le_of_eq ?_)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [IsRight]

/-- A row `r` is open in the direction `s` if the amount in this direction can grow by `1/8` within the
capacity. -/
def IsOpen (S : SplitData V) (H : CutGraph V E) (g : Row S E → ℝ) (r : Row S E) (s : ℝ) : Prop :=
  s * g r + 1 / 8 ≤ S.capR H r

/-- The low nodes of the paper's proof of Lemma 8.7. -/
def IsLow (S : SplitData V) (H : CutGraph V E) (g : Row S E → ℝ) : Finset V → Prop :=
  SplitPath.Low (S.Step H) (S.Start E) (S.IsOpen H g)

/-- No low vertex has a right spoke that is open from the vertex to the hub. -/
theorem right_not_open {g : Row S E → ℝ}
    (hopt : ∀ ξ : Row S E → ℝ,
      (∀ r, ξ r = 0 ∨ ((ξ r = 1 ∨ ξ r = -1) ∧ ξ r * g r + 1 / 8 ≤ S.capR H r)) →
      (∀ C, ∑ r, S.chi H r C * ξ r = 0) → -(1 / 2) < ∑ v, ξ (.inr (.inr (.inr v))))
    {v : V} (hv : S.IsLow H g {v}) : ¬S.IsOpen H g (.inr (.inr (.inr v))) (-1) := by
  classical
  intro hopen
  obtain ⟨l, ξ, hsp⟩ := SplitPath.Low.exists_sp hv
  have hent := SplitPath.SP.entries (Step := S.Step H) (Start := S.Start E) (Open := S.IsOpen H g)
    (fun h => step_sign h) (fun h h' => step_ends h h') (fun h => start_disjoint h) hsp
  have hexc := fun C => SplitPath.SP.excess (Step := S.Step H) (Start := S.Start E)
    (Open := S.IsOpen H g) (χ := S.chi H) (ι := fun x C => if x ⊆ C.1 then (1 : ℝ) else 0)
    (fun h C => step_chi h C) (fun h C => start_chi h C) hsp C rfl
  -- the path uses no right spoke
  have h0 : ∀ v', ξ (.inr (.inr (.inr v'))) = 0 := fun v' => by
    rcases hent (.inr (.inr (.inr v'))) with h | ⟨-, -, ⟨x, h⟩ | ⟨x, y, s, h, -⟩⟩
    · exact h
    · cases h
    · cases h
  -- the cycle
  let ζ : Row S E → ℝ := ξ + Pi.single (.inr (.inr (.inr v))) (-1)
  have hζ : ∀ r, r ≠ .inr (.inr (.inr v)) → ζ r = ξ r := fun r hr => by
    simp only [ζ, Pi.add_apply, Pi.single_eq_of_ne hr, add_zero]
  have hζv : ζ (.inr (.inr (.inr v))) = -1 := by
    simp only [ζ, Pi.add_apply, Pi.single_eq_same, h0, zero_add]
  have h1 := hopt ζ (fun r => ?_) fun C => ?_
  · have h2 : ∑ v', ζ (.inr (.inr (.inr v'))) = -1 := by
      rw [Finset.sum_eq_single v (fun v' _ h => ?_) (fun h => absurd (Finset.mem_univ v) h), hζv]
      rw [hζ _ fun h' => h (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h'))), h0]
    rw [h2] at h1
    norm_num at h1
  · by_cases hr : r = .inr (.inr (.inr v))
    · subst hr
      rw [hζv]
      exact .inr ⟨.inr rfl, hopen⟩
    · rw [hζ r hr]
      rcases hent r with h | ⟨h, h', -⟩
      · exact .inl h
      · exact .inr ⟨h, h'⟩
  · have h2 : ∑ r, S.chi H r C * (Pi.single (.inr (.inr (.inr v))) (-1) : Row S E → ℝ) r =
        if v ∈ C.1 then 1 else 0 := by
      rw [Finset.sum_eq_single (.inr (.inr (.inr v))) (fun r _ h => by
        rw [Pi.single_eq_of_ne h, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
        Pi.single_eq_same]
      simp [chi]
    simp only [ζ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h2, hexc C]
    simp

/-- A high vertex has a left spoke that is not open. -/
theorem left_not_open {g : Row S E → ℝ} {v : V} (hv : ¬S.IsLow H g {v}) :
    ¬S.IsOpen H g (.inr (.inr (.inl v))) 1 := fun h =>
  hv ⟨{v}, _, .mk v, h, .refl⟩

/-- An edge or link from a low node to a high node is not open in this direction. -/
theorem step_not_open {g : Row S E → ℝ} {x y : Finset V} {r : Row S E} {s : ℝ}
    (h : S.Step H x y r s) (hx : S.IsLow H g x) (hy : ¬S.IsLow H g y) : ¬S.IsOpen H g r s :=
  fun ho => by
    obtain ⟨x₀, r₀, h1, h2, h3⟩ := hx
    exact hy ⟨x₀, r₀, h1, h2, h3.tail ⟨r, s, h, ho⟩⟩

/-- Dividing by `R` puts the amounts on the grid `2^(-64 κ) / R`. -/
theorem onGrid_div {κ R : ℕ} {x : ℝ} (h : OnGrid ((2 ^ (64 * κ))⁻¹) x) :
    OnGrid ((2 ^ (64 * κ) * R : ℝ)⁻¹) (x / R) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, by rw [mul_inv, div_eq_mul_inv, mul_assoc]⟩

/-- The repaired flow has all properties of Lemma 8.7. -/
theorem repaired_isSplit (hH : H.IsValid) (hS : S.IsValid H) {g : Row S E → ℝ} {t : V → ℝ}
    (hg : ∀ r, |g r| ≤ S.capR H r) (hgrid : ∀ r, OnGrid ((2 ^ (64 * H.κ))⁻¹) (g r))
    (herr : ∀ C : S.nodes, |∑ r, S.chi H r C * g r| ≤ S.L H C.1 / 128)
    (hopt : ∀ ξ : Row S E → ℝ,
      (∀ r, ξ r = 0 ∨ ((ξ r = 1 ∨ ξ r = -1) ∧ ξ r * g r + 1 / 8 ≤ S.capR H r)) →
      (∀ C, ∑ r, S.chi H r C * ξ r = 0) → -(1 / 2) < ∑ v, ξ (.inr (.inr (.inr v))))
    (ht : ∀ v, |t v| ≤ (S.τ * S.dT H v + S.ν v : ℕ) / 128)
    (htgrid : ∀ v, OnGrid ((2 ^ (64 * H.κ))⁻¹) (t v))
    (htop : ∀ C : S.nodes, (¬∃ C', S.IsParent C' C.1) →
      ∑ v ∈ C.1, t v = -∑ r, S.chi H r C * g r) :
    S.IsSplit H (S.repaired H g t (S.IsLow H g)) := by
  classical
  have hR : (0 : ℝ) < H.R := by exact_mod_cast CutGraph.R_pos hH
  -- bounds of the scaled amounts give bounds of the amounts
  have hle : ∀ {y c : ℝ} {u : ℕ}, (u : ℝ) = H.R * c → |y| ≤ 5 / 4 * u → |y / H.R| ≤ 5 / 4 * c :=
    fun {y c u} hu h => by
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
      rw [hu] at h; linarith
  have hge : ∀ {y c : ℝ} {u : ℕ}, (u : ℝ) = H.R * c → 3 / 4 * u ≤ y → 3 / 4 * c ≤ y / H.R :=
    fun {y c u} hu h => by
      rw [le_div_iff₀ hR]
      rw [hu] at h; linarith
  -- the edges do not change
  have hedge : ∀ e, |g (.inl e) - g (.inl e)| ≤ (S.capR H (.inl e) : ℝ) / 64 := fun e => by
    rw [sub_self, abs_zero]; positivity
  -- the links
  have hlink : ∀ C : S.nodes, |g (.inr (.inl C)) - (∑ r, S.chi H r C * g r + ∑ v ∈ C.1, t v) -
      g (.inr (.inl C))| ≤ (S.capR H (.inr (.inl C)) : ℝ) / 64 := fun C => by
    rw [sub_sub_cancel_left, abs_neg]
    have h1 : S.capR H (.inr (.inl C)) = if ∃ C', S.IsParent C' C.1 then S.L H C.1 else 0 := rfl
    by_cases h : ∃ C', S.IsParent C' C.1
    · rw [h1, ite_eq_left h]; exact link_change ht herr C
    · rw [htop C h, add_neg_cancel, abs_zero]; positivity
  -- the spokes
  have hleft : ∀ v, |g (.inr (.inr (.inl v))) - (if S.νR v ≤ S.νL v then t v else 0) -
      g (.inr (.inr (.inl v)))| ≤ (S.capR H (.inr (.inr (.inl v))) : ℝ) / 64 := fun v => by
    rw [sub_sub_cancel_left, abs_neg]
    split_ifs with h
    · exact spoke_change hH hS ht v (by unfold ν; omega)
    · rw [abs_zero]; positivity
  have hright : ∀ v, |-g (.inr (.inr (.inr v))) + (if S.νR v ≤ S.νL v then 0 else t v) -
      -g (.inr (.inr (.inr v)))| ≤ (S.capR H (.inr (.inr (.inr v))) : ℝ) / 64 := fun v => by
    rw [add_sub_cancel_left]
    split_ifs with h
    · rw [abs_zero]; positivity
    · exact spoke_change hH hS ht v (by unfold ν; omega)
  have hgr : ∀ v, |-g (.inr (.inr (.inr v)))| ≤ (S.capR H (.inr (.inr (.inr v))) : ℝ) := fun v => by
    rw [abs_neg]; exact hg _
  have hcL : ∀ v, (S.capR H (.inr (.inr (.inl v))) : ℝ) = H.R * S.νL v := fun v =>
    Nat.cast_mul _ _
  have hcR : ∀ v, (S.capR H (.inr (.inr (.inr v))) : ℝ) = H.R * S.νR v := fun v =>
    Nat.cast_mul _ _
  have hgridχ : ∀ C : S.nodes, OnGrid ((2 ^ (64 * H.κ))⁻¹) (∑ r, S.chi H r C * g r) := fun C =>
    OnGrid.sum _ fun r => by
      rcases S.chi_values (H := H) r C with h | h
      · rw [h, zero_mul]; exact OnGrid.zero _
      · rcases (abs_eq zero_le_one).1 h with h | h <;> rw [h]
        · rw [one_mul]; exact hgrid r
        · rw [neg_one_mul]; exact (hgrid r).neg
  constructor
  · exact fun C hC => repaired_conserve hS g t _ hC
  · exact fun e => hle (capR_edge e) (final_le (hg _) (hedge e))
  · intro C
    by_cases hC : C ∈ S.nodes
    · rw [repaired_link g t _ ⟨C, hC⟩]
      exact hle (capR_link hH ⟨C, hC⟩) (final_le (hg _) (hlink ⟨C, hC⟩))
    · have h1 : (S.repaired H g t (S.IsLow H g)).link C = 0 := dite_eq_right hC
      have h2 : S.linkCap H C = 0 := ite_eq_right fun ⟨_, h⟩ => hC h.1
      rw [h1, h2, abs_zero, mul_zero]
  · exact fun v => ⟨hle (hcL v) (final_le (hg _) (hleft v)),
      hle (hcR v) (final_le (hgr v) (hright v))⟩
  · intro v hv
    refine hge (hcL v) (final_ge (hg _) (hleft v) fun h => left_not_open hv ?_)
    unfold IsOpen; rwa [one_mul]
  · intro v hv
    refine hge (hcR v) (final_ge (hgr v) (hright v) fun h => right_not_open hopt hv ?_)
    unfold IsOpen; rwa [neg_one_mul]
  · intro e
    constructor
    · intro h1 h2
      refine hge (capR_edge e) (final_ge (hg _) (hedge e) fun h =>
        step_not_open (.edge_pos e) h1 h2 ?_)
      unfold IsOpen; rwa [one_mul]
    · intro h1 h2
      have h3 : -(S.repaired H g t (S.IsLow H g)).edge e = -g (.inl e) / H.R :=
        (neg_div _ _).symm
      rw [h3]
      refine hge (capR_edge e) (final_ge (x := -g (.inl e)) (by rw [abs_neg]; exact hg _)
        (by rw [sub_self, abs_zero]; positivity) fun h => step_not_open (.edge_neg e) h2 h1 ?_)
      unfold IsOpen; rwa [neg_one_mul]
  · intro C C' hP
    rw [repaired_link g t _ ⟨C, hP.1⟩]
    constructor
    · intro h1 h2
      refine hge (capR_link hH ⟨C, hP.1⟩) (final_ge (hg _) (hlink ⟨C, hP.1⟩) fun h =>
        step_not_open (.link_pos hP) h1 h2 ?_)
      unfold IsOpen; rwa [one_mul]
    · intro h1 h2
      rw [← neg_div]
      refine hge (capR_link hH ⟨C, hP.1⟩) (final_ge (x := -g (.inr (.inl ⟨C, hP.1⟩)))
        (by rw [abs_neg]; exact hg _) ?_ fun h => step_not_open (.link_neg hP) h2 h1 ?_)
      · rw [neg_sub_neg, abs_sub_comm]; exact hlink ⟨C, hP.1⟩
      · unfold IsOpen; rwa [neg_one_mul]
  · refine ⟨fun e => onGrid_div (hgrid _), fun C => ?_, fun v => ⟨onGrid_div ?_, onGrid_div ?_⟩⟩
    · by_cases hC : C ∈ S.nodes
      · rw [repaired_link g t _ ⟨C, hC⟩]
        exact onGrid_div ((hgrid _).sub ((hgridχ _).add (OnGrid.sum _ htgrid)))
      · have h1 : (S.repaired H g t (S.IsLow H g)).link C = 0 := dite_eq_right hC
        rw [h1]; exact OnGrid.zero _
    · refine (hgrid _).sub ?_
      split_ifs
      · exact htgrid v
      · exact OnGrid.zero _
    · refine (hgrid _).neg.add ?_
      split_ifs
      · exact OnGrid.zero _
      · exact htgrid v

end SplitData

/-- **Lemma 8.7** (One split), without its running time: every split network has a flow and low nodes
as described by `SplitData.IsSplit`. -/
theorem lemma_8_7 {H : CutGraph V E} (hH : H.IsValid) {S : SplitData V} (hS : S.IsValid H) :
    ∃ f : SplitFlow V E, S.IsSplit H f := by
  obtain ⟨g, h1, h2, h3, h4⟩ := SplitData.exists_rough_split hH hS
  obtain ⟨t, h5, h6, h7⟩ :=
    SplitData.exists_first_step hS (by have := hH.κ_ge; omega) h2 h3
  exact ⟨_, SplitData.repaired_isSplit hH hS h1 h2 h3 h4 h5 h6 h7⟩

end MinCostFlowRandomizedNearLinear
