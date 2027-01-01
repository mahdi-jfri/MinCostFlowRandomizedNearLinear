module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7.Network
public import Mathlib.Algebra.BigOperators.Field

/-!
# The repair of the rough flow (for Lemma 8.7)

`g` is the rough flow on the rows, still multiplied by `R`. In the first step the vertices of every top send
the excess of the top to the hub. In the second step every other node sends its excess along the link
above it.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

/-! ### Grids -/

theorem OnGrid.add {Δ x y : ℝ} (hx : OnGrid Δ x) (hy : OnGrid Δ y) : OnGrid Δ (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; ring⟩

theorem OnGrid.neg {Δ x : ℝ} (hx : OnGrid Δ x) : OnGrid Δ (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by push_cast; ring⟩

theorem OnGrid.sub {Δ x y : ℝ} (hx : OnGrid Δ x) (hy : OnGrid Δ y) : OnGrid Δ (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem OnGrid.zero (Δ : ℝ) : OnGrid Δ 0 := ⟨0, by simp⟩

theorem OnGrid.sum {ι : Type*} {Δ : ℝ} {f : ι → ℝ} (s : Finset ι) (h : ∀ i, OnGrid Δ (f i)) :
    OnGrid Δ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact OnGrid.zero Δ
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

/-- The greedy choice: an amount `X` with `|X| ≤ ∑ b_v` is split into amounts of magnitude at most
`b_v`. -/
theorem exists_greedy {V : Type*} {Δ : ℝ} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (hbΔ : ∀ v, OnGrid Δ (b v)) (C : Finset V) :
    ∀ X, OnGrid Δ X → |X| ≤ ∑ v ∈ C, b v →
      ∃ t : V → ℝ, (∀ v, |t v| ≤ b v) ∧ (∀ v, OnGrid Δ (t v)) ∧ ∑ v ∈ C, t v = X := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    intro X _ hX
    rw [Finset.sum_empty] at hX
    refine ⟨fun _ => 0, fun v => by rw [abs_zero]; exact hb v, fun _ => OnGrid.zero Δ, ?_⟩
    rw [Finset.sum_empty, abs_nonpos_iff.1 hX]
  | insert a C ha ih =>
    intro X hXΔ hX
    rw [Finset.sum_insert ha] at hX
    have hS : 0 ≤ ∑ v ∈ C, b v := Finset.sum_nonneg fun v _ => hb v
    have ha0 := hb a
    -- the vertex `a` takes as much as it can
    obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, |x| ≤ b a ∧ OnGrid Δ x ∧ |X - x| ≤ ∑ v ∈ C, b v := by
      rw [abs_le] at hX
      rcases lt_or_ge (b a) X with h | h
      · exact ⟨b a, (abs_of_nonneg ha0).le, hbΔ a, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · rcases lt_or_ge X (-b a) with h' | h'
        · exact ⟨-b a, by rw [abs_neg, abs_of_nonneg ha0], (hbΔ a).neg,
            abs_le.2 ⟨by linarith, by linarith⟩⟩
        · exact ⟨X, abs_le.2 ⟨h', h⟩, hXΔ, by rw [sub_self, abs_zero]; exact hS⟩
    obtain ⟨t, h1, h2, h3⟩ := ih (X - x) (hXΔ.sub hx2) hx3
    refine ⟨Function.update t a x, fun v => ?_, fun v => ?_, ?_⟩
    · by_cases h : v = a
      · subst h; rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact h1 v
    · by_cases h : v = a
      · subst h; rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact h2 v
    · rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl fun v hv =>
        Function.update_of_ne (fun h : v = a => ha (h ▸ hv)) x t, h3]
      ring

variable {V E : Type*} [Fintype V] [Fintype E]

namespace SplitData

variable {S : SplitData V} {H : CutGraph V E}

/-- The first step of the repair: amounts `t_v` that the vertices send to the hub, such that every top
gets excess zero. The magnitudes are at most `(τ d_T(v) + ν_v) / 128`. -/
theorem exists_first_step (hS : S.IsValid H) {g : Row S E → ℝ} {κ : ℕ} (hκ : 1 ≤ κ)
    (hgrid : ∀ r, OnGrid ((2 ^ (64 * κ))⁻¹) (g r))
    (herr : ∀ C : S.nodes, |∑ r, S.chi H r C * g r| ≤ S.L H C.1 / 128) :
    ∃ t : V → ℝ, (∀ v, |t v| ≤ (S.τ * S.dT H v + S.ν v : ℕ) / 128) ∧
      (∀ v, OnGrid ((2 ^ (64 * κ))⁻¹) (t v)) ∧
      ∀ C : S.nodes, (¬∃ C', S.IsParent C' C.1) →
        ∑ v ∈ C.1, t v = -∑ r, S.chi H r C * g r := by
  classical
  let b : V → ℝ := fun v => (S.τ * S.dT H v + S.ν v : ℕ) / 128
  have hb : ∀ v, 0 ≤ b v := fun v => by positivity
  have hbΔ : ∀ v, OnGrid ((2 ^ (64 * κ))⁻¹) (b v) := fun v => by
    refine ⟨(S.τ * S.dT H v + S.ν v : ℕ) * 2 ^ (64 * κ - 7), ?_⟩
    have e : 64 * κ = 64 * κ - 7 + 7 := by omega
    have h1 : ((2 : ℝ) ^ (64 * κ))⁻¹ = (2 ^ (64 * κ - 7))⁻¹ / 128 := by
      conv_lhs => rw [e]
      rw [pow_add, mul_inv, div_eq_mul_inv]; norm_num
    rw [h1]
    push_cast
    field_simp
    simp only [b]
    push_cast
    ring
  -- a choice for every single top
  have h : ∀ v₀ : V, ∃ t : V → ℝ, (∀ v, |t v| ≤ b v) ∧ (∀ v, OnGrid ((2 ^ (64 * κ))⁻¹) (t v)) ∧
      ∑ v ∈ S.cls S.i v₀, t v =
        -∑ r, S.chi H r ⟨S.cls S.i v₀, S.cls_mem_nodes hS.i_range.1 le_rfl v₀⟩ * g r := fun v₀ => by
    refine exists_greedy hb hbΔ _ _ (OnGrid.neg (OnGrid.sum _ fun r => ?_)) ?_
    · rcases S.chi_values (H := H) r ⟨S.cls S.i v₀, S.cls_mem_nodes hS.i_range.1 le_rfl v₀⟩
        with h | h
      · rw [h, zero_mul]; exact OnGrid.zero _
      · rcases (abs_eq zero_le_one).1 h with h | h <;> rw [h]
        · rw [one_mul]; exact hgrid r
        · rw [neg_one_mul]; exact (hgrid r).neg
    · rw [abs_neg]
      refine (herr _).trans ?_
      simp only [b]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact_mod_cast S.le_sum_bound hS v₀
  choose F hF1 hF2 hF3 using h
  -- equal tops use the same choice
  let rep : Finset V → V → V := fun C v => if h : C.Nonempty then h.choose else v
  refine ⟨fun v => F (rep (S.cls S.i v) v) v, fun v => hF1 _ v, fun v => hF2 _ v,
    fun C hC => ?_⟩
  obtain ⟨v₀, hv₀⟩ := nodes_nonempty C.2
  have hCv := eq_top_of_no_parent C.2 hC hv₀
  have hne : (S.cls S.i v₀).Nonempty := ⟨v₀, S.self_mem_cls _ v₀⟩
  have h1 : ∀ v ∈ C.1, rep (S.cls S.i v) v = hne.choose := fun v hv => by
    have h2 : S.cls S.i v = S.cls S.i v₀ := S.cls_eq_of_mem (hCv ▸ hv)
    rw [h2]
    exact dite_eq_left hne
  have h2 : S.cls S.i hne.choose = C.1 := by
    rw [hCv]; exact S.cls_eq_of_mem hne.choose_spec
  have h3 := hF3 hne.choose
  have h4 : (⟨S.cls S.i hne.choose, S.cls_mem_nodes hS.i_range.1 le_rfl _⟩ : S.nodes) = C :=
    Subtype.ext h2
  rw [h4, h2] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun v hv => congrArg (F · v) (h1 v hv)

/-! ### The repaired flow -/

variable (S H) in
open scoped Classical in
/-- The repaired flow, divided by `R`. A vertex uses the larger one of its two spokes. -/
noncomputable def repaired (g : Row S E → ℝ) (t : V → ℝ) (low : Finset V → Prop) :
    SplitFlow V E where
  edge e := g (.inl e) / H.R
  link C := if h : C ∈ S.nodes then
      (g (.inr (.inl ⟨C, h⟩)) - (∑ r, S.chi H r ⟨C, h⟩ * g r + ∑ v ∈ C, t v)) / H.R
    else 0
  left v := (g (.inr (.inr (.inl v))) - if S.νR v ≤ S.νL v then t v else 0) / H.R
  right v := (-g (.inr (.inr (.inr v))) + if S.νR v ≤ S.νL v then 0 else t v) / H.R
  low := low

theorem repaired_link (g : Row S E → ℝ) (t : V → ℝ) (low : Finset V → Prop) (C : S.nodes) :
    (S.repaired H g t low).link C.1 =
      (g (.inr (.inl C)) - (∑ r, S.chi H r C * g r + ∑ v ∈ C.1, t v)) / H.R := by
  exact dite_eq_left C.2

open scoped Classical in
/-- What leaves the vertex `v` along edges and spokes, minus what enters it. -/
noncomputable def vertexOut (H : CutGraph V E) (f : SplitFlow V E) (v : V) : ℝ :=
  ∑ e with H.graph.src e = v, f.edge e - ∑ e with H.graph.tgt e = v, f.edge e + f.right v - f.left v

/-- After the repair every test has excess zero: the link above `C` brings in what leaves the vertices
of `C`. -/
theorem link_eq (g : Row S E → ℝ) (t : V → ℝ) (low : Finset V → Prop) (C : S.nodes) :
    (S.repaired H g t low).link C.1 =
      -∑ v ∈ C.1, vertexOut H (S.repaired H g t low) v := by
  classical
  set f := S.repaired H g t low with hf
  have hs : ∀ p : E → V, ∑ v ∈ C.1, ∑ e with p e = v, f.edge e =
      ∑ e, (if p e ∈ C.1 then (1 : ℝ) else 0) * (g (.inl e) / H.R) := fun p => by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq]
    by_cases h : p e ∈ C.1
    · rw [ite_eq_left h, ite_eq_left h, one_mul]; rfl
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have hsp : ∀ v, f.right v - f.left v =
      (t v - (g (.inr (.inr (.inl v))) + g (.inr (.inr (.inr v))))) / H.R := fun v => by
    simp only [hf, repaired]
    split_ifs <;> ring
  have h1 : ∑ v ∈ C.1, vertexOut H f v =
      ∑ e, ((if H.graph.src e ∈ C.1 then (1 : ℝ) else 0) -
        if H.graph.tgt e ∈ C.1 then (1 : ℝ) else 0) * (g (.inl e) / H.R) +
      (∑ v ∈ C.1, t v - ∑ v ∈ C.1, (g (.inr (.inr (.inl v))) + g (.inr (.inr (.inr v))))) / H.R := by
    simp only [vertexOut, add_sub_assoc, hsp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, hs, ← Finset.sum_div,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    simp only [sub_mul]
  rw [h1, hf, repaired_link, sum_chi_mul]
  have h2 : ∑ e, ((if H.graph.src e ∈ C.1 then (1 : ℝ) else 0) -
        if H.graph.tgt e ∈ C.1 then (1 : ℝ) else 0) * (g (.inl e) / H.R) =
      (∑ e, ((if H.graph.src e ∈ C.1 then (1 : ℝ) else 0) -
        if H.graph.tgt e ∈ C.1 then (1 : ℝ) else 0) * g (.inl e)) / H.R := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => (mul_div_assoc _ _ _).symm
  rw [h2]
  ring

/-- (a) Conservation: the set of a node consists of the node and the sets of its children. -/
theorem repaired_conserve (hS : S.IsValid H) (g : Row S E → ℝ) (t : V → ℝ)
    (low : Finset V → Prop) {C : Finset V} (hC : C ∈ S.nodes) :
    S.netOutflow H (S.repaired H g t low) C = 0 := by
  classical
  have hs := singleton_mem_split_nodes hS
  set f := S.repaired H g t low with hf
  have hl : ∀ C ∈ S.nodes, f.link C = -∑ v ∈ C, vertexOut H f v := fun C hC =>
    link_eq g t low ⟨C, hC⟩
  have h1 : S.netOutflow H f C = (∑ v with C = {v}, vertexOut H f v) + f.link C -
      ∑ C' ∈ S.nodes with S.IsParent C C', f.link C' := rfl
  have h2 : ∑ C' ∈ S.nodes with S.IsParent C C', f.link C' =
      -∑ C' ∈ S.nodes with S.IsParent C C', ∑ v ∈ C', vertexOut H f v := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun C' hC' => hl C' (Finset.mem_filter.1 hC').1
  rw [h1, h2, hl C hC]
  by_cases h : ∃ v, C = {v}
  · -- a single vertex has no children
    obtain ⟨v, rfl⟩ := h
    have h3 : (Finset.univ.filter fun v' => ({v} : Finset V) = {v'}) = {v} := by
      ext v'; simp [eq_comm]
    have h4 : (S.nodes.filter fun C' => S.IsParent {v} C') = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun C' hC' h => ?_
      obtain ⟨x, hx⟩ := nodes_nonempty hC'
      have h5 := h.2.2.1
      have h6 := Finset.mem_singleton.1 (h5.1 hx)
      exact h5.2 (Finset.singleton_subset_iff.2 (h6 ▸ hx))
    rw [h3, h4]
    simp
  · rw [not_exists] at h
    have h3 : (Finset.univ.filter fun v' => C = {v'}) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun v _ => h v
    rw [h3, sum_children hC hs h]
    simp

/-! ### The sizes of the changes -/

/-- A vertex changes a spoke only if this is the larger one, and then by at most `1/64` of its
capacity. -/
theorem spoke_change (hH : H.IsValid) (hS : S.IsValid H) {t : V → ℝ}
    (ht : ∀ v, |t v| ≤ (S.τ * S.dT H v + S.ν v : ℕ) / 128) (v : V) {n : ℕ}
    (hn : S.ν v ≤ 2 * n) : |t v| ≤ (H.R * n : ℕ) / 64 := by
  refine (ht v).trans ?_
  have h1 : S.τ * S.dT H v + S.ν v ≤ H.R * (2 * n) :=
    calc S.τ * S.dT H v + S.ν v ≤ S.τ * S.ν v + S.ν v :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (dT_le hS v)) _
      _ = (S.τ + 1) * S.ν v := by ring
      _ ≤ _ := Nat.mul_le_mul (τ_succ_le hH hS) hn
  have h2 : ((S.τ * S.dT H v + S.ν v : ℕ) : ℝ) ≤ ((H.R * (2 * n) : ℕ) : ℝ) := Nat.cast_le.2 h1
  have h3 : ((H.R * (2 * n) : ℕ) : ℝ) = 2 * ((H.R * n : ℕ) : ℝ) := by push_cast; ring
  linarith

/-- The excess of a node after the first step is at most `L(C) / 64`. -/
theorem link_change {g : Row S E → ℝ} {t : V → ℝ}
    (ht : ∀ v, |t v| ≤ (S.τ * S.dT H v + S.ν v : ℕ) / 128)
    (herr : ∀ C : S.nodes, |∑ r, S.chi H r C * g r| ≤ S.L H C.1 / 128) (C : S.nodes) :
    |∑ r, S.chi H r C * g r + ∑ v ∈ C.1, t v| ≤ S.L H C.1 / 64 := by
  have h1 : |∑ v ∈ C.1, t v| ≤ S.L H C.1 / 128 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ => ht v).trans ?_)
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact_mod_cast S.sum_bound_le C.2
  have h2 := abs_add_le (∑ r, S.chi H r C * g r) (∑ v ∈ C.1, t v)
  linarith [herr C]

/-- After a change by at most `u / 64`, an amount is at most `5/4 u`. -/
theorem final_le {u : ℕ} {x y : ℝ} (hx : |x| ≤ u) (hy : |y - x| ≤ u / 64) :
    |y| ≤ 5 / 4 * u := by
  have h0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  rw [abs_le] at *
  constructor <;> linarith

/-- After a change by at most `u / 64`, an amount that was more than `u - 1/8` is at least `3/4 u`, since
`u` is zero or at least one. -/
theorem final_ge {u : ℕ} {x y : ℝ} (hx : |x| ≤ u) (hy : |y - x| ≤ u / 64)
    (h : ¬x + 1 / 8 ≤ u) : 3 / 4 * u ≤ y := by
  rw [not_le] at h
  rw [abs_le] at *
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · subst h0
    rw [Nat.cast_zero] at *
    linarith
  · have h1 : (1 : ℝ) ≤ u := by exact_mod_cast h0
    linarith

end SplitData

end MinCostFlowRandomizedNearLinear
