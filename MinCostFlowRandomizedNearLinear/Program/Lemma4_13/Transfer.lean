module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Error

/-!
# Lemma 4.13: other names for the vertices and the edges

The programs number the vertices and the edges of the split graph. Tests, test matrices, witnesses and
price calculations do not depend on these names.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

open Matrix

variable {W W' A A' T : Type*} [Fintype W] [DecidableEq W] [DecidableEq W'] [Fintype A]
  [Fintype A']

/-- The set `S` with the old names of the vertices. -/
def pull (σ : W ≃ W') (S : Finset W') : Finset W := Finset.univ.filter fun v => σ v ∈ S

omit [DecidableEq W] in
theorem mem_pull {σ : W ≃ W'} {S : Finset W'} {v : W} : v ∈ pull σ S ↔ σ v ∈ S := by simp [pull]

theorem ind_pull (σ : W ≃ W') (S : Finset W') (v : W) : ind (pull σ S) v = ind S (σ v) := by
  simp [ind, mem_pull]

/-- `σ` and `τ` rename the vertices and the edges of `G` to those of `G'`, and `a` and `a'` agree. -/
structure Renames (G : DirectedMultigraph W A) (G' : DirectedMultigraph W' A') (a : A → ℝ)
    (a' : A' → ℝ) (σ : W ≃ W') (τ : A ≃ A') : Prop where
  /-- The tails. -/
  src : ∀ e, G'.src (τ e) = σ (G.src e)
  /-- The heads. -/
  tgt : ∀ e, G'.tgt (τ e) = σ (G.tgt e)
  /-- The scales. -/
  scale : ∀ e, a' (τ e) = a e

variable {G : DirectedMultigraph W A} {G' : DirectedMultigraph W' A'} {a : A → ℝ} {a' : A' → ℝ}
  {σ : W ≃ W'} {τ : A ≃ A'}

namespace Renames

theorem mem_boundary (h : Renames G G' a a' σ τ) (S : Finset W') (e : A) :
    e ∈ boundary G (pull σ S) ↔ τ e ∈ boundary G' S := by
  simp [boundary, mem_pull, h.src, h.tgt]

theorem isTest (h : Renames G G' a a' σ τ) {S : Finset W'} (hS : IsTest G' S) :
    IsTest G (pull σ S) := by
  obtain ⟨e, he⟩ := hS
  exact ⟨τ.symm e, (h.mem_boundary S _).2 (by simpa using he)⟩

theorem sum_boundary (h : Renames G G' a a' σ τ) (S : Finset W') :
    ∑ e ∈ boundary G (pull σ S), a e = ∑ e ∈ boundary G' S, a' e :=
  Finset.sum_equiv τ (fun e => h.mem_boundary S e) fun e _ => (h.scale e).symm

theorem testScale (h : Renames G G' a a' σ τ) (S : Finset W') :
    testScale G a (pull σ S) = MinCostFlowRandomizedNearLinear.testScale G' a' S := by
  rw [MinCostFlowRandomizedNearLinear.testScale, MinCostFlowRandomizedNearLinear.testScale,
    h.sum_boundary]

theorem testMatrix [Fintype W'] (h : Renames G G' a a' σ τ) (S : T → Finset W') (e : A) (j : T) :
    testMatrix G a (fun j => pull σ (S j)) e j =
      MinCostFlowRandomizedNearLinear.testMatrix G' a' S (τ e) j := by
  rw [testMatrix_apply, testMatrix_apply, h.testScale, h.scale, h.src, h.tgt, ind_pull, ind_pull]

omit [Fintype A] [Fintype A'] in
/-- The matrix `B^T`. -/
theorem incidence_mulVec [Fintype W'] (h : Renames G G' a a' σ τ) (χ : W → ℝ) (e : A) :
    ((incidence G')ᵀ *ᵥ (χ ∘ σ.symm)) (τ e) = ((incidence G)ᵀ *ᵥ χ) e := by
  rw [incidence_transpose_mulVec, incidence_transpose_mulVec, h.src, h.tgt]
  simp

end Renames

variable [Fintype T] {M : Matrix A T ℝ} {M' : Matrix A' T ℝ} {rule : A → ℝ → ℝ × ℝ}
  {rule' : A' → ℝ → ℝ × ℝ} {r : T → ℝ} {D ε : ℝ}

omit [Fintype A] [Fintype A'] in
theorem rowProduct_rename (hM : ∀ e j, M e j = M' (τ e) j) (hr : ∀ e, rule e = rule' (τ e))
    (u : A → ℝ) (π : T → ℝ) (e : A) :
    rowProduct M' rule' (u ∘ τ.symm) π (τ e) = rowProduct M rule u π e := by
  funext z
  have : (M' *ᵥ π) (τ e) = (M *ᵥ π) e := Finset.sum_congr rfl fun j _ => by simp [hM]
  simp [rowProduct, hr, this]

theorem isWitness_rename (hM : ∀ e j, M e j = M' (τ e) j) (hr : ∀ e, rule e = rule' (τ e))
    {u : A → ℝ} {π : T → ℝ} (h : IsWitness M rule r D ε u π) :
    IsWitness M' rule' r D ε (u ∘ τ.symm) π := by
  refine ⟨?_, ?_, h.sum_π, fun z => ?_⟩
  · rw [← h.transpose_mul]
    funext j
    refine (Fintype.sum_equiv τ _ _ fun e => ?_).symm
    simp [hM]
  · refine le_trans (le_of_eq ?_) h.sum_ustar
    exact (Fintype.sum_equiv τ _ _ fun e => by simp).symm
  · refine (h.product_ge fun e => z (τ e)).trans (le_of_eq ?_)
    exact Fintype.sum_equiv τ _ _ fun e => by rw [rowProduct_rename hM hr]

/-- A row average with the old names of the rows. -/
def pullAverage (τ : A ≃ A') (B : RowAverage A') : RowAverage A where
  args e := B.args (τ e)
  weight e := B.weight (τ e)
  weight_nonneg e := B.weight_nonneg (τ e)
  weight_sum e := B.weight_sum (τ e)

theorem isPriceCalculation_rename (hM : ∀ e j, M e j = M' (τ e) j)
    (hr : ∀ e, rule e = rule' (τ e)) {v : T → ℝ} {B : RowAverage A'}
    (h : IsPriceCalculation M' rule' r D ε v B) :
    IsPriceCalculation M rule r D ε v (pullAverage τ B) := by
  intro u π hw
  obtain ⟨h1, h2, h3⟩ := h _ _ (isWitness_rename hM hr hw)
  have havg : ∀ (φ : A → ℝ → ℝ) (φ' : A' → ℝ → ℝ), (∀ e, φ e = φ' (τ e)) → ∀ e,
      (pullAverage τ B).avg φ e = B.avg φ' (τ e) := fun φ φ' hφ e => by
    simp [RowAverage.avg, pullAverage, hφ]
  refine ⟨fun j => ?_, fun e => ?_, ?_⟩
  · have e1 : (Mᵀ *ᵥ (pullAverage τ B).avg fun e z => (rule e z).1) j =
        (M'ᵀ *ᵥ B.avg fun e z => (rule' e z).1) j :=
      Fintype.sum_equiv τ _ _ fun e => by
        rw [havg _ (fun e z => (rule' e z).1) fun e => by rw [hr]]
        simp [hM]
    rw [e1]
    exact h1 j
  · have e1 : (M *ᵥ v) e = (M' *ᵥ v) (τ e) := Finset.sum_congr rfl fun j _ => by simp [hM]
    rw [havg _ (fun e z => (rule' e z).2) (fun e => by rw [hr]), e1]
    exact h2 _
  · have e1 : ∑ e, (pullAverage τ B).avg (rowProduct M rule u π) e =
        ∑ e, B.avg (rowProduct M' rule' (u ∘ τ.symm) π) e :=
      Fintype.sum_equiv τ _ _ fun e => havg _ _ (fun e => (rowProduct_rename hM hr u π e).symm) e
    rw [e1]
    exact h3

end MinCostFlowRandomizedNearLinear.Lemma4_13
