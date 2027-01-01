module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.EdgeProgram
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.CalcProgram
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.FinalProgram

/-!
# Lemma 4.13: the program of Algorithm 3

The steps in their order, and the time of the two programs that Algorithm 3 calls.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

/-- The time of Lemma 5.3 for the split graph. -/
theorem time_tests {A : StoredInstance} (hB : Bounds A) :
    (A.n + 1 + A.k + 2 * A.k) * kappa A.h ^ 9 ≤ 4 * 512 ^ 9 * (budget A + 1) := by
  have h1 := kappa_lt (h := A.h) (by have := hB.h_ge; omega)
  rw [← kappa_eq] at h1
  calc _ ≤ 4 * A.k * (512 * A.h) ^ 9 :=
        Nat.mul_le_mul (by have := hB.n_lt; omega) (Nat.pow_le_pow_left h1.le _)
    _ = 4 * 512 ^ 9 * budget A := by rw [budget, mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- The time of Lemma 5.6: `D L² h τ / ε = O(D h^9)`, since `1/ε = O(κ^5)`. -/
theorem time_calc {A : StoredInstance} (hB : Bounds A) :
    A.k * 2 ^ 18 * (1 * 2 ^ (kappaExp A.h + 1)) ^ 2 * (256 * A.h) * (256 * A.h) *
      2 ^ (28 + bigQExp A.h) ≤ 2 ^ 133 * 512 ^ 7 * (budget A + 1) := by
  have h1 := kappa_lt (h := A.h) (by have := hB.h_ge; omega)
  have h2 : 2 ^ bigQExp A.h ≤ 2 ^ 69 * (2 ^ kappaExp A.h) ^ 5 := by
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) ((Nat.div_mul_le_self _ _).trans (by omega))
  calc _ = A.k * 2 ^ 18 * (2 ^ kappaExp A.h * 2) ^ 2 * (256 * A.h) * (256 * A.h) *
        (2 ^ 28 * 2 ^ bigQExp A.h) := by rw [Nat.one_mul, pow_succ 2 (kappaExp A.h), pow_add 2 28]
    _ ≤ A.k * 2 ^ 18 * (2 ^ kappaExp A.h * 2) ^ 2 * (256 * A.h) * (256 * A.h) *
        (2 ^ 28 * (2 ^ 69 * (2 ^ kappaExp A.h) ^ 5)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ 133 * A.k * A.h ^ 2 * (2 ^ kappaExp A.h) ^ 7 := by
      generalize 2 ^ kappaExp A.h = κ
      ring
    _ ≤ 2 ^ 133 * A.k * A.h ^ 2 * (512 * A.h) ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1.le _)
    _ = 2 ^ 133 * 512 ^ 7 * budget A := by rw [budget, mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- The programs of Lemmas 5.3 and 5.6, with what the time bound needs of them. -/
structure Calls (F₁ : TestInput × List Bool → TestOutput)
    (F₂ : CalcInput ℕ ℤ → Option (List ℤ)) : Prop where
  tests : ∀ X, X.IsValid → ∀ β, β.length = testBits X.h → (F₁ (X, β)).IsTestList X
  tests_run : Computes (TestInput.layout.prod .bits) TestOutput.layout F₁
    (fun x => x.1.IsValid ∧ x.2.length = testBits x.1.h) (fun x => x.1.h)
    (fun x => (x.1.G.n + x.1.G.m) * kappa x.1.h ^ 9)
  calc_le : ∀ X, X.IsValid EdgeRuleGood (fun h => 256 * h) → ∀ out, F₂ X = some out →
    out.length = X.cols ∧ ∀ a ∈ out, |a| ≤ 2 ^ (300 * X.h)
  calc_run : Computes (CalcInput.layout .nat .int) Layout.int.list.option F₂
    (CalcInput.IsValid EdgeRuleGood fun h => 256 * h) (fun X => X.h)
    (fun X => X.D * X.L ^ 2 * X.h * (256 * X.par) * 2 ^ X.q)

variable {Γ : Type*} {G : Layout Γ} {D : Γ → Prop} {A : Γ → StoredInstance} {j : Γ → ℕ}
  {p : Γ → List ℤ} {β : Γ → List Bool} {F₁ : TestInput × List Bool → TestOutput}
  {F₂ : CalcInput ℕ ℤ → Option (List ℤ)}

/-- What is known after the tests are found. -/
structure Tested (A : StoredInstance) (j : ℕ) (p : List ℤ) (E : List EdgeData) (T : TestOutput) :
    Prop where
  good : Good A j p
  edges : E = edgeList A j p
  exp_le : ∀ e < 2 * A.k, expOf A (costOf A j p e) ≤ 20 * A.h
  tests : T.IsTestList (testInput A (edgeList A j p))

section Stages

variable {E : Γ → List EdgeData} {T : Γ → TestOutput} {R : Γ → List (List (ℕ × Bool))}
  {b : Γ → List ℕ} {o : Γ → Option (List ℤ)}
  (hF : Calls F₁ F₂) (hA : Held G StoredInstance.layout A) (hj : Held G .nat j)
  (hp : Held G Layout.int.list p) (hE : Held G edgeLayout.list E)
  (hT : Held G TestOutput.layout T) (hR : Held G signLayout R) (hb : Held G Layout.nat.list b)
  (hD : ∀ x, D x → Tested (A x) (j x) (p x) (E x) (T x))

include hT in
theorem m_program {h t : Γ → ℕ} : Computes G .nat (fun x => (T x).tests.length) D h t :=
  length (held_tests hT).run

include hF hA hj hp hT hb hD in
/-- The price calculation is done. -/
theorem stage₅ (ho : Held G Layout.int.list.option o)
    (hx : ∀ x, D x → b x = scaleExps (A x) (E x) (signRows (A x) (E x) (T x)) (T x).tests.length ∧
      o x = F₂ (calcInput (A x) (E x) (signRows (A x) (E x) (T x)) (b x) (T x).tests.length)) :
    Computes G Layout.int.list.option
      (fun x => (o x).map (finalPrices (A x) (j x) (p x) (T x) (b x))) D (fun x => (A x).h)
      fun x => budget (A x) := by
  have h₁ : Computes (G.prod Layout.int.list) Layout.int.list
      (fun x => finalPrices (A x.1) (j x.1) (p x.1) (T x.1) (b x.1) x.2)
      (fun x => D x.1 ∧ o x.1 = some x.2) (fun x => (A x.1).h) fun x => budget (A x.1) :=
    finalPrices_program (A := fun x : Γ × List ℤ => A x.1) hA.lift hj.lift hp.lift hT.lift hb.lift
      held_last fun x h => by
        have h1 := hD _ h.1
        obtain ⟨h2, h3⟩ := hx _ h.1
        rw [h.2, h2, h1.edges] at h3
        have h4 := hF.calc_le _ (isValid_calcOf h1.good.bounds h1.tests h1.exp_le h1.good.j_le
          h1.good.prices) _ h3.symm
        refine ⟨h1.good, h1.tests, ?_, h4.1, h4.2⟩
        rw [h2, h1.edges]
        exact scalesGood h1.good h1.tests
  exact optionMap (D := D) (h := fun x => (A x).h) (t := fun x => budget (A x)) ho h₁

include hF hA hj hp hE hT hR hb hD in
/-- The scales are known. -/
theorem stage₄ (hx : ∀ x, D x → R x = signRows (A x) (E x) (T x) ∧
      b x = scaleExps (A x) (E x) (R x) (T x).tests.length) :
    Computes G Layout.int.list.option
      (fun x => (F₂ (calcInput (A x) (E x) (R x) (b x) (T x).tests.length)).map
        (finalPrices (A x) (j x) (p x) (T x) (b x))) D (fun x => (A x).h)
      fun x => budget (A x) := by
  have h₁ : Computes G (CalcInput.layout .nat .int)
      (fun x => calcInput (A x) (E x) (R x) (b x) (T x).tests.length) D (fun x => (A x).h)
      fun x => budget (A x) := by
    refine calcInput_program hA hE hR hb (fun x h => ?_) (fun x h => ?_) (m_program hT)
    · have h1 := hD x h
      refine ⟨h1.good.bounds, ?_, ?_⟩
      · rw [h1.edges]; exact edgesGood h1.good
      · rw [(hx x h).1, h1.edges]; exact rowsGood h1.good h1.tests
    · have h1 := hD x h
      rw [(hx x h).2, (hx x h).1, h1.edges]
      exact scalesGood h1.good h1.tests
  have h₂ : Computes G Layout.int.list.option
      (fun x => F₂ (calcInput (A x) (E x) (R x) (b x) (T x).tests.length)) D (fun x => (A x).h)
      fun x => budget (A x) := by
    refine app hF.calc_run h₁ (fun x h => ?_) (2 ^ 133 * 512 ^ 7) (fun x h => ?_) fun x h => ?_
    · have h1 := hD x h
      rw [(hx x h).2, (hx x h).1, h1.edges]
      exact isValid_calcOf h1.good.bounds h1.tests h1.exp_le h1.good.j_le h1.good.prices
    · exact Nat.mul_le_mul (by norm_num) (Nat.le_succ _)
    · exact time_calc (hD x h).good.bounds
  exact memo h₂ (stage₅ (A := fun x : Γ × Option (List ℤ) => A x.1) (E := fun x => E x.1) hF hA.lift
    hj.lift hp.lift hT.lift hb.lift (fun x h => hD _ h.1) held_last fun x h => by
      have h1 := hx _ h.1
      exact ⟨by rw [h1.2, h1.1], by rw [h.2, h1.1]⟩)

include hF hA hj hp hE hT hD in
/-- The tests are known. -/
theorem stage₃ : Computes G Layout.int.list.option
      (fun x => (F₂ (calcInput (A x) (E x) (signRows (A x) (E x) (T x))
        (scaleExps (A x) (E x) (signRows (A x) (E x) (T x)) (T x).tests.length)
        (T x).tests.length)).map (finalPrices (A x) (j x) (p x) (T x)
          (scaleExps (A x) (E x) (signRows (A x) (E x) (T x)) (T x).tests.length))) D
      (fun x => (A x).h) fun x => budget (A x) := by
  have hE' : ∀ x, D x → EdgesGood (A x) (E x) := fun x h => by
    rw [(hD x h).edges]; exact edgesGood (hD x h).good
  have h₁ : Computes G signLayout (fun x => signRows (A x) (E x) (T x)) D (fun x => (A x).h)
      fun x => budget (A x) :=
    signRows_program hE hT (fun x h => ⟨(hD x h).good.bounds, hE' x h,
      testsGood (hD x h).good (hD x h).tests⟩) hA
  have h₂ : Computes (G.prod signLayout) Layout.nat.list
      (fun x => scaleExps (A x.1) (E x.1) x.2 (T x.1).tests.length)
      (fun x => D x.1 ∧ x.2 = signRows (A x.1) (E x.1) (T x.1)) (fun x => (A x.1).h)
      fun x => budget (A x.1) :=
    scaleExps_program (A := fun x : Γ × List (List (ℕ × Bool)) => A x.1) hA.lift hE.lift held_last
      (fun x h => ⟨(hD _ h.1).good.bounds, hE' _ h.1, by
        rw [h.2, (hD _ h.1).edges]; exact rowsGood (hD _ h.1).good (hD _ h.1).tests⟩)
      (m_program hT.lift)
  have h₃ := memo h₂ (stage₄ (A := fun x : (Γ × List (List (ℕ × Bool))) × List ℕ => A x.1.1)
    (j := fun x => j x.1.1) (p := fun x => p x.1.1) (E := fun x => E x.1.1) (T := fun x => T x.1.1)
    (R := fun x => x.1.2) (b := fun x => x.2) hF hA.lift.lift hj.lift.lift hp.lift.lift hE.lift.lift
    hT.lift.lift held_last.lift held_last (fun x h => hD _ h.1.1) fun x h => ⟨h.1.2, h.2⟩)
  exact memo h₁ h₃

end Stages

section Whole

variable (hF : Calls F₁ F₂) (hA : Held G StoredInstance.layout A) (hj : Held G .nat j)
  (hp : Held G Layout.int.list p) (hβ : Held G .bits β)
  (hD : ∀ x, D x → Good (A x) (j x) (p x) ∧ (β x).length = testBits (A x).h)

include hF hA hj hp hβ hD in
/-- **Algorithm 3** takes `O(D h^9)` word operations. -/
theorem priceChange_program : Computes G Layout.int.list.option
    (fun x => priceChange F₁ F₂ ((A x, j x, p x), β x)) D (fun x => (A x).h)
    fun x => budget (A x) := by
  have h₁ := edgeList_program hA hj hp fun x h => (hD x h).1
  have hE' : ∀ x : Γ × List EdgeData, D x.1 ∧ x.2 = edgeList (A x.1) (j x.1) (p x.1) →
      Bounds (A x.1) ∧ EdgesGood (A x.1) x.2 := fun x h =>
    ⟨(hD _ h.1).1.bounds, by rw [h.2]; exact edgesGood (hD _ h.1).1⟩
  have h₂ := failed_program (A := fun x : Γ × List EdgeData => A x.1) (E := fun x => x.2) hA.lift
    held_last hE'
  have hv : ∀ x : Γ × List EdgeData, (D x.1 ∧ x.2 = edgeList (A x.1) (j x.1) (p x.1)) ∧
      failed (A x.1) x.2 = false → (testInput (A x.1) x.2).IsValid ∧
        ∀ e < 2 * (A x.1).k, expOf (A x.1) (costOf (A x.1) (j x.1) (p x.1) e) ≤ 20 * (A x.1).h := by
    rintro x ⟨⟨h, h1⟩, h2⟩
    rw [h1] at h2 ⊢
    exact ⟨isValid_testInput (hD _ h).1.bounds (failed_eq_false.1 h2), failed_eq_false.1 h2⟩
  have h₃ : Computes (G.prod edgeLayout.list) TestOutput.layout
      (fun x => F₁ (testInput (A x.1) x.2, β x.1))
      (fun x => (D x.1 ∧ x.2 = edgeList (A x.1) (j x.1) (p x.1)) ∧ failed (A x.1) x.2 = false)
      (fun x => (A x.1).h) fun x => budget (A x.1) := by
    refine app hF.tests_run (pair (restrict (testInput_program (A := fun x : Γ × List EdgeData =>
      A x.1) (E := fun x => x.2) hA.lift held_last hE') fun x h => h.1) hβ.lift.run)
      (fun x h => ⟨(hv x h).1, (hD _ h.1.1).2⟩) (4 * 512 ^ 9) (fun x h => ?_) fun x h => ?_
    · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    · refine le_trans (le_of_eq ?_) (time_tests (hD _ h.1.1).1.bounds)
      rw [h.1.2]
      exact congrArg (fun a => (_ + a) * _) (m_testInput (hD _ h.1.1).1.bounds _ _)
  have h₄ := memo h₃ (stage₃ (A := fun x : (Γ × List EdgeData) × TestOutput => A x.1.1)
    (j := fun x => j x.1.1) (p := fun x => p x.1.1) (E := fun x => x.1.2) (T := fun x => x.2) hF
    hA.lift.lift hj.lift.lift hp.lift.lift held_last.lift held_last fun x h => by
      obtain ⟨h5, h6⟩ := h
      refine ⟨(hD _ h5.1.1).1, h5.1.2, (hv _ h5).2, ?_⟩
      have h7 := hF.tests _ (hv _ h5).1 (β x.1.1) (hD _ h5.1.1).2
      rw [h6]
      rw [h5.1.2] at h7 ⊢
      exact h7)
  exact memo h₁ (ite h₂ none_program h₄)

end Whole

end MinCostFlowRandomizedNearLinear.Lemma4_13
