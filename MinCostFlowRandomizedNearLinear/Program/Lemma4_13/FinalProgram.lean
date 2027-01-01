module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Env
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Correct

/-!
# Lemma 4.13: the program for the new prices
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

variable {Γ : Type*} {G : Layout Γ} {D : Γ → Prop} {A : Γ → StoredInstance} {j : Γ → ℕ}
  {p : Γ → List ℤ} {T : Γ → TestOutput} {b : Γ → List ℕ} {o W P : Γ → List ℤ}
  (hA : Held G StoredInstance.layout A) (hj : Held G .nat j) (hp : Held G Layout.int.list p)
  (hT : Held G TestOutput.layout T) (hb : Held G Layout.nat.list b)

/-- The amounts `priceStep` for all tests. -/
def stepList (A : StoredInstance) (j : ℕ) (T : TestOutput) (b : List ℕ) (o : List ℤ) : List ℤ :=
  (List.range T.tests.length).map (priceStep A j b o)

/-- The data that the last steps use. -/
structure FinalGood (A : StoredInstance) (j : ℕ) (p : List ℤ) (T : TestOutput) (b : List ℕ)
    (o : List ℤ) : Prop where
  good : Good A j p
  tests : T.IsTestList (testInput A (edgeList A j p))
  scales : ScalesGood A b T.tests.length
  length_eq : o.length = T.tests.length
  le : ∀ a ∈ o, |a| ≤ 2 ^ (300 * (256 * A.h))

include hA hj hT hb in
theorem stepList_program (ho : Held G Layout.int.list o)
    (hD : ∀ x, D x → FinalGood (A x) (j x) (p x) (T x) (b x) (o x)) :
    Computes G Layout.int.list (fun x => stepList (A x) (j x) (T x) (b x) (o x)) D (fun x => (A x).h)
      fun x => budget (A x) := by
  have hκ : Computes (G.prod .nat) .nat (fun x => kappaExp (A x.1).h)
      (fun x => D x.1 ∧ x.2 < (T x.1).tests.length) (fun x => (A x.1).h) fun x => (A x.1).h :=
    kappaExp_program hA.lift 1 fun _ _ => by omega
  have sκ : ∀ x : Γ × ℕ, D x.1 ∧ x.2 < (T x.1).tests.length →
      kappaExp (A x.1).h + 2 ≤ 3 * ((A x.1).h + 1) := fun x hx => by
    have := (kappaExp_le (hD x.1 hx.1).good.bounds.h_ge).1; omega
  have h₁ : Computes (G.prod .nat) .nat (fun x => (kappaExp (A x.1).h + 2) / 2)
      (fun x => D x.1 ∧ x.2 < (T x.1).tests.length) (fun x => (A x.1).h) fun x => (A x.1).h :=
    congr (shr (add hκ (num 2) (K := 3) (small_of_le 3 fun x hx => by have := sκ x hx; omega)
      (small_num 2)) (num 1) (small_of_le 3 sκ) (small_num 1)) fun _ _ => by rw [pow_one]
  have h₂ : Computes (G.prod .nat) .nat (fun x => (kappaExp (A x.1).h + 2) / 2 * 2)
      (fun x => D x.1 ∧ x.2 < (T x.1).tests.length) (fun x => (A x.1).h) fun x => (A x.1).h :=
    congr (shl h₁ (num 1) (K := 3) (small_of_le 3 fun x hx => by have := sκ x hx; omega) (K' := 1)
      fun _ _ => by omega) fun _ _ => by rw [pow_one]
  have h₃ : Computes (G.prod .nat) .nat
      (fun x => 68 + (kappaExp (A x.1).h + 2) / 2 * 2 + j x.1 + (b x.1).getD x.2 0)
      (fun x => D x.1 ∧ x.2 < (T x.1).tests.length) (fun x => (A x.1).h) fun x => (A x.1).h := by
    refine add (K := 100) (K' := 21) (add (K := 80) (K' := 18) (add (K' := 3) (num 68) h₂ (small_num 68)
      (small_of_le _ fun x hx => ?_)) hj.lift.run (small_of_le _ fun x hx => ?_)
      (small_of_le _ fun x hx => ?_)) (get hb.lift.run held_last.run 0 fun x hx => ?_)
      (small_of_le _ fun x hx => ?_) (small_of_le _ fun x hx => ?_)
    · have := sκ x hx; omega
    · have := sκ x hx; omega
    · have := (hD x.1 hx.1).good.j_le; omega
    · rw [(hD x.1 hx.1).scales.length_eq]; exact hx.2
    · have := sκ x hx
      have := (hD x.1 hx.1).good.j_le
      omega
    · have := (hD x.1 hx.1).scales.getD _ hx.2; omega
  have s₃ : Small (fun x : Γ × ℕ => D x.1 ∧ x.2 < (T x.1).tests.length) (fun x => (A x.1).h) 121
      fun x => 68 + (kappaExp (A x.1).h + 2) / 2 * 2 + j x.1 + (b x.1).getD x.2 0 :=
    small_of_le _ fun x hx => by
      have := sκ x hx
      have := (hD x.1 hx.1).good.j_le
      have := (hD x.1 hx.1).scales.getD _ hx.2
      omega
  have h₄ : Computes (G.prod .nat) .int (fun x => (o x.1).getD x.2 0 * 2 ^ (42 * (A x.1).h -
      (68 + (kappaExp (A x.1).h + 2) / 2 * 2 + j x.1 + (b x.1).getD x.2 0)))
      (fun x => D x.1 ∧ x.2 < (T x.1).tests.length) (fun x => (A x.1).h) fun x => (A x.1).h := by
    refine intShl (K := 76800) (K' := 42) (get ho.lift.run held_last.run 0 fun x hx => ?_)
      (sub (mulConst 42 (held_h hA.lift).run) h₃ (small_mulConst 42) s₃)
      (intSmall _ fun x hx => ?_) fun _ _ => by omega
    · rw [(hD x.1 hx.1).length_eq]; exact hx.2
    · refine (abs_getD_le (by positivity) (hD x.1 hx.1).le _).trans (le_of_eq ?_)
      rw [← Nat.mul_assoc]
  have s₄ : IntSmall (fun x : Γ × ℕ => D x.1 ∧ x.2 < (T x.1).tests.length) (fun x => (A x.1).h) 76842
      fun x => (o x.1).getD x.2 0 * 2 ^ (42 * (A x.1).h -
        (68 + (kappaExp (A x.1).h + 2) / 2 * 2 + j x.1 + (b x.1).getD x.2 0)) :=
    intSmall _ fun x hx => (abs_priceStep_le (hD x.1 hx.1).good.bounds (hD x.1 hx.1).le _).1
  have h₅ : Computes (G.prod .nat) .int (fun x => priceStep (A x.1) (j x.1) (b x.1) (o x.1) x.2)
      (fun x => D x.1 ∧ x.2 < (T x.1).tests.length) (fun x => (A x.1).h) fun x => (A x.1).h :=
    intSub (intShl h₄ (num 16) s₄ (K' := 16) fun _ _ => by omega) h₄
      (intSmall_shl s₄ (K' := 16) fun _ _ => by omega) s₄
  exact mapRange (h := fun x => (A x).h) (u := fun x => (A x).h) (length (held_tests hT).run) h₅ _
    fun x hx => loop_h_le (hD x hx).good.bounds (testsGood (hD x hx).good (hD x hx).tests).tests_le

include hA hp hT in
/-- The new prices before they are grounded. -/
theorem rawPrices_program (hW : Held G Layout.int.list W)
    (hD : ∀ x, D x → Good (A x) (j x) (p x) ∧
      (T x).IsTestList (testInput (A x) (edgeList (A x) (j x) (p x))) ∧
      (W x).length = (T x).tests.length ∧ ∀ a ∈ W x, |a| ≤ 2 ^ (77000 * (A x).h)) :
    Computes G Layout.int.list (fun x => rawPrices (A x) (p x) (T x) (W x)) D (fun x => (A x).h)
      fun x => budget (A x) := by
  let D' : Γ × ℕ → Prop := fun x => D x.1 ∧ x.2 < (A x.1).n + 1 + (A x.1).k
  let I : Γ × ℕ → ℤ → List ℕ → Prop := fun x s l =>
    |s| + (l.map fun i => |(W x.1).getD i 0|).sum ≤ 2 ^ (78000 * (A x.1).h) ∧
      ∀ i ∈ l, i < (W x.1).length
  have hnn : ∀ (x : Γ × ℕ) (l : List ℕ), 0 ≤ (l.map fun i => |(W x.1).getD i 0|).sum := fun x l =>
    List.sum_nonneg fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact abs_nonneg _
  have hf : Computes ((G.prod .nat).prod (Layout.int.prod .nat)) .int
      (fun x => x.2.1 + (W x.1.1).getD x.2.2 0) (fun x => D' x.1 ∧ ∃ l', I x.1 x.2.1 (x.2.2 :: l'))
      (fun x => (A x.1.1).h) fun x => (A x.1.1).h := by
    refine intAdd (K := 78000) (K' := 78000) held_last.fst.run (get hW.lift.lift.run
      held_last.snd.run 0 fun x hx => ?_) (intSmall _ fun x hx => ?_) (intSmall _ fun x hx => ?_)
    · obtain ⟨-, l', -, h2⟩ := hx
      exact h2 _ List.mem_cons_self
    · obtain ⟨-, l', h1, -⟩ := hx
      have := hnn x.1 (x.2.2 :: l')
      linarith
    · obtain ⟨-, l', h1, -⟩ := hx
      rw [List.map_cons, List.sum_cons] at h1
      have h3 := hnn x.1 l'
      have h4 := abs_nonneg x.2.1
      linarith
  have h₁ : Computes (G.prod .nat) .int (fun x => ((T x.1).member.getD x.2 []).foldl
      (fun s i => s + (W x.1).getD i 0) ((p x.1).getD x.2 0)) D' (fun x => (A x.1).h)
      fun x => (A x.1).h ^ 2 := by
    refine fold (h := fun x : Γ × ℕ => (A x.1).h) (u := fun x => (A x.1).h) I
      (get (held_member hT.lift).run held_last.run [] fun x hx => ?_)
      (get hp.lift.run held_last.run 0 fun x hx => ?_) hf (fun x hx => ⟨?_, fun i hi => ?_⟩)
      (fun x s y l _ h => ⟨?_, fun i hi => h.2 i (List.mem_cons_of_mem _ hi)⟩) (2 * 512) fun x hx => ?_
    · rw [(testsGood (hD _ hx.1).1 (hD _ hx.1).2.1).member_length]; exact hx.2
    · rw [(hD _ hx.1).1.prices.length_eq]; exact hx.2
    · exact abs_sum_steps_le (hD _ hx.1).1.bounds (hD _ hx.1).1.prices (hD _ hx.1).2.1
        (hD _ hx.1).2.2.2 _
    · rw [(hD _ hx.1).2.2.1]
      exact ((testsGood (hD _ hx.1).1 (hD _ hx.1).2.1).member _).2 i hi
    · have h1 := h.1
      rw [List.map_cons, List.sum_cons] at h1
      have h2 := abs_add_le s ((W x.1).getD y 0)
      dsimp only
      linarith
    · have h1 := (hD _ hx.1).1.bounds.h_ge
      have h2 := ((testsGood (hD _ hx.1).1 (hD _ hx.1).2.1).member x.2).1
      calc _ ≤ 512 * (A x.1).h * (2 * (A x.1).h) := Nat.mul_le_mul h2 (by omega)
        _ = 2 * 512 * (A x.1).h ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact mapRange (h := fun x => (A x).h) (u := fun x => (A x).h ^ 2)
    (vertices_program hA fun x hx => (hD x hx).1.bounds) h₁ (2 * 2) fun x hx =>
      loop_le (hD x hx).1.bounds (by have := (hD x hx).1.bounds.n_lt; omega) (by norm_num)

include hA in
/-- Ground the prices. -/
theorem groundPrices_program (hP : Held G Layout.int.list P)
    (hD : ∀ x, D x → Bounds (A x) ∧ (P x).length = (A x).n + 1 + (A x).k ∧
      ∀ a ∈ P x, |a| ≤ 2 ^ (78000 * (A x).h)) :
    Computes G Layout.int.list (fun x => groundPrices (A x) (P x)) D (fun x => (A x).h)
      fun x => budget (A x) := by
  have h₁ : Computes (G.prod .nat) .int (fun x => (P x.1).getD x.2 0 - (P x.1).getD (A x.1).n 0)
      (fun x => D x.1 ∧ x.2 < (A x.1).n + 1 + (A x.1).k) (fun x => (A x.1).h) fun x => (A x.1).h :=
    intSub (K := 78000) (K' := 78000) (get hP.lift.run held_last.run 0 fun x hx => by
        rw [(hD _ hx.1).2.1]; exact hx.2)
      (get hP.lift.run (held_n hA.lift).run 0 fun x hx => by rw [(hD _ hx.1).2.1]; omega)
      (intSmall _ fun x hx => abs_getD_le (by positivity) (hD _ hx.1).2.2 _)
      (intSmall _ fun x hx => abs_getD_le (by positivity) (hD _ hx.1).2.2 _)
  exact mapRange (h := fun x => (A x).h) (u := fun x => (A x).h)
    (vertices_program hA fun x hx => (hD x hx).1) h₁ (2 * 2) fun x hx =>
      loop_h_le (hD x hx).1 (by have := (hD x hx).1.n_lt; omega)

include hA hj hp hT hb in
/-- All steps after the price calculation. -/
theorem finalPrices_program (ho : Held G Layout.int.list o)
    (hD : ∀ x, D x → FinalGood (A x) (j x) (p x) (T x) (b x) (o x)) :
    Computes G Layout.int.list (fun x => finalPrices (A x) (j x) (p x) (T x) (b x) (o x)) D
      (fun x => (A x).h) fun x => budget (A x) := by
  have hW : ∀ x, D x → ∀ a ∈ stepList (A x) (j x) (T x) (b x) (o x), |a| ≤ 2 ^ (77000 * (A x).h) :=
    fun x hx => abs_steps_le (hD x hx).good.bounds (hD x hx).le
  have h₁ : Computes (G.prod Layout.int.list) Layout.int.list
      (fun x => rawPrices (A x.1) (p x.1) (T x.1) x.2)
      (fun x => D x.1 ∧ x.2 = stepList (A x.1) (j x.1) (T x.1) (b x.1) (o x.1)) (fun x => (A x.1).h)
      fun x => budget (A x.1) :=
    rawPrices_program (A := fun x : Γ × List ℤ => A x.1) (j := fun x => j x.1) hA.lift hp.lift hT.lift
      held_last fun x hx => ⟨(hD _ hx.1).good, (hD _ hx.1).tests, by rw [hx.2]; simp [stepList], by
        rw [hx.2]; exact hW _ hx.1⟩
  have h₂ := memo (stepList_program hA hj hT hb ho hD) h₁
  have h₃ : Computes (G.prod Layout.int.list) Layout.int.list (fun x => groundPrices (A x.1) x.2)
      (fun x => D x.1 ∧ x.2 = rawPrices (A x.1) (p x.1) (T x.1)
        (stepList (A x.1) (j x.1) (T x.1) (b x.1) (o x.1))) (fun x => (A x.1).h)
      fun x => budget (A x.1) :=
    groundPrices_program (A := fun x : Γ × List ℤ => A x.1) hA.lift held_last fun x hx =>
      ⟨(hD _ hx.1).good.bounds, by rw [hx.2]; simp [rawPrices], by
        rw [hx.2]
        exact abs_rawPrices_le (hD _ hx.1).good.bounds (hD _ hx.1).good.prices (hD _ hx.1).tests
          (hW _ hx.1)⟩
  exact memo h₂ h₃

end MinCostFlowRandomizedNearLinear.Lemma4_13
