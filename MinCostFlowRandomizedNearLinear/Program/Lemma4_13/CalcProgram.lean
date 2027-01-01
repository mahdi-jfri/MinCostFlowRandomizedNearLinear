module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.TestProgram

/-!
# Lemma 4.13: the program for the input of Lemma 5.6
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

variable {Γ : Type*} {G : Layout Γ} {D : Γ → Prop} {A : Γ → StoredInstance}
  {E : Γ → List EdgeData} {R : Γ → List (List (ℕ × Bool))} {m : Γ → ℕ} {b : Γ → List ℕ}
  (hA : Held G StoredInstance.layout A) (hE : Held G edgeLayout.list E)
  (hR : Held G signLayout R) (hb : Held G Layout.nat.list b)
  (hD : ∀ x, D x → Bounds (A x) ∧ EdgesGood (A x) (E x) ∧ RowsGood (A x) (R x) (m x))
  (hs : ∀ x, D x → ScalesGood (A x) (b x) (m x))

/-- `q = 28 + log Q`. -/
theorem q_program {h t : Γ → ℕ} {a : Γ → ℕ} (ha : Computes G .nat a D h t) (K : ℕ)
    (sa : ∀ x, D x → a x ≤ K * (h x + 1)) :
    Computes G .nat (fun x => 28 + (69 + 5 * a x) / 2 * 2) D h t := by
  have s₁ : ∀ x, D x → 69 + 5 * a x ≤ (69 + 5 * K) * (h x + 1) := fun x hx => by
    have := sa x hx
    have e : (69 + 5 * K) * (h x + 1) = 69 * h x + 69 + 5 * (K * (h x + 1)) := by ring
    omega
  have h₁ := add (num 69) (mulNum 5 ha K sa) (small_num 69) (K' := 69 + 5 * K)
    (small_of_le _ fun x hx => (Nat.le_add_left _ _).trans (s₁ x hx))
  have h₂ : Computes G .nat (fun x => (69 + 5 * a x) / 2) D h t :=
    congr (shr h₁ (num 1) (small_of_le _ s₁) (small_num 1)) fun _ _ => by rw [pow_one]
  have h₃ : Computes G .nat (fun x => (69 + 5 * a x) / 2 * 2) D h t :=
    congr (shl h₂ (num 1) (K' := 1) (small_of_le _ fun x hx => (Nat.div_le_self _ _).trans (s₁ x hx))
      fun _ _ => by omega) fun _ _ => by rw [pow_one]
  exact add (num 28) h₃ (small_num 28) (small_of_le _ fun x hx =>
    (Nat.div_mul_le_self _ _).trans (s₁ x hx))

include hA hE hR hb hD hs in
/-- The rows of the test matrix. -/
theorem rows_program : Computes G SparseRows.layout
    (fun x => (calcInput (A x) (E x) (R x) (b x) (m x)).rows) D (fun x => (A x).h)
    fun x => budget (A x) := by
  have h₁ : Computes ((G.prod .nat).prod (Layout.nat.prod .bool)) .nat
      (fun x => ((E x.1.1).getD x.1.2 (0, 0, 0, 0, 0)).2.2.2.2 + 16 + (b x.1.1).getD x.2.1 0 -
        20 * (A x.1.1).h)
      (fun x => (D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k) ∧ x.2 ∈ (R x.1.1).getD x.1.2 [])
      (fun x => (A x.1.1).h) fun x => (A x.1.1).h := by
    have s₁ : Small (fun x : (Γ × ℕ) × ℕ × Bool => (D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k) ∧
        x.2 ∈ (R x.1.1).getD x.1.2 []) (fun x => (A x.1.1).h) 41
        fun x => ((E x.1.1).getD x.1.2 (0, 0, 0, 0, 0)).2.2.2.2 := small_of_le 41 fun x hx => by
      have := ((hD _ hx.1.1).2.1.getD _ hx.1.2).exp
      omega
    have h16 := small_add s₁ (small_num 16)
    have hlt : ∀ x : (Γ × ℕ) × ℕ × Bool, (D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k) ∧
        x.2 ∈ (R x.1.1).getD x.1.2 [] → x.2.1 < m x.1.1 := fun x hx =>
      ((hD _ hx.1.1).2.2.row _ hx.1.2).2 _ hx.2
    have s₂ : Small (fun x : (Γ × ℕ) × ℕ × Bool => (D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k) ∧
        x.2 ∈ (R x.1.1).getD x.1.2 []) (fun x => (A x.1.1).h) 21
        fun x => (b x.1.1).getD x.2.1 0 := small_of_le 21 fun x hx => by
      have := (hs _ hx.1.1).getD _ (hlt x hx)
      omega
    exact sub (add (add (snd (snd (snd (snd (edge_program (A := fun x => A x.1.1) hE.lift.lift
      held_last.lift.run (fun x hx => hx.1.2) fun x hx => (hD _ hx.1.1).2.1))))) (num 16) s₁
      (small_num 16)) (get hb.lift.lift.run held_last.fst.run 0 fun x hx => by
        rw [(hs _ hx.1.1).length_eq]; exact hlt x hx) h16 s₂)
      (mulConst 20 (held_h hA.lift.lift).run) (small_add h16 s₂) (small_mulConst 20)
  have h₂ : Computes (G.prod .nat) (Layout.nat.prod (Layout.bool.prod .nat)).list
      (fun x => ((R x.1).getD x.2 []).map fun a => (a.1, a.2,
        ((E x.1).getD x.2 (0, 0, 0, 0, 0)).2.2.2.2 + 16 + (b x.1).getD a.1 0 - 20 * (A x.1).h))
      (fun x => D x.1 ∧ x.2 < 2 * (A x.1).k) (fun x => (A x.1).h) fun x => (A x.1).h ^ 2 :=
    map (D := fun x : Γ × ℕ => D x.1 ∧ x.2 < 2 * (A x.1).k) (h := fun x => (A x.1).h)
      (u := fun x => (A x.1).h) (get hR.lift.run held_last.run [] fun x hx => by
        rw [(hD x.1 hx.1).2.2.length_eq]; exact hx.2)
      (pair held_last.fst.run (pair held_last.snd.run h₁)) _ fun x hx =>
        square_le (by have := (hD x.1 hx.1).1.h_ge; omega) ((hD x.1 hx.1).2.2.row _ hx.2).1
  exact mapRange (h := fun x => (A x).h) (u := fun x => (A x).h ^ 2)
    (twoK_program hA fun x hx => (hD x hx).1) h₂ _
    fun x hx => loop_le (hD x hx).1 le_rfl (by norm_num)

include hA hE hR hb hD hs in
/-- The numbers `r_j`. -/
theorem r_program (hm : ∀ {t}, Computes G .nat m D (fun x => (A x).h) t) :
    Computes G Layout.int.list (fun x => (calcInput (A x) (E x) (R x) (b x) (m x)).r) D
      (fun x => (A x).h) fun x => budget (A x) := by
  have sf : ∀ x, D x → ∀ e < 2 * (A x).k, |((E x).getD e (0, 0, 0, 0, 0)).2.2.2.1| ≤
      2 ^ (63 * (A x).h) := fun x hx e he => ((hD x hx).2.1.getD e he).flow
  have hg : Computes ((G.prod .nat).prod (Layout.nat.prod .bool)) .int
      (fun x => if x.2.2 then -((E x.1.1).getD x.1.2 (0, 0, 0, 0, 0)).2.2.2.1
        else ((E x.1.1).getD x.1.2 (0, 0, 0, 0, 0)).2.2.2.1)
      (fun x => D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k) (fun x => (A x.1.1).h) fun x => (A x.1.1).h := by
    have h₀ : Computes ((G.prod .nat).prod (Layout.nat.prod .bool)) .int
        (fun x => ((E x.1.1).getD x.1.2 (0, 0, 0, 0, 0)).2.2.2.1)
        (fun x => D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k) (fun x => (A x.1.1).h) fun x => (A x.1.1).h :=
      fst (snd (snd (snd (edge_program (A := fun x => A x.1.1) hE.lift.lift held_last.lift.run
        (fun x hx => hx.2) fun x hx => (hD _ hx.1).2.1))))
    exact ite held_last.snd.run (restrict (neg h₀ (K := 63) (intSmall 63 fun x hx =>
      sf _ hx.1 _ hx.2)) fun _ hx => hx.1) (restrict h₀ fun _ hx => hx.1)
  have sg : ∀ x, D x → ∀ e < 2 * (A x).k, ∀ a : ℕ × Bool,
      (if a.2 then -((E x).getD e (0, 0, 0, 0, 0)).2.2.2.1
        else ((E x).getD e (0, 0, 0, 0, 0)).2.2.2.1).natAbs ≤ 2 ^ (63 * (A x).h) := by
    intro x hx e he a
    have h1 := sf x hx e he
    zify
    split
    · rwa [abs_neg]
    · exact h1
  have h₁ := scatter_program hA hR hD hm hg sg
  have s₁ : ∀ x : (Γ × List ℤ) × ℕ, 2046 * (A x.1.1).h - (16 + (b x.1.1).getD x.2 0) ≤
      2046 * ((A x.1.1).h + 1) := fun _ => by omega
  have h₂ : Computes ((G.prod Layout.int.list).prod .nat) .int
      (fun x => x.1.2.getD x.2 0 * 2 ^ (2046 * (A x.1.1).h - (16 + (b x.1.1).getD x.2 0)))
      (fun x => (D x.1.1 ∧ x.1.2 = scatter (m x.1.1) (flowPairs (A x.1.1) (E x.1.1) (R x.1.1))) ∧
        x.2 < m x.1.1) (fun x => (A x.1.1).h) fun x => (A x.1.1).h := by
    refine intShl (K := 65) (get held_last.lift.run held_last.run 0 fun x hx => ?_)
      (sub (mulConst 2046 (held_h hA.lift.lift).run) (add (num 16)
        (get hb.lift.lift.run held_last.run 0 fun x hx => ?_) (small_num 16) (K' := 21)
          (small_of_le 21 fun x hx => ?_)) (small_mulConst 2046) (K' := 37)
        (small_of_le 37 fun x hx => ?_)) (intSmall 65 fun x hx => ?_) fun x _ => s₁ x
    · rw [hx.1.2, length_scatter]
      exact hx.2
    · rw [(hs _ hx.1.1).length_eq]
      exact hx.2
    · have := (hs _ hx.1.1).getD _ hx.2
      omega
    · have := (hs _ hx.1.1).getD _ hx.2
      omega
    · rw [hx.1.2]
      exact abs_getD_le (by positivity)
        (abs_getD_scatter_le (hD _ hx.1.1).1 (hD _ hx.1.1).2.2 (sg _ hx.1.1)) _
  have hm' : Computes (G.prod Layout.int.list) .nat (fun x => m x.1)
      (fun x => D x.1 ∧ x.2 = scatter (m x.1) (flowPairs (A x.1) (E x.1) (R x.1)))
      (fun x => (A x.1).h) fun x => budget (A x.1) :=
    app (hm (t := fun _ => 0)) held_self.lift.run (fun _ hx => hx.1) 1 (fun _ _ => by omega)
      fun _ _ => Nat.zero_le _
  have h₃ : Computes (G.prod Layout.int.list) Layout.int.list
      (fun x => (List.range (m x.1)).map fun i => x.2.getD i 0 *
        2 ^ (2046 * (A x.1).h - (16 + (b x.1).getD i 0)))
      (fun x => D x.1 ∧ x.2 = scatter (m x.1) (flowPairs (A x.1) (E x.1) (R x.1)))
      (fun x => (A x.1).h) fun x => budget (A x.1) :=
    mapRange (h := fun x : Γ × List ℤ => (A x.1).h) (u := fun x => (A x.1).h)
      hm' h₂ 8 fun x hx => loop_h_le (hD _ hx.1).1 (hD _ hx.1).2.2.m_le
  exact memo (F := fun x => scatter (m x) (flowPairs (A x) (E x) (R x))) h₁ h₃

include hA hE hR hb hD hs in
/-- The input of Lemma 5.6. -/
theorem calcInput_program (hm : ∀ {t}, Computes G .nat m D (fun x => (A x).h) t) :
    Computes G (CalcInput.layout .nat .int) (fun x => calcInput (A x) (E x) (R x) (b x) (m x)) D
      (fun x => (A x).h) fun x => budget (A x) := by
  have hB : ∀ x, D x → Bounds (A x) := fun x hx => (hD x hx).1
  have hκ : Computes G .nat (fun x => kappaExp (A x).h) D (fun x => (A x).h) fun x => budget (A x) :=
    kappaExp_program hA 2 fun x hx => h_le_budget (hB x hx)
  have sκ : ∀ x, D x → kappaExp (A x).h ≤ 1 * ((A x).h + 1) := fun x hx => by
    have := (kappaExp_le (hB x hx).h_ge).1; omega
  have h₁ : Computes G .nat (fun x => (A x).k * 2 ^ 18) D (fun x => (A x).h) fun x => budget (A x) :=
    shl (k_program hA) (num 18) (small_k hB fun _ _ => by omega) (K' := 18) fun _ _ => by omega
  have h₂ : Computes G .nat (fun x => 1 * 2 ^ (kappaExp (A x).h + 1)) D (fun x => (A x).h)
      fun x => budget (A x) :=
    shl (num 1) (add hκ (num 1) (small_of_le 1 sκ) (small_num 1)) (small_num 1) (K' := 2)
      fun x hx => by have := sκ x hx; omega
  have h₃ : Computes G Layout.int.list (fun x => (E x).map fun e => e.2.2.1) D (fun x => (A x).h)
      fun x => budget (A x) :=
    map (h := fun x => (A x).h) (u := fun x => (A x).h) hE.run held_last.snd.snd.fst.run (2 * 2)
      fun x hx => loop_h_le (hB x hx) (hD x hx).2.1.length_eq.le
  have h₄ : Computes G .nat (fun x => 28 + bigQExp (A x).h) D (fun x => (A x).h)
      fun x => budget (A x) := q_program hκ 1 sκ
  have h₅ := pair (mulConst 256 (held_h hA).run (D := D) (t := fun x => budget (A x)))
    (pair h₁ (pair h₂ (pair h₄ (pair (rows_program hA hE hR hb hD hs) (pair hm
      (pair (r_program hA hE hR hb hD hs hm) (pair (held_h hA).run h₃)))))))
  exact h₅

end MinCostFlowRandomizedNearLinear.Lemma4_13
