module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Env

/-!
# Lemma 4.13: the program for the edges

The first two lines of Algorithm 3, and the input of Lemma 5.3.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

variable {Γ : Type*} {G : Layout Γ} {D : Γ → Prop} {A : Γ → StoredInstance} {j : Γ → ℕ}
  {p : Γ → List ℤ} {E : Γ → List EdgeData}

section Edge

variable {i : Γ → ℕ} {u : Γ → ℕ} (hA : Held G StoredInstance.layout A) (hj : Held G .nat j)
  (hp : Held G Layout.int.list p) (hi : Held G .nat i)
  (hD : ∀ x, D x → Good (A x) (j x) (p x) ∧ i x < 2 * (A x).k)

include hD in
theorem small_i : Small D (fun x => (A x).h) 1 i :=
  small_k (fun x hx => (hD x hx).1.bounds) fun x hx => by have := (hD x hx).2; omega

include hi hD in
theorem half_program : Computes G .nat (fun x => i x / 2) D (fun x => (A x).h) u :=
  congr (shr hi.run (num 1) (small_i hD) (small_num 1)) fun _ _ => by rw [pow_one]

include hD in
theorem small_half : Small D (fun x => (A x).h) 1 fun x => i x / 2 := fun x hx =>
  (Nat.div_le_self _ _).trans (small_i hD x hx)

include hi hD in
theorem isPlus_program : Computes G .bool (fun x => isPlus (i x)) D (fun x => (A x).h) u :=
  congr (eq (shl (half_program hi hD) (num 1) (small_half hD) (K' := 1) fun _ _ => by omega) hi.run
    (K := 1) (K' := 1) (fun x hx => by
      rw [pow_one]
      exact (Nat.div_mul_le_self _ _).trans (small_i hD x hx)) (small_i hD))
    fun _ _ => by simp [isPlus]

include hA hi hD in
theorem arcAt_program : Computes G arcLayout (fun x => arcAt (A x) (i x)) D (fun x => (A x).h) u :=
  get (held_arcs hA).run (half_program hi hD) _ fun x hx => by
    have : i x < 2 * (A x).arcs.length := (hD x hx).2
    omega

include hD in
theorem small_n : Small D (fun x => (A x).h) 1 fun x => (A x).n + 1 :=
  small_k (fun x hx => (hD x hx).1.bounds) fun x hx => by
    have := (hD x hx).1.bounds.n_lt; omega

include hA hi hD in
theorem srcOf_program : Computes G .nat (fun x => srcOf (A x) (i x)) D (fun x => (A x).h) u :=
  add (add (held_n hA).run (num 1) (K := 1) (K' := 1)
    (fun x hx => (Nat.le_succ _).trans (small_n hD x hx)) (small_num 1)) (half_program hi hD)
    (small_n hD) (small_half hD)

include hA hi hD in
theorem tgtOf_program : Computes G .nat (fun x => tgtOf (A x) (i x)) D (fun x => (A x).h) u :=
  ite (isPlus_program hi hD) (restrict (fst (snd (arcAt_program hA hi hD))) fun _ hx => hx.1)
    (restrict (fst (arcAt_program hA hi hD)) fun _ hx => hx.1)

include hp hD in
/-- Read a price. -/
theorem price_program {v : Γ → ℕ} (hv : Computes G .nat v D (fun x => (A x).h) u)
    (hlt : ∀ x, D x → v x < (A x).n + 1 + (A x).k) :
    Computes G .int (fun x => (p x).getD (v x) 0) D (fun x => (A x).h) u :=
  get hp.run hv 0 fun x hx => by rw [(hD x hx).1.prices.length_eq]; exact hlt x hx

include hD in
theorem small_price (v : Γ → ℕ) :
    IntSmall D (fun x => (A x).h) 43 fun x => (p x).getD (v x) 0 :=
  intSmall 43 fun x hx => abs_getD_le (by positivity) (hD x hx).1.prices.le _

include hD in
theorem small_j : ∀ x, D x → j x ≤ 18 * ((A x).h + 1) := fun x hx => by
  have := (hD x hx).1.j_le; omega

include hA hj hp hi hD in
/-- The scaled reduced cost. -/
theorem costOf_program : Computes G .int (fun x => costOf (A x) (j x) (p x) (i x)) D
    (fun x => (A x).h) u := by
  have s₁ : IntSmall D (fun x => (A x).h) 1 fun x => (arcAt (A x) (i x)).2.2.2 :=
    intSmall 1 fun x hx => by
      rw [Nat.one_mul]
      exact ((hD x hx).1.bounds.arc _ (hD x hx).2).2.2.2
  have s₂ : ∀ x, D x → 17 * (A x).h ≤ 17 * ((A x).h + 1) := fun _ _ => by omega
  have h₁ : Computes G .int (fun x => (arcAt (A x) (i x)).2.2.2 * 2 ^ (17 * (A x).h)) D
      (fun x => (A x).h) u :=
    intShl (snd (snd (snd (arcAt_program hA hi hD)))) (mulConst 17 (held_h hA).run) s₁ s₂
  have h₂ : Computes G .int (fun x => if isPlus (i x) then
      (arcAt (A x) (i x)).2.2.2 * 2 ^ (17 * (A x).h) else 0) D (fun x => (A x).h) u :=
    ite (isPlus_program hi hD) (restrict h₁ fun _ hx => hx.1) zeroInt
  have s₃ : IntSmall D (fun x => (A x).h) (1 + 17) fun x => if isPlus (i x) then
      (arcAt (A x) (i x)).2.2.2 * 2 ^ (17 * (A x).h) else 0 := fun x hx => by
    dsimp only
    split
    · exact intSmall_shl s₁ s₂ x hx
    · simp
  have h₃ := intSub
    (price_program hp hD (tgtOf_program (u := u) hA hi hD)
      fun x hx => (ends_lt (hD x hx).1.bounds (hD x hx).2).2)
    (price_program hp hD (srcOf_program hA hi hD)
      fun x hx => (ends_lt (hD x hx).1.bounds (hD x hx).2).1) (small_price hD _) (small_price hD _)
  have s₄ := intSmall_sub (small_price hD fun x => tgtOf (A x) (i x))
    (small_price hD fun x => srcOf (A x) (i x))
  exact intShl (intSub h₂ h₃ s₃ s₄) hj.run (intSmall_sub s₃ s₄) (small_j hD)

include hD in
theorem small_cost : IntSmall D (fun x => (A x).h) 62 fun x => costOf (A x) (j x) (p x) (i x) :=
  intSmall 62 fun x hx => abs_costOf_le (hD x hx).1.bounds (hD x hx).1.j_le (hD x hx).1.prices
    (hD x hx).2

include hA hj hp hi hD in
/-- The amount `γ y⁰_e - X_e`. -/
theorem flowOf_program : Computes G .int
    (fun x => flowOf (A x) (j x) (costOf (A x) (j x) (p x) (i x)) (i x)) D (fun x => (A x).h) u := by
  have s₁ : Small D (fun x => (A x).h) 1 fun x => (arcAt (A x) (i x)).2.2.1 :=
    small 1 fun x hx => by
      rw [Nat.one_mul]
      exact ((hD x hx).1.bounds.arc _ (hD x hx).2).2.2.1
  have s₂ : ∀ x, D x → j x + (12 * (A x).h - 1) ≤ 30 * ((A x).h + 1) := fun x hx => by
    have := (hD x hx).1.j_le; omega
  have h₁ := intShl (ofNat (fst (snd (snd (arcAt_program (u := u) hA hi hD)))) s₁)
    (add hj.run (sub (mulConst 12 (held_h hA).run) (num 1) (small_mulConst 12) (small_num 1))
      (small_of_le 18 (small_j hD)) (small_sub (small_mulConst 12) _)) (intSmall_ofNat s₁) s₂
  have s₃ := intSmall_neg (small_cost hD)
  have h₂ := ofNat (toNat (neg (costOf_program (u := u) hA hj hp hi hD) (small_cost hD)) s₃)
    (small_toNat s₃)
  exact intSub h₁ h₂ (intSmall_shl (intSmall_ofNat s₁) s₂) (intSmall_ofNat (small_toNat s₃))

include hA hj hp hi hD in
/-- The exponent of `a_e`. -/
theorem expOf_program : Computes G .nat
    (fun x => expOf (A x) (costOf (A x) (j x) (p x) (i x))) D (fun x => (A x).h)
    (fun x => (A x).h) := by
  have s₁ : ∀ x, D x → 22 * (A x).h ≤ 22 * ((A x).h + 1) := fun _ _ => by omega
  have h₁ := shl (num (G := G) (D := D) (h := fun x => (A x).h) (t := fun x => (A x).h) 1)
    (mulConst 22 (held_h hA).run) (small_num 1) s₁
  have s₂ := small_shl (h := fun x => (A x).h) (small_num 1) s₁
  have s₃ := small_toNat (small_cost hD)
  have h₂ := add h₁ (toNat (costOf_program hA hj hp hi hD) (small_cost hD)) s₂ s₃
  have h₃ := size (sub h₂ (num 1) (small_add s₂ s₃) (small_num 1))
    (small_sub (small_add s₂ s₃) _) 1 fun _ _ => by omega
  refine sub h₃ (mulConst 22 (held_h hA).run) (K := 63) (small_of_le 63 fun x hx => ?_)
    (small_mulConst 22)
  have h4 := expOf_le (hD x hx).1.bounds (abs_costOf_le (hD x hx).1.bounds (hD x hx).1.j_le
    (hD x hx).1.prices (hD x hx).2)
  rw [expOf] at h4
  omega

include hA hj hp hi hD in
theorem edgeData_program : Computes G edgeLayout (fun x => edgeData (A x) (j x) (p x) (i x)) D
    (fun x => (A x).h) (fun x => (A x).h) :=
  pair (srcOf_program hA hi hD) (pair (tgtOf_program hA hi hD) (pair (costOf_program hA hj hp hi hD)
    (pair (flowOf_program hA hj hp hi hD) (expOf_program hA hj hp hi hD))))

end Edge

/-- The data of all edges. -/
theorem edgeList_program (hA : Held G StoredInstance.layout A) (hj : Held G .nat j)
    (hp : Held G Layout.int.list p) (hD : ∀ x, D x → Good (A x) (j x) (p x)) :
    Computes G edgeLayout.list (fun x => edgeList (A x) (j x) (p x)) D (fun x => (A x).h)
      fun x => budget (A x) :=
  mapRange (h := fun x => (A x).h) (u := fun x => (A x).h) (twoK_program hA fun x hx => (hD x hx).bounds)
    (edgeData_program hA.lift hj.lift hp.lift held_last fun x hx => ⟨hD x.1 hx.1, hx.2⟩) _
    fun x hx => loop_h_le (hD x hx).bounds le_rfl

theorem map_edges {A : StoredInstance} {E : List EdgeData} (hE : EdgesGood A E) :
    (testInput A E).G.edges.map (fun e => ((e.1 : ℕ), (e.2 : ℕ))) = E.map fun e => (e.1, e.2.1) :=
  toEdge_map fun e he => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact ⟨(hE.mem a ha).src, (hE.mem a ha).tgt⟩

section List

variable (hA : Held G StoredInstance.layout A) (hE : Held G edgeLayout.list E)
  (hD : ∀ x, D x → Bounds (A x) ∧ EdgesGood (A x) (E x))

include hA hE hD in
/-- The second line of Algorithm 3. -/
theorem failed_program : Computes G .bool (fun x => failed (A x) (E x)) D (fun x => (A x).h)
    fun x => budget (A x) := by
  have hf : Computes (Layout.prod G (Layout.bool.prod edgeLayout)) .bool
      (fun x => if x.2.1 then true else decide (20 * (A x.1).h < x.2.2.2.2.2.2))
      (fun x => D x.1 ∧ ∃ l', ∀ e ∈ x.2.2 :: l', EdgeGood (A x.1) e) (fun x => (A x.1).h)
      (fun x => (A x.1).h) :=
    ite held_last.fst.run one_bit (lt (mulConst 20 (held_h hA.lift).run)
      held_last.snd.snd.snd.snd.snd.run (small_mulConst 20) (K' := 41) (small_of_le 41 fun x hx => by
        obtain ⟨⟨-, l', hl'⟩, -⟩ := hx
        have := (hl' _ List.mem_cons_self).exp
        omega))
  exact fold (h := fun x => (A x).h) (fun x _ l => ∀ e ∈ l, EdgeGood (A x) e) hE.run
    zero_bit hf (fun x hx => (hD x hx).2.mem)
    (fun _ _ _ _ _ hy e he => hy e (List.mem_cons_of_mem _ he)) _
    fun x hx => loop_h_le (hD x hx).1 (hD x hx).2.length_eq.le

include hA hE hD in
/-- The input of Lemma 5.3. -/
theorem testInput_program : Computes G TestInput.layout (fun x => testInput (A x) (E x)) D
    (fun x => (A x).h) fun x => budget (A x) := by
  have ht : ∀ x, D x → (E x).length * ((A x).h + 1) ≤ 2 * 2 * (budget (A x) + 1) := fun x hx =>
    loop_h_le (hD x hx).1 (hD x hx).2.length_eq.le
  have h₁ : Computes G (Layout.nat.prod .nat).list (fun x => (E x).map fun e => (e.1, e.2.1)) D
      (fun x => (A x).h) fun x => budget (A x) :=
    map (h := fun x => (A x).h) (u := fun x => (A x).h) hE.run (pair held_last.fst.run held_last.snd.fst.run) _ ht
  have h₂ : Computes G Layout.int.list (fun x => (E x).map fun e => -(e.2.2.2.2 : ℤ)) D
      (fun x => (A x).h) fun x => budget (A x) := by
    have s₁ : Small (fun x : Γ × EdgeData => D x.1 ∧ x.2 ∈ E x.1) (fun x => (A x.1).h) 41
        fun x => x.2.2.2.2.2 := small_of_le 41 fun x hx => by
      have := ((hD x.1 hx.1).2.mem _ hx.2).exp
      omega
    exact map (h := fun x => (A x).h) (u := fun x => (A x).h) hE.run
      (neg (ofNat held_last.snd.snd.snd.snd.run s₁) (intSmall_ofNat s₁)) _ ht
  have h₃ : Computes G (Layout.nat.prod (Layout.nat.prod .nat).list)
      (fun x => ((testInput (A x) (E x)).G.n,
        (testInput (A x) (E x)).G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))) D
      (fun x => (A x).h) fun x => budget (A x) :=
    congr (pair (vertices_program hA fun x hx => (hD x hx).1) h₁) fun x hx => by
      rw [map_edges (hD x hx).2]
      rfl
  have h₄ : Computes G NetGraph.layout (fun x => (testInput (A x) (E x)).G) D
      (fun x => (A x).h) fun x => budget (A x) := h₃
  have h₅ : Computes G (Layout.nat.prod (NetGraph.layout.prod Layout.int.list))
      (fun x => ((testInput (A x) (E x)).h, (testInput (A x) (E x)).G, (testInput (A x) (E x)).a)) D
      (fun x => (A x).h) fun x => budget (A x) := pair (held_h hA).run (pair h₄ h₂)
  exact h₅

end List

end MinCostFlowRandomizedNearLinear.Lemma4_13
