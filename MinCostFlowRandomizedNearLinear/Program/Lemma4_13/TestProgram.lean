module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Env

/-!
# Lemma 4.13: the program for the numbers of the tests

The signs of the entries of the test matrix, and the scales `V_j`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

variable {Γ : Type*} {G : Layout Γ} {D : Γ → Prop} {A : Γ → StoredInstance} {j : Γ → ℕ}
  {p : Γ → List ℤ} {E : Γ → List EdgeData} {T : Γ → TestOutput} {R : Γ → List (List (ℕ × Bool))}
  {m : Γ → ℕ}

/-- A loop over `O(h)` things with `O(h)` operations for each. -/
theorem square_le {h N c : ℕ} (hh : 1 ≤ h) (hN : N ≤ c * h) : N * (h + 1) ≤ 2 * c * (h ^ 2 + 1) :=
  calc N * (h + 1) ≤ c * h * (2 * h) := Nat.mul_le_mul hN (by omega)
    _ = 2 * c * h ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Read the data of an edge. -/
theorem edge_program {h t : Γ → ℕ} {i : Γ → ℕ} (hE : Held G edgeLayout.list E)
    (hi : Computes G .nat i D h t) (hlt : ∀ x, D x → i x < 2 * (A x).k)
    (hD : ∀ x, D x → EdgesGood (A x) (E x)) :
    Computes G edgeLayout (fun x => (E x).getD (i x) (0, 0, 0, 0, 0)) D h t :=
  get hE.run hi _ fun x hx => by rw [(hD x hx).length_eq]; exact hlt x hx

section Signs

variable (hE : Held G edgeLayout.list E) (hT : Held G TestOutput.layout T)
  (hD : ∀ x, D x → Bounds (A x) ∧ EdgesGood (A x) (E x) ∧ TestsGood (A x) (T x))

include hE hT hD in
theorem signRow_program {i : Γ → ℕ} (hi : Held G .nat i) (hlt : ∀ x, D x → i x < 2 * (A x).k) :
    Computes G (Layout.nat.prod .bool).list (fun x => signRow (E x) (T x) (i x)) D (fun x => (A x).h)
      fun x => (A x).h ^ 2 := by
  have h₁ : Computes (G.prod .nat) Layout.nat.list
      (fun x => (T x.1).member.getD ((E x.1).getD (i x.1) (0, 0, 0, 0, 0)).1 [])
      (fun x => D x.1 ∧ x.2 ∈ (T x.1).crossing.getD (i x.1) []) (fun x => (A x.1).h)
      fun x => (A x.1).h :=
    get (held_member hT.lift).run (fst (edge_program (A := fun x => A x.1) hE.lift hi.lift.run
      (fun x hx => hlt x.1 hx.1) fun x hx => (hD x.1 hx.1).2.1)) [] fun x hx => by
        rw [(hD x.1 hx.1).2.2.member_length]
        exact ((hD x.1 hx.1).2.1.getD _ (hlt x.1 hx.1)).src
  have hk : ∀ x, D x → ∀ y < (T x).tests.length, y ≤ 2 ^ (1 * ((A x).h + 1)) := fun x hx y hy =>
    (le_two_pow_h (hD x hx).1 (by have := (hD x hx).2.2.tests_le; omega)).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h₂ : Computes (G.prod .nat) .bool
      (fun x => memList x.2 ((T x.1).member.getD ((E x.1).getD (i x.1) (0, 0, 0, 0, 0)).1 []))
      (fun x => D x.1 ∧ x.2 ∈ (T x.1).crossing.getD (i x.1) []) (fun x => (A x.1).h)
      fun x => (A x.1).h :=
    memList_program held_last h₁ (K := 1)
      (fun x hx => hk x.1 hx.1 _ (((hD x.1 hx.1).2.2.crossing _ (hlt x.1 hx.1)).2 _ hx.2))
      (fun x hx y hy => hk x.1 hx.1 y (((hD x.1 hx.1).2.2.member _).2 y hy)) 512 fun x hx =>
        (((hD x.1 hx.1).2.2.member _).1).trans (by omega)
  exact map (h := fun x => (A x).h) (u := fun x => (A x).h) (get (held_crossing hT).run hi.run [] fun x hx => by
    rw [(hD x hx).2.2.crossing_length]; exact hlt x hx) (pair held_last.run h₂) _ fun x hx =>
      square_le (by have := (hD x hx).1.h_ge; omega) ((hD x hx).2.2.crossing _ (hlt x hx)).1

include hE hT hD in
theorem signRows_program (hA : Held G StoredInstance.layout A) :
    Computes G signLayout (fun x => signRows (A x) (E x) (T x)) D (fun x => (A x).h)
      fun x => budget (A x) :=
  mapRange (h := fun x => (A x).h) (u := fun x => (A x).h ^ 2) (twoK_program hA fun x hx => (hD x hx).1)
    (signRow_program (A := fun x => A x.1) hE.lift hT.lift (fun x hx => hD x.1 hx.1) held_last
      fun x hx => hx.2) _ fun x hx => loop_le (hD x hx).1 le_rfl (by norm_num)

end Signs

section Sums

variable (hA : Held G StoredInstance.layout A) (hE : Held G edgeLayout.list E)
  (hR : Held G signLayout R)
  (hD : ∀ x, D x → Bounds (A x) ∧ EdgesGood (A x) (E x) ∧ RowsGood (A x) (R x) (m x))

/-- The pairs that a loop over the edges and their tests makes. -/
def pairsOf (A : StoredInstance) (R : List (List (ℕ × Bool))) (g : ℕ → ℕ × Bool → ℤ) : List (ℕ × ℤ) :=
  ((List.range (2 * A.k)).map fun e => (R.getD e []).map fun a => (a.1, g e a)).flatten

theorem mem_pairsOf {A : StoredInstance} {R : List (List (ℕ × Bool))} {m : ℕ} (hR : RowsGood A R m)
    {g : ℕ → ℕ × Bool → ℤ} {b : ℕ × ℤ} (hb : b ∈ pairsOf A R g) :
    b.1 < m ∧ ∃ e < 2 * A.k, ∃ a, b.2 = g e a := by
  obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hbl
  exact ⟨(hR.row e (List.mem_range.1 he)).2 a ha, e, List.mem_range.1 he, a, rfl⟩

theorem length_pairsOf {A : StoredInstance} {R : List (List (ℕ × Bool))} {m : ℕ} (hR : RowsGood A R m)
    (g : ℕ → ℕ × Bool → ℤ) : (pairsOf A R g).length ≤ 2 * A.k * (1024 * A.h) := by
  rw [pairsOf, List.length_flatten]
  refine (sum_const_le (c := 1024 * A.h) fun l hl => ?_).trans (by simp)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  rw [List.length_map]
  exact (hR.row e (List.mem_range.1 he)).1

include hA hR hD in
/-- Make the pairs. The numbers `g` take constant time. -/
theorem pairsOf_program {g : Γ → ℕ → ℕ × Bool → ℤ}
    (hg : Computes ((G.prod .nat).prod (Layout.nat.prod .bool)) .int (fun x => g x.1.1 x.1.2 x.2)
      (fun x => D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k) (fun x => (A x.1.1).h) fun x => (A x.1.1).h) :
    Computes G (Layout.nat.prod .int).list (fun x => pairsOf (A x) (R x) (g x)) D (fun x => (A x).h)
      fun x => budget (A x) := by
  have h₁ : Computes (G.prod .nat) (Layout.nat.prod .int).list
      (fun x => ((R x.1).getD x.2 []).map fun a => (a.1, g x.1 x.2 a))
      (fun x => D x.1 ∧ x.2 < 2 * (A x.1).k) (fun x => (A x.1).h) fun x => (A x.1).h ^ 2 :=
    map (D := fun x : Γ × ℕ => D x.1 ∧ x.2 < 2 * (A x.1).k) (h := fun x => (A x.1).h) (u := fun x => (A x.1).h) (get hR.lift.run held_last.run [] fun x hx => by
        rw [(hD x.1 hx.1).2.2.length_eq]; exact hx.2)
      (pair held_last.fst.run (restrict hg fun x hx => hx.1)) _ fun x hx =>
        square_le (by have := (hD x.1 hx.1).1.h_ge; omega) ((hD x.1 hx.1).2.2.row _ hx.2).1
  have h₂ : Computes G (Layout.nat.prod .int).list.list (fun x => (List.range (2 * (A x).k)).map
      fun e => ((R x).getD e []).map fun a => (a.1, g x e a)) D (fun x => (A x).h)
      fun x => budget (A x) :=
    mapRange (h := fun x => (A x).h) (u := fun x => (A x).h ^ 2) (twoK_program hA fun x hx => (hD x hx).1) h₁ _
      fun x hx => loop_le (hD x hx).1 le_rfl (by norm_num)
  refine flatten h₂ (4 + 1024 * 4) fun x hx => ?_
  have h3 := length_pairsOf (hD x hx).2.2 (g x)
  have h4 := loop_h_le (hD x hx).1 (N := 2 * (A x).k) le_rfl
  have h5 : 2 * (A x).k * (1024 * (A x).h) ≤ 1024 * (4 * (budget (A x) + 1)) :=
    calc _ = 1024 * (2 * (A x).k * (A x).h) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (by omega)).trans h4)
  have h6 : 2 * (A x).k ≤ 4 * (budget (A x) + 1) :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans h4
  rw [List.length_map, List.length_range, Nat.add_mul, Nat.mul_assoc]
  exact Nat.add_le_add h6 (h3.trans h5)

theorem mass_pairsOf_le {A : StoredInstance} {R : List (List (ℕ × Bool))} {m : ℕ} (hB : Bounds A)
    (hR : RowsGood A R m) {g : ℕ → ℕ × Bool → ℤ} {K : ℕ}
    (hg : ∀ e < 2 * A.k, ∀ a, (g e a).natAbs ≤ 2 ^ (K * A.h)) :
    mass (pairsOf A R g) ≤ 2 ^ ((K + 2) * A.h) := by
  have h1 : mass (pairsOf A R g) ≤ (pairsOf A R g).length * 2 ^ (K * A.h) := mass_le fun b hb => by
    obtain ⟨-, e, he, a, h⟩ := mem_pairsOf hR hb
    rw [h]
    exact hg e he a
  have h2 : 2 * A.k * (1024 * A.h) ≤ 2 ^ (2 * A.h) := by
    have h3 : 2 * A.k * 1024 ≤ 2 ^ A.h := by have := hB.k_le; omega
    calc 2 * A.k * (1024 * A.h) = 2 * A.k * 1024 * A.h := by ring
      _ ≤ 2 ^ A.h * 2 ^ A.h := Nat.mul_le_mul h3 Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add]; congr 1; ring
  calc _ ≤ 2 ^ (2 * A.h) * 2 ^ (K * A.h) :=
        h1.trans (Nat.mul_le_mul_right _ ((length_pairsOf hR g).trans h2))
    _ = _ := by rw [← pow_add]; congr 1; ring

theorem abs_getD_scatter_le {A : StoredInstance} {R : List (List (ℕ × Bool))} {m : ℕ} (hB : Bounds A)
    (hR : RowsGood A R m) {g : ℕ → ℕ × Bool → ℤ} {K : ℕ}
    (hg : ∀ e < 2 * A.k, ∀ a, (g e a).natAbs ≤ 2 ^ (K * A.h)) :
    ∀ z ∈ scatter m (pairsOf A R g), |z| ≤ 2 ^ ((K + 2) * A.h) := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have h1 := (natAbs_getElem_scatter_le _ hi).trans
    (mass_pairsOf_le hB hR hg)
  zify at h1
  exact h1

include hA hR hD in
/-- Add up the numbers of the pairs for each test. -/
theorem scatter_program {g : Γ → ℕ → ℕ × Bool → ℤ} {K : ℕ}
    (hm : Computes G .nat m D (fun x => (A x).h) fun x => budget (A x))
    (hg : Computes ((G.prod .nat).prod (Layout.nat.prod .bool)) .int (fun x => g x.1.1 x.1.2 x.2)
      (fun x => D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k) (fun x => (A x.1.1).h) fun x => (A x.1.1).h)
    (sg : ∀ x, D x → ∀ e < 2 * (A x).k, ∀ a, (g x e a).natAbs ≤ 2 ^ (K * (A x).h)) :
    Computes G Layout.int.list (fun x => scatter (m x) (pairsOf (A x) (R x) (g x))) D
      (fun x => (A x).h) fun x => budget (A x) := by
  refine app computes_scatter (pair hm (pairsOf_program hA hR hD hg))
    (fun x hx b hb => (mem_pairsOf (hD x hx).2.2 hb).1) (K + 2 + 1024 * 4 + 8) (fun x hx => ?_)
    fun x hx => ?_
  · refine (size_le (mass_pairsOf_le (hD x hx).1 (hD x hx).2.2 (sg x hx))).trans ?_
    calc (K + 2) * (A x).h + 1 ≤ (K + 2) * ((A x).h + 1) := by rw [Nat.mul_add (K + 2)]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have h3 := length_pairsOf (hD x hx).2.2 (g x)
    have h4 := loop_h_le (hD x hx).1 (N := 2 * (A x).k) le_rfl
    have h5 : 2 * (A x).k * (1024 * (A x).h) ≤ 1024 * (4 * (budget (A x) + 1)) :=
      calc _ = 1024 * (2 * (A x).k * (A x).h) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (by omega)).trans h4)
    have h6 : m x ≤ 8 * (budget (A x) + 1) := le_budget (hD x hx).1 (hD x hx).2.2.m_le
    have e : (K + 2 + 1024 * 4 + 8) * (budget (A x) + 1) = (K + 2) * (budget (A x) + 1) +
      1024 * (4 * (budget (A x) + 1)) + 8 * (budget (A x) + 1) := by ring
    dsimp only
    omega

include hA hE hR hD in
/-- The numbers `b_j` of the scales. -/
theorem scaleExps_program
    (hm : Computes G .nat m D (fun x => (A x).h) fun x => budget (A x)) :
    Computes G Layout.nat.list (fun x => scaleExps (A x) (E x) (R x) (m x)) D (fun x => (A x).h)
      fun x => budget (A x) := by
  have hg : Computes ((G.prod .nat).prod (Layout.nat.prod .bool)) .int
      (fun x => ((1 * 2 ^ (20 * (A x.1.1).h -
        ((E x.1.1).getD x.1.2 (0, 0, 0, 0, 0)).2.2.2.2) : ℕ) : ℤ))
      (fun x => D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k) (fun x => (A x.1.1).h) fun x => (A x.1.1).h := by
    have s₁ : ∀ x : (Γ × ℕ) × ℕ × Bool, D x.1.1 ∧ x.1.2 < 2 * (A x.1.1).k → 20 * (A x.1.1).h -
        ((E x.1.1).getD x.1.2 (0, 0, 0, 0, 0)).2.2.2.2 ≤ 20 * ((A x.1.1).h + 1) := fun _ _ => by omega
    exact ofNat (shl (num 1) (sub (mulConst 20 (held_h hA.lift.lift).run)
      (snd (snd (snd (snd (edge_program (A := fun x => A x.1.1) hE.lift.lift held_last.lift.run
        (fun x hx => hx.2) fun x hx => (hD _ hx.1).2.1))))) (small_mulConst 20) (K' := 41)
        (small_of_le 41 fun x hx => by
          have := ((hD _ hx.1).2.1.getD _ hx.2).exp
          omega)) (small_num 1) s₁) (small_shl (small_num 1) s₁)
  have sg : ∀ x, D x → ∀ e < 2 * (A x).k, ∀ _ : ℕ × Bool, (((1 * 2 ^ (20 * (A x).h -
      ((E x).getD e (0, 0, 0, 0, 0)).2.2.2.2) : ℕ) : ℤ)).natAbs ≤ 2 ^ (20 * (A x).h) := by
    intro x _ e _ _
    rw [Int.natAbs_natCast, Nat.one_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h₁ := scatter_program hA hR hD hm hg sg
  have s₂ : IntSmall (fun x : Γ × ℤ => D x.1 ∧ x.2 ∈ scatter (m x.1) (pairsOf (A x.1) (R x.1)
      fun e _ => ((1 * 2 ^ (20 * (A x.1).h -
        ((E x.1).getD e (0, 0, 0, 0, 0)).2.2.2.2) : ℕ) : ℤ))) (fun x => (A x.1).h) 22 fun x => x.2 :=
    intSmall 22 fun x hx => abs_getD_scatter_le (hD _ hx.1).1 (hD _ hx.1).2.2 (sg _ hx.1) _ hx.2
  have h₂ := map (h := fun x => (A x).h) (u := fun x => (A x).h) h₁
    (size (sub (natAbs held_last.run s₂) (num 1) (small_natAbs s₂) (small_num 1))
      (small_sub (small_natAbs s₂) _) 1 fun _ _ => by omega) 8 fun x hx => by
        rw [length_scatter]
        exact loop_h_le (hD x hx).1 (hD x hx).2.2.m_le
  exact h₂

end Sums

end MinCostFlowRandomizedNearLinear.Lemma4_13
