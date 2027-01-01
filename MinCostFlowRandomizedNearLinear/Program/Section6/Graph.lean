module

public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_6
public import MinCostFlowRandomizedNearLinear.Program.Section6.CostMain
public import MinCostFlowRandomizedNearLinear.Program.Section6.View

/-!
# Lemma 5.6(b): the graph of the positions from the list of the nonzero entries of `A`

An entry `(u, v, c)` says that `A` has the entry `c` in the row with the position `u` and in the column with
the position `v`. The program puts `(u, c)` into the list of `v` and `(v, -c)` into the list of `u`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CalcProgram

/-! ## The lists of neighbors -/

/-- Put `a` at the end of the list of `k`. -/
def addTo (s : List (ℕ × List (ℕ × ℤ))) (k : ℕ) (a : ℕ × ℤ) : List (ℕ × List (ℕ × ℤ)) :=
  keyedInsert s k ((keyedFind s k).getD [] ++ [a])

/-- Add one entry. -/
def addEntry (s : List (ℕ × List (ℕ × ℤ))) (e : ℕ × ℕ × ℤ) : List (ℕ × List (ℕ × ℤ)) :=
  addTo (addTo s e.2.1 (e.1, e.2.2)) e.1 (e.2.1, -e.2.2)

/-- The lists of the neighbors of all positions. -/
def adjOf (es : List (ℕ × ℕ × ℤ)) : List (ℕ × List (ℕ × ℤ)) := es.foldl addEntry []

/-- The neighbors of the position `y`. -/
def nb (es : List (ℕ × ℕ × ℤ)) (y : ℕ) : List (ℕ × ℤ) :=
  es.flatMap fun e => (if e.2.1 = y then [(e.1, e.2.2)] else []) ++
    if e.1 = y then [(e.2.1, -e.2.2)] else []

theorem find_addTo {s : List (ℕ × List (ℕ × ℤ))} (hs : IsKeyed s) (k y : ℕ) (a : ℕ × ℤ) :
    (keyedFind (addTo s k a) y).getD [] = (keyedFind s y).getD [] ++ if k = y then [a] else [] := by
  by_cases h : k = y
  · subst h
    rw [addTo, find_insert_self hs, ite_eq_left rfl]
    rfl
  · rw [addTo, find_insert_ne hs (Ne.symm h), ite_eq_right h, List.append_nil]

theorem adjOf_spec {m : ℕ} (es : List (ℕ × ℕ × ℤ)) (h : ∀ e ∈ es, e.1 < 2 ^ m ∧ e.2.1 < 2 ^ m) :
    KeyOk m (adjOf es) ∧ ∀ y, (keyedFind (adjOf es) y).getD [] = nb es y := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨keyOk_nil m, fun y => by simp [adjOf, nb, keyedFind]⟩
  | append_singleton es e ih =>
    obtain ⟨h1, h2⟩ := ih fun e he => h e (List.mem_append_left _ he)
    obtain ⟨h3, h4⟩ := h e (List.mem_append_right _ List.mem_cons_self)
    have h5 : adjOf (es ++ [e]) = addEntry (adjOf es) e := by simp [adjOf]
    have h6 : KeyOk m (addTo (adjOf es) e.2.1 (e.1, e.2.2)) := h1.insert h4
    rw [h5]
    refine ⟨h6.insert h3, fun y => ?_⟩
    rw [addEntry, find_addTo h6.1, find_addTo h1.1, h2]
    simp [nb, List.flatMap_append]

theorem nb_append (l l' : List (ℕ × ℕ × ℤ)) (y : ℕ) : nb (l ++ l') y = nb l y ++ nb l' y :=
  List.flatMap_append

/-! ## Nonzero entries of a matrix -/

section Entries

open Matrix

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

/-- The list `es` has the nonzero entries of `A`, in multiples of `2^-k`. -/
structure Entries (X : CalcData R C) (num : X.Pos → ℕ) (k : ℕ) (es : List (ℕ × ℕ × ℤ)) : Prop where
  nodup : (es.map fun e => (e.1, e.2.1)).Nodup
  sound : ∀ e ∈ es, ∃ u v, e.1 = num (.inl u) ∧ e.2.1 = num (.inr v) ∧ (e.2.2 : ℝ) = 2 ^ k * X.A u v ∧
    X.A u v ≠ 0
  complete : ∀ u v, X.A u v ≠ 0 → ∃ e ∈ es, e.1 = num (.inl u) ∧ e.2.1 = num (.inr v)

namespace Entries

variable {X : CalcData R C} {num : X.Pos → ℕ} {k : ℕ} {es : List (ℕ × ℕ × ℤ)}

omit [Fintype R] in
theorem mem_nb {y : ℕ} {a : ℕ × ℤ} : a ∈ nb es y ↔ ∃ e ∈ es, (e.2.1 = y ∧ a = (e.1, e.2.2)) ∨
    (e.1 = y ∧ a = (e.2.1, -e.2.2)) := by
  unfold nb
  rw [List.mem_flatMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  rw [List.mem_append]
  refine or_congr ?_ ?_ <;> split_ifs with h <;> simp [h]

omit [Fintype R] in
theorem co_append (l l' : List (ℕ × ℤ)) (z : ℕ) : co (l ++ l') z = co l z + co l' z := by
  simp [co]

omit [Fintype R] in
/-- The neighbors of a row. -/
theorem nb_row (hE : Entries X num k es) (hinj : Function.Injective num) (u : X.Rows) :
    nb es (num (.inl u)) = (es.filter fun e => e.1 = num (.inl u)).map fun e => (e.2.1, -e.2.2) := by
  have h : ∀ l : List (ℕ × ℕ × ℤ), (∀ e ∈ l, e ∈ es) → nb l (num (.inl u)) =
      (l.filter fun e => e.1 = num (.inl u)).map fun e => (e.2.1, -e.2.2) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e l ih =>
      intro hl
      obtain ⟨u', v, -, h2, -⟩ := hE.sound e (hl e List.mem_cons_self)
      have h3 : e.2.1 ≠ num (.inl u) := by
        rw [h2]
        intro h
        cases hinj h
      have ih := ih fun e he => hl e (List.mem_cons_of_mem _ he)
      unfold nb at ih ⊢
      rw [List.flatMap_cons, ih, ite_eq_right h3, List.filter_cons]
      by_cases h : e.1 = num (.inl u) <;> simp [h]
  exact h es fun _ h => h

omit [Fintype R] in
theorem nb_col (hE : Entries X num k es) (hinj : Function.Injective num) (v : X.Cols) :
    nb es (num (.inr v)) = (es.filter fun e => e.2.1 = num (.inr v)).map fun e => (e.1, e.2.2) := by
  have h : ∀ l : List (ℕ × ℕ × ℤ), (∀ e ∈ l, e ∈ es) → nb l (num (.inr v)) =
      (l.filter fun e => e.2.1 = num (.inr v)).map fun e => (e.1, e.2.2) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e l ih =>
      intro hl
      obtain ⟨u, v', h2, -⟩ := hE.sound e (hl e List.mem_cons_self)
      have h3 : e.1 ≠ num (.inr v) := by
        rw [h2]
        intro h
        cases hinj h
      have ih := ih fun e he => hl e (List.mem_cons_of_mem _ he)
      unfold nb at ih ⊢
      rw [List.flatMap_cons, ih, ite_eq_right h3, List.filter_cons]
      by_cases h : e.2.1 = num (.inr v) <;> simp [h]
  exact h es fun _ h => h

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem co_eq_zero {l : List (ℕ × ℤ)} {z : ℕ} (h : ∀ a ∈ l, a.1 ≠ z) : co l z = 0 := by
  unfold co
  refine List.sum_eq_zero fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact ite_eq_right (h a ha)

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem co_unique {l : List (ℕ × ℤ)} (h : (l.map Prod.fst).Nodup) {a : ℕ × ℤ} (ha : a ∈ l) :
    co l a.1 = a.2 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [co_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [ite_eq_left rfl, co_eq_zero fun c hc hca => h.1 (List.mem_map.2 ⟨c, hc, hca⟩), add_zero]
    · rw [ite_eq_right fun hba => h.1 (List.mem_map.2 ⟨a, ha, hba.symm⟩), zero_add, ih h.2 ha]

omit [Fintype R] in
theorem nodup_nb (hE : Entries X num k es) (hinj : Function.Injective num) (x : X.Pos) :
    ((nb es (num x)).map Prod.fst).Nodup := by
  have h1 := List.Nodup.of_map _ hE.nodup
  rcases x with u | v
  · rw [hE.nb_row hinj, List.map_map]
    refine List.Nodup.map_on (fun e he e' he' h => ?_) (h1.filter _)
    simp only [List.mem_filter, decide_eq_true_eq] at he he'
    exact List.inj_on_of_nodup_map hE.nodup he.1 he'.1 (Prod.ext (he.2.trans he'.2.symm) h)
  · rw [hE.nb_col hinj, List.map_map]
    refine List.Nodup.map_on (fun e he e' he' h => ?_) (h1.filter _)
    simp only [List.mem_filter, decide_eq_true_eq] at he he'
    exact List.inj_on_of_nodup_map hE.nodup he.1 he'.1 (Prod.ext h (he.2.trans he'.2.symm))

omit [Fintype R] in
/-- The neighbors belong to the nonzero entries of `𝒮`. -/
theorem nb_sound (hE : Entries X num k es) (hinj : Function.Injective num) (x : X.Pos) :
    ∀ a ∈ nb es (num x), ∃ x', a.1 = num x' ∧ (a.2 : ℝ) = 2 ^ k * X.skew x' x ∧ X.skew x' x ≠ 0 := by
  intro a ha
  obtain ⟨e, he, h⟩ := mem_nb.1 ha
  obtain ⟨u, v, h1, h2, h3, h4⟩ := hE.sound e he
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · obtain rfl := hinj (h2.symm.trans h)
    exact ⟨.inl u, h1, h3, h4⟩
  · obtain rfl := hinj (h1.symm.trans h)
    refine ⟨.inr v, h2, ?_, neg_ne_zero.2 h4⟩
    change ((-e.2.2 : ℤ) : ℝ) = 2 ^ k * -(X.A u v)
    rw [Int.cast_neg, h3, mul_neg]

omit [Fintype R] in
theorem co_nb (hE : Entries X num k es) (hinj : Function.Injective num) (x x' : X.Pos) :
    (co (nb es (num x)) (num x') : ℝ) = 2 ^ k * X.skew x' x := by
  by_cases h : ∃ a ∈ nb es (num x), a.1 = num x'
  · obtain ⟨a, ha, h1⟩ := h
    obtain ⟨x'', h2, h3, -⟩ := hE.nb_sound hinj x a ha
    obtain rfl := hinj (h1.symm.trans h2)
    rw [← h1, co_unique (hE.nodup_nb hinj x) ha, h3]
  · rw [co_eq_zero fun a ha h' => h ⟨a, ha, h'⟩]
    have h0 : X.skew x' x = 0 := by
      by_contra h1
      refine h ?_
      rcases x with u | v <;> rcases x' with u' | v'
      · exact absurd rfl h1
      · have h2 : X.A u v' ≠ 0 := fun h => h1 (by change -(X.A u v') = 0; rw [h, neg_zero])
        obtain ⟨e, he, h3, h4⟩ := hE.complete u v' h2
        exact ⟨_, mem_nb.2 ⟨e, he, .inr ⟨h3, rfl⟩⟩, h4⟩
      · obtain ⟨e, he, h3, h4⟩ := hE.complete u' v h1
        exact ⟨_, mem_nb.2 ⟨e, he, .inl ⟨h4, rfl⟩⟩, h3⟩
      · exact absurd rfl h1
    rw [h0, mul_zero, Int.cast_zero]

open Classical in
/-- The number of neighbors is at most the number of nonzero entries. -/
theorem length_nb (hE : Entries X num k es) (hinj : Function.Injective num) (x : X.Pos) :
    (nb es (num x)).length ≤ (Finset.univ.filter fun x' => X.skew x' x ≠ 0).card := by
  have h1 := hE.nodup_nb hinj x
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup h1,
    ← Finset.card_image_of_injective _ hinj]
  refine Finset.card_le_card fun y hy => ?_
  rw [List.mem_toFinset] at hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  obtain ⟨x', h2, -, h3⟩ := hE.nb_sound hinj x a ha
  exact Finset.mem_image.2 ⟨x', Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩, h2.symm⟩

/-- Every column has at most three neighbors. -/
theorem length_col (hE : Entries X num k es) (hinj : Function.Injective num) (hX : X.IsValid)
    (v : X.Cols) : (nb es (num (.inr v))).length ≤ 3 := by
  classical
  refine (hE.length_nb hinj _).trans (le_trans ?_ (Lemma6_6.card_col hX v))
  refine Finset.card_le_card_of_surjOn Sum.inl fun x hx => ?_
  have hx := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  rcases x with u | v'
  · exact ⟨u, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩), rfl⟩
  · exact absurd rfl hx

/-- Every row has at most `L + 2` neighbors. -/
theorem length_row (hE : Entries X num k es) (hinj : Function.Injective num) (hX : X.IsValid)
    (u : X.Rows) : (nb es (num (.inl u))).length ≤ X.L + 2 := by
  classical
  have h1 : (Finset.univ.filter fun c => X.A u c ≠ 0).card ≤ X.L + 2 := by
    rcases u with i | x
    · exact (Lemma6_6.card_row_input hX i).trans (Nat.le_add_right _ _)
    · exact (Lemma6_6.card_row_node hX x).trans (Nat.le_add_left _ _)
  refine (hE.length_nb hinj _).trans (le_trans ?_ h1)
  refine Finset.card_le_card_of_surjOn Sum.inr fun x hx => ?_
  have hx := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  rcases x with u' | v
  · exact absurd rfl hx
  · exact ⟨v, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hx (by
      change -(X.A u v) = 0
      rw [h, neg_zero])⟩), rfl⟩

theorem length_le (hE : Entries X num k es) (hinj : Function.Injective num) (hX : X.IsValid)
    (x : X.Pos) : (nb es (num x)).length ≤ X.L + 2 := by
  rcases x with u | v
  · exact hE.length_row hinj hX u
  · exact (hE.length_col hinj hX v).trans (by have := hX.L_range.1; omega)

/-- From every position there are `O(L)` walks of length at most two ("Work per save"). -/
theorem walks_le (hE : Entries X num k es) (hinj : Function.Injective num) (hX : X.IsValid)
    (x : X.Pos) : (nb es (num x)).length +
      ((nb es (num x)).map fun a => (nb es a.1).length + 1).sum ≤ 15 * X.L := by
  have hL := hX.L_range.1
  have key : ∀ b, (∀ a ∈ nb es (num x), (nb es a.1).length + 1 ≤ b) →
      ((nb es (num x)).map fun a => (nb es a.1).length + 1).sum ≤ (nb es (num x)).length * b := by
    intro b hb
    refine (List.sum_le_length_nsmul _ b fun c hc => ?_).trans (by simp)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact hb a ha
  rcases x with u | v
  · have h1 := hE.length_row hinj hX u
    have h2 := key 4 fun a ha => by
      obtain ⟨x', h2, -, h3⟩ := hE.nb_sound hinj _ a ha
      rcases x' with u' | v
      · exact absurd rfl h3
      · rw [h2]
        have := hE.length_col hinj hX v
        omega
    omega
  · have h1 := hE.length_col hinj hX v
    have h2 := key (X.L + 3) fun a ha => by
      obtain ⟨x', h2, -, h3⟩ := hE.nb_sound hinj _ a ha
      rcases x' with u | v'
      · rw [h2]
        have := hE.length_row hinj hX u
        omega
      · exact absurd rfl h3
    have h3 := Nat.mul_le_mul_right (X.L + 3) h1
    omega

theorem abs_A_le (hX : X.IsValid) (u : X.Rows) (v : X.Cols) : |X.A u v| ≤ 1 := by
  classical
  have h1 := Lemma6_6.norm_le hX (Pi.single v 1)
  have h2 : ∑ c, (Pi.single v (1 : ℝ) : X.Cols → ℝ) c ^ 2 = 1 := by
    rw [Finset.sum_eq_single v (fun c _ hc => by rw [Pi.single_eq_of_ne hc]; norm_num)
      fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_pow]
  rw [h2, mulVec_single_one] at h1
  have h3 := Finset.single_le_sum (f := fun x => X.Aᵀ v x ^ 2) (fun x _ => sq_nonneg _)
    (Finset.mem_univ u)
  exact abs_le_one_iff_mul_self_le_one.2 (by
    have h4 : X.A u v ^ 2 ≤ (1 / 4) ^ 2 * 1 := h3.trans h1
    rw [← sq]
    exact h4.trans (by norm_num))

theorem abs_skew_le_one (hX : X.IsValid) (x x' : X.Pos) : |X.skew x x'| ≤ 1 := by
  rcases x with u | v <;> rcases x' with u' | v'
  · change |(0 : ℝ)| ≤ 1
    simp
  · exact abs_A_le hX u v'
  · change |-(X.A u' v)| ≤ 1
    rw [abs_neg]
    exact abs_A_le hX u' v
  · change |(0 : ℝ)| ≤ 1
    simp

theorem coeff_le (hE : Entries X num k es) (hinj : Function.Injective num) (hX : X.IsValid)
    (x : X.Pos) : ∀ a ∈ nb es (num x), a.2.natAbs ≤ 2 ^ k := by
  intro a ha
  obtain ⟨x', -, h2, -⟩ := hE.nb_sound hinj x a ha
  have h3 : |(a.2 : ℝ)| ≤ 2 ^ k := by
    rw [h2, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_skew_le_one hX _ _)
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at h3
  exact_mod_cast h3

end Entries

end Entries

/-! ## The program -/

section Cost

variable {X : Type*} {A : Layout X} {DA : Layout (List (ℕ × List (ℕ × ℤ)))} {dom : X → Prop}
  {h : X → ℕ}

/-- Put an entry at the end of a list. -/
theorem addTo_comp (hD : TreeOps DA (Layout.nat.prod .int).list) {s : X → List (ℕ × List (ℕ × ℤ))}
    {k : X → ℕ} {a : X → ℕ × ℤ} {T : X → ℕ} (hs : Computes A DA s dom h T)
    (hk : Computes A .nat k dom h T) (ha : Computes A (Layout.nat.prod .int) a dom h T)
    (hok : ∀ x, dom x → KeyOk (5000 * h x) (s x)) (K : ℕ)
    (hT : ∀ x, dom x → h x ≤ K * (T x + 1) ∧
      ((keyedFind (s x) (k x)).getD []).length ≤ K * (T x + 1)) :
    Computes A DA (fun x => addTo (s x) (k x) (a x)) dom h T := by
  have hb : ∀ x, dom x → keyBits (s x) ≤ 5001 * (h x + 1) ∧
      keyBits (s x) ≤ (5000 * K + 1) * (T x + 1) := fun x hx => by
    have h1 := (hok x hx).keyBits_le
    refine ⟨by omega, h1.trans ?_⟩
    have := Nat.mul_le_mul_left 5000 (hT x hx).1
    rw [Nat.add_mul, one_mul, Nat.mul_assoc]
    omega
  have h1 : Computes A (Layout.nat.prod .int).list.option (fun x => keyedFind (s x) (k x)) dom h T :=
    comp' (F := fun x => (s x, k x)) hD.find (pair' hs hk) (5001 + 5000 * K) fun x hx =>
      ⟨(hok x hx).1, (hb x hx).1.trans (Nat.mul_le_mul_right _ (by omega)),
        (hb x hx).2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  have h2 : Computes A (Layout.nat.prod .int).list (fun x => (keyedFind (s x) (k x)).getD []) dom h T :=
    congr' (match' (G := fun p : X × List (ℕ × ℤ) => p.2) h1 (snd' id') nil') fun x _ => by
      cases keyedFind (s x) (k x) <;> rfl
  have h3 : Computes A (Layout.nat.prod .int).list (fun x => [a x]) dom h T :=
    congr' (map' (l := fun _ => [()]) (f := fun x _ => a x) (B := .unit) (t := fun x _ => T x)
      (zero' (Computes.const (B := Layout.unit.list) [()] (fun i : Fin 2 => (i : ℕ))
        (fun s => ⟨rfl, by simp [Layout.unit], fun i hi => trivial⟩) _ _))
      (lift' ha fun _ hp => hp.1) 1 fun x _ => by simp) fun x _ => rfl
  have h4 : Computes A (Layout.nat.prod .int).list (fun x => (keyedFind (s x) (k x)).getD [] ++ [a x])
      dom h T :=
    comp' (F := fun x => ((keyedFind (s x) (k x)).getD [], [a x])) (Computes.append _ fun _ => 0)
      (pair' h2 h3) (K + 1) fun x hx => ⟨trivial, Nat.zero_le _, by
        have := (hT x hx).2
        rw [Nat.add_mul]
        dsimp only [List.length_singleton]
        omega⟩
  exact comp' (F := fun x => (s x, k x, (keyedFind (s x) (k x)).getD [] ++ [a x])) hD.insert
    (pair' hs (pair' hk h4)) (5001 + 5000 * K) fun x hx =>
      ⟨(hok x hx).1, (hb x hx).1.trans (Nat.mul_le_mul_right _ (by omega)),
        (hb x hx).2.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- The program for the lists of neighbors. -/
theorem adjOf_comp (hD : TreeOps DA (Layout.nat.prod .int).list) {es : X → List (ℕ × ℕ × ℤ)}
    {T d : X → ℕ} (hes : Computes A (Layout.nat.prod (Layout.nat.prod .int)).list es dom h T)
    (hlt : ∀ x, dom x → ∀ e ∈ es x, e.1 < 2 ^ (5000 * h x) ∧ e.2.1 < 2 ^ (5000 * h x))
    (hdeg : ∀ x, dom x → ∀ y, (∃ e ∈ es x, e.1 = y ∨ e.2.1 = y) → (nb (es x) y).length ≤ d x) (K : ℕ)
    (hT : ∀ x, dom x → (es x).length * (h x + d x + 1) ≤ K * (T x + 1))
    (hbit : ∀ x, dom x → ∀ e ∈ es x, e.2.2.natAbs < 2 ^ (5000 * h x)) :
    Computes A DA (fun x => adjOf (es x)) dom h T := by
  refine foldl' (B := Layout.nat.prod (Layout.nat.prod .int)) (f := fun _ s e => addEntry s e)
    (fun x l₁ s => s = adjOf l₁) (t := fun x _ => h x + d x) hes
    (comp' (F := fun _ => ()) hD.nil (Computes.const () (fun _ => 0) (fun _ => trivial) _ _ |> zero') 0
      fun x _ => ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩) ?_ (fun _ _ => rfl) ?_ K ?_
  · set dom' : X × List (ℕ × List (ℕ × ℤ)) × ℕ × ℕ × ℤ → Prop := fun p =>
      dom p.1 ∧ ∃ l₁ l₂, es p.1 = l₁ ++ p.2.2 :: l₂ ∧ p.2.1 = adjOf l₁ with hdom'
    have hs : ∀ {T' : X × List (ℕ × List (ℕ × ℤ)) × ℕ × ℕ × ℤ → ℕ},
        Computes (A.prod (DA.prod (Layout.nat.prod (Layout.nat.prod .int)))) DA (fun p => p.2.1)
          dom' (fun p => h p.1) T' := fst' (snd' id')
    have he : ∀ {T' : X × List (ℕ × List (ℕ × ℤ)) × ℕ × ℕ × ℤ → ℕ},
        Computes (A.prod (DA.prod (Layout.nat.prod (Layout.nat.prod .int))))
          (Layout.nat.prod (Layout.nat.prod .int)) (fun p => p.2.2) dom' (fun p => h p.1) T' :=
      snd' (snd' id')
    have hmem : ∀ p, dom' p → p.2.2 ∈ es p.1 := fun p ⟨_, l₁, l₂, h1, _⟩ => by
      rw [h1]
      exact List.mem_append_right _ List.mem_cons_self
    have hpre : ∀ p, dom' p → KeyOk (5000 * h p.1) p.2.1 ∧ ∀ y, (∃ e ∈ es p.1, e.1 = y ∨ e.2.1 = y) →
        ((keyedFind p.2.1 y).getD []).length ≤ d p.1 := by
      rintro p ⟨hx, l₁, l₂, h1, h2⟩
      obtain ⟨h3, h4⟩ := adjOf_spec (m := 5000 * h p.1) l₁ fun e he => hlt p.1 hx e (by
        rw [h1]
        exact List.mem_append_left _ he)
      rw [h2]
      refine ⟨h3, fun y hy => ?_⟩
      rw [h4]
      refine le_trans ?_ (hdeg p.1 hx y hy)
      rw [h1, nb_append, List.length_append]
      exact Nat.le_add_right _ _
    have hneg : Computes (A.prod (DA.prod (Layout.nat.prod (Layout.nat.prod .int)))) .int
        (fun p => -p.2.2.2.2) dom' (fun p => h p.1) fun p => h p.1 :=
      (PI.neg ⟨snd' (snd' he), 5000, fun p hp => (hbit p.1 hp.1 _ (hmem p hp)).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))⟩).1
    have hneg : Computes (A.prod (DA.prod (Layout.nat.prod (Layout.nat.prod .int)))) .int
        (fun p => -p.2.2.2.2) dom' (fun p => h p.1) fun p => h p.1 + d p.1 :=
      slow' hneg 1 fun p _ => by omega
    have hs1 := addTo_comp hD (T := fun p : X × List (ℕ × List (ℕ × ℤ)) × ℕ × ℕ × ℤ => h p.1 + d p.1)
      (k := fun p => p.2.2.2.1) (a := fun p => (p.2.2.1, p.2.2.2.2)) hs (fst' (snd' he))
      (pair' (fst' he) (snd' (snd' he))) (fun p hp => (hpre p hp).1) 1 fun p hp =>
        ⟨by omega, ((hpre p hp).2 _ ⟨_, hmem p hp, .inr rfl⟩).trans (by omega)⟩
    refine addTo_comp hD (T := fun p : X × List (ℕ × List (ℕ × ℤ)) × ℕ × ℕ × ℤ => h p.1 + d p.1)
      (k := fun p => p.2.2.1) (a := fun p => (p.2.2.2.1, -p.2.2.2.2)) hs1 (fst' he)
      (pair' (fst' (snd' he)) hneg) (fun p hp => (hpre p hp).1.insert (hlt p.1 hp.1 _ (hmem p hp)).2) 1
      fun p hp => ⟨by omega, ?_⟩
    rw [find_addTo (hpre p hp).1.1, List.length_append]
    have h1 := (hpre p hp).2 _ ⟨_, hmem p hp, .inl rfl⟩
    have h2 : (if p.2.2.2.1 = p.2.2.1 then [(p.2.2.1, p.2.2.2.2)] else []).length ≤ 1 := by
      split_ifs <;> simp
    omega
  · rintro x l₁ y l₂ s _ _ rfl
    simp [adjOf]
  · intro x hx
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    exact hT x hx

end Cost

end CalcProgram

end MinCostFlowRandomizedNearLinear
