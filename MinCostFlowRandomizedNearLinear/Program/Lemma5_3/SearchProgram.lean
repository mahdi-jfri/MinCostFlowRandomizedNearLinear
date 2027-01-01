module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Search

/-!
# Lemma 5.3: the program for the connected components
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

/-- What holds before every step of the loop: `l` is the list of the steps that are left. -/
def SearchDom (x : ℕ × List (List ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (l : List ℕ) : Prop :=
  IsKeyed s.2 ∧ s.2.length + l.length ≤ x.1 + x.2.flatten.length ∧ ∀ a ∈ s.1, a.1 < x.1

/-- The number of bits of the number of steps. -/
def searchBits (x : ℕ × List (List ℕ)) : ℕ := Nat.size (x.1 + x.2.flatten.length)

theorem searchDom_step {x : ℕ × List (List ℕ)} (hx : ∀ v, ∀ u ∈ x.2.getD v [], u < x.1)
    {s : List (ℕ × ℕ) × List (ℕ × ℕ)} {y : ℕ} {l : List ℕ} (h : SearchDom x s (y :: l)) :
    SearchDom x (searchStep x.2 s) l := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.length_cons] at h2
  unfold searchStep
  by_cases h0 : 0 < s.1.length
  · rw [ite_eq_left (by simpa using h0)]
    refine ⟨?_, ?_, fun a ha => ?_⟩
    · dsimp only
      split_ifs
      · exact h1
      · exact isKeyed_insert h1 _ _
    · dsimp only
      split_ifs
      · omega
      · have := length_insert_le s.2 (s.1.headD (0, 0)).1 (s.1.headD (0, 0)).2
        omega
    · rcases List.mem_append.1 ha with h4 | h4
      · have h5 := List.mem_reverse.1 h4
        unfold pushes at h5
        split_ifs at h5
        · cases h5
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h5
          exact hx _ u hu
      · exact h3 a (List.mem_of_mem_tail h4)
  · rw [ite_eq_right (by simpa using h0)]
    exact ⟨h1, by omega, h3⟩

/-- One step of the search. -/
theorem computes_searchStep {D : Layout (List (ℕ × ℕ))}
    (hfind : Computes (D.prod .nat) Layout.nat.option (fun x => keyedFind x.1 x.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) fun x => keyBits x.1)
    (hins : Computes (D.prod (.prod .nat .nat)) D (fun x => keyedInsert x.1 x.2.1 x.2.2)
      (fun x => IsKeyed x.1) (fun x => keyBits x.1) fun x => keyBits x.1) :
    Computes ((Layout.nat.prod Layout.nat.list.list).prod (((Layout.prod .nat .nat).chain.prod D).prod .nat))
      ((Layout.prod .nat .nat).chain.prod D) (fun y => searchStep y.1.2 y.2.1)
      (fun y => y.1.2.length = y.1.1 ∧ ∃ l, SearchDom y.1 y.2.1 (y.2.2 :: l)) (fun y => searchBits y.1)
      (fun y => searchBits y.1 +
        if 0 < y.2.1.1.length then (pushes y.1.2 y.2.1).length else 0) := by
  let Y := (ℕ × List (List ℕ)) × (List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ
  have hlen : Computes (Layout.prod .nat .nat).chain .nat List.length (fun _ => True) (fun _ => 0)
      (fun _ => 0) := .rewire _ (fun _ => (1 : Fin 2)) fun _ _ _ _ h => h.1
  refine branch (c := fun y : Y => decide (0 < y.2.1.1.length)) (lt (natConst 0)
    (app₀ hlen (fst (fst (snd self))) fun _ _ => trivial)) ?_ (fst (snd self))
  let hd : Y → ℕ × ℕ := fun y => y.2.1.1.headD (0, 0)
  let d : Y → Prop := fun y => (y.1.2.length = y.1.1 ∧ ∃ l, SearchDom y.1 y.2.1 (y.2.2 :: l)) ∧
    decide (0 < y.2.1.1.length) = true
  have hs : ∀ T : Y → ℕ, Computes _ ((Layout.nat.prod Layout.nat.list.list).prod
      (((Layout.prod .nat .nat).chain.prod D).prod .nat)) (fun y : Y => y) d (fun y => searchBits y.1) T :=
    fun _ => self
  have hpop : ∀ T : Y → ℕ, Computes _ _ (fun y : Y => (hd y, y.2.1.1.tail)) d
      (fun y => searchBits y.1) T := fun T =>
    app₀ (F := fun y : Y => y.2.1.1) (computes_pop (Layout.prod .nat .nat) (0, 0))
      (fst (fst (snd (hs T)))) fun y hy => by
        have : 0 < y.2.1.1.length := by simpa using hy.2
        exact List.ne_nil_of_length_pos this
  have hM := fun T => snd (fst (snd (hs T)))
  have hadj := fun T => snd (fst (hs T))
  have hb : ∀ y : Y, d y → IsKeyed y.2.1.2 ∧
        keyBits y.2.1.2 ≤ 1 * (searchBits y.1 + 1) ∧ keyBits y.2.1.2 ≤ 1 * ((searchBits y.1 +
        if 0 < y.2.1.1.length then (pushes y.1.2 y.2.1).length else 0) + 1) := by
    rintro y ⟨⟨-, l, h1, h2, -⟩, -⟩
    have : keyBits y.2.1.2 ≤ searchBits y.1 := Nat.size_le_size (by omega)
    exact ⟨h1, by omega, by omega⟩
  have hf := isSome (app (F := fun y : Y => (y.2.1.2, (hd y).1)) (G := fun x => keyedFind x.1 x.2) hfind
    (pair (hM _) (fst (fst (hpop _)))) 1 hb)
  have hI := app (F := fun y : Y => (y.2.1.2, hd y)) (G := fun x => keyedInsert x.1 x.2.1 x.2.2) hins
    (pair (hM _) (fst (hpop _))) 1 hb
  have hlt : ∀ y : Y, d y → (hd y).1 < y.1.2.length := by
    rintro y ⟨⟨h0, l, -, -, h3⟩, h4⟩
    rw [h0]
    have h5 : 0 < y.2.1.1.length := by simpa using h4
    obtain ⟨a, t, h6⟩ := List.exists_cons_of_length_pos h5
    simp only [hd, h6]
    exact h3 a (by simp [h6])
  have hp : Computes _ (Layout.prod .nat .nat).list (fun y : Y => pushes y.1.2 y.2.1) _ _ _ :=
    branch hf nilConst (map (B := .nat) (l := fun y : Y => y.1.2.getD (hd y).1 [])
      (f := fun z : Y × ℕ => (z.2, (hd z.1).2)) (t := fun _ => 0)
      (getElem [] (sub (hadj _) fun _ h => h.1) (fst (fst (sub (hpop _) fun _ h => h.1))) fun y hy => hlt y hy.1)
      (pair (snd self) (lift (F := fun y : Y => (hd y).2) (snd (fst (hpop fun _ => 0))) fun _ h => h.1.1)) 1 fun y hy => by
        have h1 : 0 < y.2.1.1.length := by simpa using hy.1.2
        have h2 : (pushes y.1.2 y.2.1).length = (y.1.2.getD (hd y).1 []).length := by
          have h3 : (keyedFind y.2.1.2 (y.2.1.1.headD (0, 0)).1).isSome = false := hy.2
          simp only [pushes, h3]
          simp [hd]
        rw [ite_eq_left h1, h2]
        simp
        omega)
  refine pair (app (F := fun y : Y => (y.2.1.1.tail, pushes y.1.2 y.2.1)) (G := fun x => x.2.reverse ++ x.1)
    (.pushAll (Layout.prod .nat .nat) fun _ => 0) (pair (snd (hpop _)) hp) 1 fun y hy => ?_)
    (branch hf (sub (hM _) fun _ h => h.1) (sub hI fun _ h => h.1))
  have h1 : 0 < y.2.1.1.length := by simpa using hy.2
  rw [ite_eq_left h1]
  exact ⟨trivial, Nat.zero_le _, by dsimp only; omega⟩

/-- The search takes `O((n + q) log (n + q))` word operations for `n` vertices whose lists of neighbors have
the total length `q`. -/
theorem computes_labels : Computes (Layout.nat.prod Layout.nat.list.list) Layout.nat.list
    (fun x => labels x.1 x.2) (fun x => x.2.length = x.1 ∧ ∀ v, ∀ u ∈ x.2.getD v [], u < x.1) searchBits
    (fun x => (x.1 + x.2.flatten.length) * (searchBits x + 1)) := by
  obtain ⟨D, h₀, hfind, hins, -, -, -⟩ := exists_searchTree Layout.nat
  let A := Layout.nat.prod Layout.nat.list.list
  let X := ℕ × List (List ℕ)
  let dom : X → Prop := fun x => x.2.length = x.1 ∧ ∀ v, ∀ u ∈ x.2.getD v [], u < x.1
  let T : X → ℕ := fun x => (x.1 + x.2.flatten.length) * (searchBits x + 1)
  have hself : Computes A A (fun x => x) dom searchBits T := self
  have hT : ∀ x, x.1 + x.2.flatten.length ≤ T x := fun x =>
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hr : Computes A Layout.nat.list (fun x => List.range x.1) dom searchBits T :=
    range (fst hself) 1 fun x _ => by have := hT x; omega
  have hstart : Computes A ((Layout.prod .nat .nat).chain.prod D) (fun x => searchStart x.1) dom searchBits
      T := by
    refine pair (app (F := fun x : X => ([], (List.range x.1).map fun v => (v, v)))
      (G := fun x => x.2.reverse ++ x.1) (.pushAll (Layout.prod .nat .nat) fun _ => 0)
      (pair (fast (.nilChain _ _ _ _)) (map (f := fun z : X × ℕ => (z.2, z.2)) (t := fun _ => 0) hr
        (pair (snd self) (snd self)) 1 fun x _ => ?_)) 1 fun x _ => ?_) (app₀ (F := fun _ => ()) h₀
          (fast (.const () (fun i => i.elim0) (fun _ => trivial) _ _)) fun _ _ => trivial)
    · have := hT x
      simp
      omega
    · have := hT x
      refine ⟨trivial, Nat.zero_le _, ?_⟩
      simp
      omega
  have hsteps : Computes A Layout.nat.list (fun x => List.range x.1 ++ x.2.flatten) dom searchBits T := by
    refine append hr (flatten (snd hself) 1 fun x hx => ?_) 1 fun x _ => ?_
    · have := hT x
      rw [hx.1]
      omega
    · have := hT x
      rw [List.length_range]
      omega
  have hsearch : Computes A ((Layout.prod .nat .nat).chain.prod D) (fun x => search x.1 x.2) dom searchBits
      T := by
    refine foldl hsteps hstart SearchDom (fun x s l => l.length * (searchBits x + 1) + future x.1 x.2 s.2)
      (sub (computes_searchStep hfind hins) fun y hy => ⟨hy.1.1, hy.2⟩) (fun x _ => ?_)
      (fun x s y l hx h => searchDom_step hx.2 h) (fun x s y l hx h => ?_) 2 fun x hx => ?_
    · refine ⟨List.Pairwise.nil, by simp [searchStart], fun a ha => ?_⟩
      obtain ⟨v, hv, rfl⟩ : ∃ v, v < x.1 ∧ (v, v) = a := by simpa [searchStart] using ha
      exact hv
    · dsimp only
      rw [List.length_cons, Nat.succ_mul]
      split_ifs with h0
      · have := future_step x.1 x.2 s h.2.2 h0
        omega
      · have e : searchStep x.2 s = s := by simp [searchStep, h0]
        rw [e]
        omega
    · have h1 : future x.1 x.2 (searchStart x.1).2 = _ := future_nil x.1 x.2 hx.1
      have h2 := hT x
      rw [h1, List.length_append, List.length_range]
      change T x + _ ≤ _
      omega
  -- read the labels
  refine congr (bind hsearch (G := fun y : X × List (ℕ × ℕ) × List (ℕ × ℕ) =>
    (List.range y.1.1).map fun v => (keyedFind y.2.2 v).getD 0) ?_) (fun _ h => h) fun x _ => rfl
  refine map (B := .nat) (l := fun y : X × List (ℕ × ℕ) × List (ℕ × ℕ) => List.range y.1.1)
    (f := fun z : (X × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => (keyedFind z.1.2.2 z.2).getD 0)
    (t := fun z => searchBits z.1.1) (lift hr fun _ h => h.1) ?_ 1 fun y _ => ?_
  · refine getD (app (F := fun z : (X × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => (z.1.2.2, z.2))
      (G := fun x => keyedFind x.1 x.2) hfind (pair (snd (snd (fst self))) (snd self)) 1 fun z hz => ?_)
      fun _ => natConst 0
    obtain ⟨⟨hx, h2⟩, -⟩ := hz
    dsimp only
    rw [h2]
    have h3 : ∀ (l : List ℕ) s, SearchDom z.1.1 s l →
        SearchDom z.1.1 (l.foldl (fun s _ => searchStep z.1.1.2 s) s) [] := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons y l ih => exact fun s h => ih _ (searchDom_step hx.2 h)
    obtain ⟨h4, h5, -⟩ := h3 (List.range z.1.1.1 ++ z.1.1.2.flatten) (searchStart z.1.1.1)
      ⟨List.Pairwise.nil, by simp [searchStart], fun a ha => by
        obtain ⟨v, hv, rfl⟩ : ∃ v, v < z.1.1.1 ∧ (v, v) = a := by simpa [searchStart] using ha
        exact hv⟩
    have h6 : keyBits (search z.1.1.1 z.1.1.2).2 ≤ searchBits z.1.1 :=
      Nat.size_le_size (by simpa [search] using h5)
    exact ⟨h4, by omega, by omega⟩
  · dsimp only
    rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    rw [Nat.add_mul]
    omega

end TestProgram

end MinCostFlowRandomizedNearLinear
