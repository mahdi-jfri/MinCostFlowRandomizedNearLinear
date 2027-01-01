module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13.Rules

/-!
# Lemma 4.13: sums over the edges that cross a test

Every edge has a list of the tests that it crosses, and Algorithm 3 needs for every test the sum of a
number over the edges that cross it. The program `scatter` adds the numbers to an array with one entry for
each test.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_13

open Cslib.WordRAM ArrayRuns

/-- The sums of the second entries of the pairs in `l`, one sum for each first entry `i < m`. -/
def scatter (m : ℕ) (l : List (ℕ × ℤ)) : List ℤ :=
  (List.range m).map fun i => ((l.filter fun a => a.1 = i).map Prod.snd).sum

theorem length_scatter (m : ℕ) (l : List (ℕ × ℤ)) : (scatter m l).length = m := by
  simp [scatter]

theorem getElem_scatter {m : ℕ} (l : List (ℕ × ℤ)) {i : ℕ} (hi : i < (scatter m l).length) :
    (scatter m l)[i] = ((l.filter fun a => a.1 = i).map Prod.snd).sum := by
  simp [scatter]

/-- The sum of the magnitudes. -/
def mass (l : List (ℕ × ℤ)) : ℕ := (l.map fun a => a.2.natAbs).sum

theorem mass_append (l l' : List (ℕ × ℤ)) : mass (l ++ l') = mass l + mass l' := by
  simp [mass]

theorem mass_take_le (l : List (ℕ × ℤ)) (i : ℕ) : mass (l.take i) ≤ mass l := by
  conv_rhs => rw [← List.take_append_drop i l, mass_append]
  omega

theorem natAbs_sum_filter_le (l : List (ℕ × ℤ)) (i : ℕ) :
    ((l.filter fun a => a.1 = i).map Prod.snd).sum.natAbs ≤ mass l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have e : mass (a :: l) = a.2.natAbs + mass l := by simp [mass]
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.sum_cons]
      omega
    · omega

theorem natAbs_getElem_scatter_le {m : ℕ} (l : List (ℕ × ℤ)) {i : ℕ} (hi : i < (scatter m l).length) :
    (scatter m l)[i].natAbs ≤ mass l := by
  rw [getElem_scatter]
  exact natAbs_sum_filter_le l i

/-- One more pair changes one entry. -/
theorem scatter_append {m : ℕ} (l : List (ℕ × ℤ)) (a : ℕ × ℤ) (ha : a.1 < (scatter m l).length) :
    scatter m (l ++ [a]) = (scatter m l).set a.1 ((scatter m l)[a.1] + a.2) := by
  refine List.ext_getElem (by simp [length_scatter]) fun i h1 h2 => ?_
  rw [getElem_scatter, List.getElem_set]
  split
  · rename_i h
    subst h
    rw [getElem_scatter]
    simp
  · rename_i h
    rw [getElem_scatter]
    simp [h]

/-- The array of the loop. -/
def cells (m : ℕ) (l : List (ℕ × ℤ)) : Fin 1 → List ℕ := fun _ => (scatter m l).map Signed.encode

/-- One pass of the loop: read a pair and add its second entry. -/
def pass (x : (ℕ × List (ℕ × ℤ)) × ℕ) (a : Fin 1 → List ℕ) : ℕ × (Fin 1 → List ℕ) :=
  let b := x.1.2.getD x.2 (0, 0)
  (x.2 + 1, Function.update a 0 ((a 0).set b.1
    (Signed.encode (Signed.decode ((a 0)[b.1]?.getD 0) + b.2))))

/-- What holds before every pass. -/
def PassDom (x : (ℕ × List (ℕ × ℤ)) × ℕ) (a : Fin 1 → List ℕ) : Prop :=
  (∀ b ∈ x.1.2, b.1 < x.1.1) ∧ x.2 ≤ x.1.2.length ∧ a = cells x.1.1 (x.1.2.take x.2)

theorem pass_spec {x : (ℕ × List (ℕ × ℤ)) × ℕ} {a : Fin 1 → List ℕ} (h : PassDom x a)
    (hx : x.2 < x.1.2.length) :
    let b := x.1.2.getD x.2 (0, 0)
    b.1 < (a 0).length ∧ Signed.encode (Signed.decode ((a 0)[b.1]?.getD 0)) = (a 0)[b.1]?.getD 0 ∧
      (Signed.decode ((a 0)[b.1]?.getD 0)).natAbs ≤ mass x.1.2 ∧ b.2.natAbs ≤ mass x.1.2 ∧
      (pass x a).2 = cells x.1.1 (x.1.2.take (x.2 + 1)) := by
  obtain ⟨⟨m, l⟩, i⟩ := x
  obtain ⟨h1, h2, rfl⟩ := h
  dsimp only at h1 h2 hx ⊢
  have hb : l.getD i (0, 0) = l[i] := by simp [List.getD_eq_getElem?_getD, hx]
  have hm : l[i].1 < m := h1 _ (List.getElem_mem hx)
  have hs : l[i].1 < (scatter m (l.take i)).length := by rwa [length_scatter]
  have he : (cells m (l.take i) 0)[l[i].1]?.getD 0 =
      Signed.encode ((scatter m (l.take i))[l[i].1]) := by
    simp [cells, hs]
  rw [hb, he, Signed.decode_encode]
  refine ⟨by simpa [cells] using hs, rfl, (natAbs_getElem_scatter_le _ hs).trans (mass_take_le _ _),
    ?_, ?_⟩
  · exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.2 ⟨l[i], List.getElem_mem hx, rfl⟩)
  · funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [pass, hb, he, Signed.decode_encode, Function.update_self]
    rw [List.take_succ_eq_append_getElem hx]
    change _ = (scatter m _).map Signed.encode
    rw [scatter_append _ _ hs, List.map_set]
    rfl

theorem isWords_natInt : (Layout.nat.prod .int).IsWords := fun _ _ _ _ h => h

/-- Fewer inputs, and a program after this one. -/
theorem bind_updates {X Y Z : Type*} {A : Layout X} {B : Layout Y} {C : Layout Z}
    {F : X → (Fin 1 → List ℕ) → Y × (Fin 1 → List ℕ)}
    {F' : X × Y → (Fin 1 → List ℕ) → Z × (Fin 1 → List ℕ)}
    {dom d : X → (Fin 1 → List ℕ) → Prop} {dom' : X × Y → (Fin 1 → List ℕ) → Prop} {H : X → ℕ}
    (hF : Updates A B F d (fun x _ => H x) fun _ _ => 0)
    (hG : Updates (A.prod B) C F' dom' (fun x _ => H x.1) fun _ _ => 0)
    (hd : ∀ x a, dom x a → d x a) (h : ∀ x a, dom x a → dom' (x, (F x a).1) (F x a).2) :
    Updates A C (fun x a => F' (x, (F x a).1) (F x a).2) dom (fun x _ => H x) fun _ _ => 0 :=
  (updates_precomp hF id id 1 (fun _ _ _ h => h) hd (fun _ _ _ => rfl)
    (fun _ _ _ => by dsimp only [id]; omega) fun _ _ _ => by omega).bind hG
    fun x a hx => ⟨h x a hx, le_rfl⟩

/-- The input of the loop with its counter. -/
abbrev PassIn : Type := (ℕ × List (ℕ × ℤ)) × ℕ

/-- How the input of the loop is stored. -/
abbrev passLayout : Layout PassIn := (Layout.nat.prod (Layout.nat.prod .int).list).prod .nat

/-- The bound on the word size. -/
def passSize (x : PassIn) : ℕ := Nat.size (mass x.1.2)

theorem abs_le_passSize {x : PassIn} {z : ℤ} (hz : z.natAbs ≤ mass x.1.2) :
    |z| ≤ 2 ^ (1 * (passSize x + 1)) := by
  have h1 : z.natAbs < 2 ^ Nat.size (mass x.1.2) := lt_of_le_of_lt hz (Nat.lt_size_self _)
  have h2 : (2 : ℕ) ^ Nat.size (mass x.1.2) ≤ 2 ^ (1 * (passSize x + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by simp only [passSize]; omega)
  have h3 : z.natAbs ≤ 2 ^ (1 * (passSize x + 1)) := by omega
  zify at h3
  exact h3

/-- Read the pair. -/
theorem pass₁ : Updates (q := 1) passLayout (.prod .nat .int) (fun x a => (x.1.2.getD x.2 (0, 0), a))
    (fun x _ => x.2 < x.1.2.length) (fun x _ => passSize x) fun _ _ => 0 :=
  Updates.of_computes isWords_natInt (get (snd (fst self)) (snd self) _ fun _ h => h)

/-- Read the entry of the array. -/
theorem pass₂ : Updates (q := 1) (passLayout.prod (.prod .nat .int)) .nat
    (fun x a => ((a 0)[x.2.1]?.getD 0, a)) (fun x a => x.2.1 < (a 0).length)
    (fun x _ => passSize x.1) fun _ _ => 0 :=
  updates_precomp (Updates.read 0 fun _ _ => 0) (fun x => x.2.1)
    (fun i => Fin.natAdd _ (Fin.castAdd _ i)) 0 (fun _ _ _ h => h.2.1) (fun _ _ h => h)
    (fun _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) fun _ _ _ => Nat.zero_le _

/-- What the addition needs. -/
def AddDom (x : (PassIn × (ℕ × ℤ)) × ℕ) : Prop :=
  Signed.encode (Signed.decode x.2) = x.2 ∧ (Signed.decode x.2).natAbs ≤ mass x.1.1.1.2 ∧
    x.1.2.2.natAbs ≤ mass x.1.1.1.2

/-- Add. -/
theorem pass₃ : Updates (q := 1) ((passLayout.prod (.prod .nat .int)).prod .nat) (.prod .nat .nat)
    (fun x a => ((x.1.2.1, Signed.encode (Signed.decode x.2 + x.1.2.2)), a)) (fun x _ => AddDom x)
    (fun x _ => passSize x.1.1) fun _ _ => 0 := by
  have g₁ : Computes ((passLayout.prod (.prod .nat .int)).prod .nat) .int
      (fun x => Signed.decode x.2) AddDom (fun x => passSize x.1.1) (fun _ => 0) :=
    .rewire _ (fun i => Fin.natAdd _ i) fun x v s hx h => Eq.trans (show _ = x.2 from h.2) hx.1.symm
  have g₃ := intAdd g₁ (snd (snd (fst self))) (K := 1) (K' := 1)
    (fun x hx => abs_le_passSize hx.2.1) fun x hx => abs_le_passSize hx.2.2
  have g₄ : Computes ((passLayout.prod (.prod .nat .int)).prod .nat) .nat
      (fun x => Signed.encode (Signed.decode x.2 + x.1.2.2)) AddDom (fun x => passSize x.1.1)
      (fun _ => 0) := g₃
  exact Updates.of_computes (fun _ _ _ _ h => h) (pair (fst (snd (fst self))) g₄)

/-- Write. -/
theorem pass₄ : Updates (q := 1)
    (((passLayout.prod (.prod .nat .int)).prod .nat).prod (.prod .nat .nat)) .unit
    (fun x a => ((), Function.update a 0 ((a 0).set x.2.1 x.2.2))) (fun x a => x.2.1 < (a 0).length)
    (fun x _ => passSize x.1.1.1) fun _ _ => 0 :=
  updates_precomp (Updates.write 0 fun _ _ => 0) (fun x => x.2) (fun i => Fin.natAdd _ i) 0
    (fun _ _ _ h => h.2) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _)
    fun _ _ _ => Nat.zero_le _

/-- Count. -/
theorem pass₅ : Updates (q := 1)
    ((((passLayout.prod (.prod .nat .int)).prod .nat).prod (.prod .nat .nat)).prod .unit) .nat
    (fun x a => (x.1.1.1.1.2 + 1, a)) (fun x _ => x.1.1.1.1.2 < x.1.1.1.1.1.2.length)
    (fun x _ => passSize x.1.1.1.1) fun _ _ => 0 := by
  have g₁ : Computes ((((passLayout.prod (.prod .nat .int)).prod .nat).prod
      (.prod .nat .nat)).prod .unit) (.prod .nat .nat)
      (fun x => (x.1.1.1.1.2, x.1.1.1.1.1.2.length)) (fun x => x.1.1.1.1.2 < x.1.1.1.1.1.2.length)
      (fun x => passSize x.1.1.1.1) (fun _ => 0) :=
    pair (snd (fst (fst (fst (fst self))))) (length (snd (fst (fst (fst (fst (fst self)))))))
  have g₂ := app (Computes.succBelow (fun x => x.1 < x.2) (fun _ h => h) fun _ => 0) g₁
    (fun _ h => h) 0 (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  exact Updates.of_computes (fun _ _ _ _ h => h) g₂

/-- Write and count. -/
theorem pass₄₅ : Updates (q := 1)
    (((passLayout.prod (.prod .nat .int)).prod .nat).prod (.prod .nat .nat)) .nat
    (fun x a => (x.1.1.1.2 + 1, Function.update a 0 ((a 0).set x.2.1 x.2.2)))
    (fun x a => x.2.1 < (a 0).length ∧ x.1.1.1.2 < x.1.1.1.1.2.length)
    (fun x _ => passSize x.1.1.1) fun _ _ => 0 :=
  bind_updates (H := fun x : ((PassIn × (ℕ × ℤ)) × ℕ) × (ℕ × ℕ) => passSize x.1.1.1) pass₄ pass₅
    (fun _ _ h => h.1) fun _ _ h => h.2

/-- Add, write and count. -/
theorem pass₃₄ : Updates (q := 1) ((passLayout.prod (.prod .nat .int)).prod .nat) .nat
    (fun x a => (x.1.1.2 + 1, Function.update a 0 ((a 0).set x.1.2.1
      (Signed.encode (Signed.decode x.2 + x.1.2.2)))))
    (fun x a => AddDom x ∧ x.1.2.1 < (a 0).length ∧ x.1.1.2 < x.1.1.1.2.length)
    (fun x _ => passSize x.1.1) fun _ _ => 0 :=
  bind_updates (H := fun x : (PassIn × (ℕ × ℤ)) × ℕ => passSize x.1.1) pass₃ pass₄₅
    (fun _ _ h => h.1) fun _ _ h => h.2

/-- Everything after the pair is read. -/
theorem pass₂₃ : Updates (q := 1) (passLayout.prod (.prod .nat .int)) .nat
    (fun x a => (x.1.2 + 1, Function.update a 0 ((a 0).set x.2.1
      (Signed.encode (Signed.decode ((a 0)[x.2.1]?.getD 0) + x.2.2)))))
    (fun x a => x.2.1 < (a 0).length ∧ AddDom (x, (a 0)[x.2.1]?.getD 0) ∧ x.1.2 < x.1.1.2.length)
    (fun x _ => passSize x.1) fun _ _ => 0 :=
  bind_updates (H := fun x : PassIn × (ℕ × ℤ) => passSize x.1) pass₂ pass₃₄ (fun _ _ h => h.1)
    fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩

/-- The program for one pass. -/
theorem updates_pass : Updates passLayout .nat pass (fun x a => PassDom x a ∧ x.2 < x.1.2.length)
    (fun x _ => passSize x) (fun _ _ => 0) :=
  bind_updates pass₁ pass₂₃ (fun _ _ h => h.2) fun x a hx => by
    obtain ⟨h1, h2, h3, h4, -⟩ := pass_spec hx.1 hx.2
    exact ⟨h1, ⟨h2, h3, h4⟩, hx.2⟩

/-- The test of the loop. -/
theorem updates_more : Updates (q := 1) passLayout .bool
    (fun x a => (decide (x.2 < x.1.2.length), a)) PassDom (fun x _ => passSize x) fun _ _ => 0 := by
  have g₁ : Computes passLayout (.prod .nat .nat) (fun x => (x.2, x.1.2.length)) (fun _ => True)
      passSize (fun _ => 0) := pair (snd self) (length (snd (fst self)))
  have g := app (Computes.ltBit (fun _ => True) fun _ => 0) g₁ (fun _ _ => trivial) 0
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  exact updates_precomp (Updates.of_computes (q := 1) (fun _ _ _ _ h => h) g) id id 1
    (fun _ _ _ h => h) (fun _ _ _ => trivial) (fun _ _ _ => rfl)
    (fun _ _ _ => by dsimp only [id]; omega) (fun _ _ _ => by omega)

/-- The loop. -/
theorem updates_scatter : Updates passLayout .nat (fun x _ => (x.1.2.length, cells x.1.1 x.1.2))
    PassDom (fun x _ => passSize x) fun x _ => x.1.2.length - x.2 + 1 := by
  refine Updates.loop (t := fun _ _ => 0) (fun _ _ _ _ h => h) updates_more
    (updates_precomp updates_pass id id 1 (fun _ _ _ h => h)
      (fun _ _ h => ⟨h.1, of_decide_eq_true h.2⟩) (fun _ _ _ => rfl)
      (fun _ _ _ => by dsimp only [id]; omega) (fun _ _ _ => by omega)) ?_ ?_ ?_
  · exact fun x a hx hg => ⟨⟨hx.1, of_decide_eq_true hg,
      (pass_spec hx (of_decide_eq_true hg)).2.2.2.2⟩, le_rfl⟩
  · intro x a hx hg
    have h1 : ¬ x.2 < x.1.2.length := of_decide_eq_false hg
    have h2 : x.2 = x.1.2.length := by have := hx.2.1; omega
    refine ⟨Prod.ext h2.symm ?_, by omega⟩
    rw [hx.2.2, h2, List.take_length]
  · intro x a hx hg
    have h1 : x.2 < x.1.2.length := of_decide_eq_true hg
    refine ⟨rfl, ?_⟩
    change 0 + 1 + (x.1.2.length - (x.2 + 1) + 1) ≤ _
    omega

theorem cells_nil (m : ℕ) : (fun _ : Fin 1 => List.replicate m 0) = cells m [] := by
  funext _
  refine List.ext_getElem (by simp [cells, length_scatter]) fun i h1 h2 => ?_
  simp [cells, scatter, Signed.encode]

/-- **The program `scatter`.** It takes `O(m + |l|)` operations. -/
theorem computes_scatter : Computes (Layout.nat.prod (Layout.nat.prod .int).list) Layout.int.list
    (fun x => scatter x.1 x.2) (fun x => ∀ b ∈ x.2, b.1 < x.1) (fun x => Nat.size (mass x.2))
    (fun x => x.1 + x.2.length) := by
  have h₀ : Updates (q := 1) (Layout.nat.prod (Layout.nat.prod .int).list) .nat (fun _ a => (0, a))
      (fun x a => (∀ b ∈ x.2, b.1 < x.1) ∧ a = cells x.1 []) (fun x _ => Nat.size (mass x.2))
      (fun _ _ => 0) :=
    updates_wires _ (fun _ => none) fun _ _ _ _ _ _ => rfl
  have h₁ := h₀.bind updates_scatter fun x a hx => ⟨⟨hx.1, Nat.zero_le _, hx.2⟩, le_rfl⟩
  have h₂ := h₁.run (fun _ _ _ _ h => h) (n := fun x _ => x.1) (dom₀ := fun x => ∀ b ∈ x.2, b.1 < x.1)
    (size₀ := fun x => Nat.size (mass x.2)) (time₀ := fun _ => 0) (fun _ => fst self)
    fun x hx => ⟨⟨hx, cells_nil _⟩, le_rfl⟩
  have h₃ : Computes (Layout.nat.prod (Layout.nat.prod .int).list) Layout.nat.list.list
      (fun x => [(scatter x.1 x.2).map Signed.encode]) (fun x => ∀ b ∈ x.2, b.1 < x.1)
      (fun x => Nat.size (mass x.2)) (fun x => x.1 + x.2.length) :=
    (ofComap (snd h₂)).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x _ => by
      simp only [Fin.sum_univ_one]
      omega
  have h₄ := get h₃ (num 0) [] fun _ _ => Nat.zero_lt_one
  have h₅ : Computes Layout.nat.list Layout.int.list (List.map Signed.decode)
      (fun l => ∃ l', l = List.map Signed.encode l') (fun _ => 0) (fun _ => 0) := by
    refine .rewire _ id fun l v s hl h => ?_
    obtain ⟨l', rfl⟩ := hl
    have e : (l'.map Signed.encode).map Signed.decode = l' := by simp [Function.comp_def]
    rw [e]
    obtain ⟨a1, a2, a3⟩ := h
    refine ⟨a1.trans (by simp), by rw [List.length_map] at a2; exact a2, fun i hi => ?_⟩
    exact (a3 i (by simpa using hi)).trans (by simp)
  exact congr (app h₅ h₄ (fun x _ => ⟨scatter x.1 x.2, rfl⟩) 0 (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _) fun x _ => by simp [Function.comp_def]

end MinCostFlowRandomizedNearLinear.Lemma4_13
