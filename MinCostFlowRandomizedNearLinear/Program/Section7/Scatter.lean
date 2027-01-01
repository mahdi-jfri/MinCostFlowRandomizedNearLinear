module

public import MinCostFlowRandomizedNearLinear.Program.Arrays
public import MinCostFlowRandomizedNearLinear.Program.Section7.Num

/-!
# Products with a sparse matrix

One program for the products with `A`, `Aᵀ`, `B` and `Bᵀ` in Algorithm 5. The matrix is a list of its
nonzero entries. The program goes through the entries and adds to an array on the result. So a product takes
one shift and one addition for each nonzero entry, as the paper says.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace BoxProgram

open Cslib.WordRAM ArrayRuns

/-- A nonzero entry `(t, s, negative, e)` of a matrix: the value `± 2^-e` in row `t` and column `s`. -/
abbrev Ent : Type := ℕ × ℕ × Bool × ℕ

/-- How an entry is stored. -/
abbrev entL : Layout Ent := Layout.nat.prod (Layout.nat.prod (Layout.bool.prod .nat))

/-- What an entry adds to its row, in units of `2^-E` times the unit of `u`. -/
def term (E : ℕ) (u : List ℤ) (a : Ent) : ℤ :=
  (if a.2.2.1 then -u.getD a.2.1 0 else u.getD a.2.1 0) * 2 ^ (E - a.2.2.2)

/-- Entry `t` of the product. -/
def psum (E : ℕ) (l : List Ent) (u : List ℤ) (t : ℕ) : ℤ :=
  ((l.filter fun a => a.1 = t).map (term E u)).sum

/-- The product, a vector with `n` entries. -/
def scat (E n : ℕ) (l : List Ent) (u : List ℤ) : List ℤ :=
  (List.range n).map (psum E l u)

theorem length_scat (E n : ℕ) (l : List Ent) (u : List ℤ) : (scat E n l u).length = n := by
  simp [scat]

theorem natAbs_psum_le {E : ℕ} {u : List ℤ} {M : ℕ} (t : ℕ) :
    ∀ l : List Ent, (∀ a ∈ l, (term E u a).natAbs ≤ M) → (psum E l u t).natAbs ≤ l.length * M
  | [], _ => by simp [psum]
  | a :: l, h => by
    have ih := natAbs_psum_le t l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    rw [List.length_cons, Nat.succ_mul]
    unfold psum at ih ⊢
    by_cases hat : a.1 = t
    · rw [List.filter_cons_of_pos (by simpa using hat), List.map_cons, List.sum_cons]
      exact (Int.natAbs_add_le _ _).trans (by omega)
    · rw [List.filter_cons_of_neg (by simpa using hat)]
      omega

theorem psum_take_succ (E : ℕ) (l : List Ent) (u : List ℤ) (t : ℕ) {k : ℕ} (hk : k < l.length) :
    psum E (l.take (k + 1)) u t =
      psum E (l.take k) u t + if l[k].1 = t then term E u l[k] else 0 := by
  unfold psum
  rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.map_append, List.sum_append]
  congr 1
  by_cases h : l[k].1 = t
  · rw [List.filter_cons_of_pos (by simpa using h), ite_eq_left h]; simp
  · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h]; simp

/-- The input of the program: `ℓ`, the number `n` of rows, the entries, and the vector `u`. -/
abbrev ScatIn : Type := ℕ × ℕ × List Ent × List ℤ

/-- How the input is stored. -/
abbrev scatL : Layout ScatIn := Layout.nat.prod (Layout.nat.prod (entL.list.prod Layout.int.list))

/-- The entries lie in the matrix, and all numbers have at most `k (ℓ + 1)` bits. -/
structure ScatDom (k : ℕ) (x : ScatIn) : Prop where
  lt : ∀ a ∈ x.2.2.1, a.1 < x.2.1 ∧ a.2.1 < x.2.2.2.length
  exp_le : ∀ a ∈ x.2.2.1, a.2.2.2 ≤ 64 * x.1
  size_u : ∀ z ∈ x.2.2.2, Nat.size z.natAbs ≤ k * (x.1 + 1)
  size_l : Nat.size x.2.2.1.length ≤ k * (x.1 + 1)

theorem size_term {k : ℕ} {x : ScatIn} (hx : ScatDom k x) (a : Ent) :
    Nat.size (term (64 * x.1) x.2.2.2 a).natAbs ≤ (k + 64) * (x.1 + 1) := by
  have h1 := size_getD hx.size_u a.2.1
  have h2 : (term (64 * x.1) x.2.2.2 a).natAbs =
      (x.2.2.2.getD a.2.1 0).natAbs * 2 ^ (64 * x.1 - a.2.2.2) := by
    unfold term
    rw [Int.natAbs_mul, Int.natAbs_pow]
    split_ifs <;> simp
  rw [h2]
  have h3 := size_shift_le (x.2.2.2.getD a.2.1 0).natAbs (64 * x.1 - a.2.2.2)
  rw [Nat.add_mul]
  omega

theorem size_psum {k : ℕ} {x : ScatIn} (hx : ScatDom k x) (i t : ℕ) :
    Nat.size (psum (64 * x.1) (x.2.2.1.take i) x.2.2.2 t).natAbs ≤ (2 * k + 64) * (x.1 + 1) := by
  have h1 := natAbs_psum_le (E := 64 * x.1) (u := x.2.2.2) (M := 2 ^ ((k + 64) * (x.1 + 1))) t
    (x.2.2.1.take i) fun a _ => (Nat.size_le.1 (size_term hx a)).le
  have h2 : (x.2.2.1.take i).length ≤ x.2.2.1.length := by simp
  have h3 := h1.trans (Nat.mul_le_mul_right _ h2)
  have h4 := Nat.size_le_size h3
  have h5 := size_shift_le x.2.2.1.length ((k + 64) * (x.1 + 1))
  have h6 := hx.size_l
  have e : (2 * k + 64) * (x.1 + 1) = k * (x.1 + 1) + (k + 64) * (x.1 + 1) := by ring
  omega

/-- The array after the first `i` entries. -/
def arr (x : ScatIn) (i : ℕ) : List ℕ :=
  (scat (64 * x.1) x.2.1 (x.2.2.1.take i) x.2.2.2).map Signed.encode

theorem getElem?_arr (x : ScatIn) (i : ℕ) {t : ℕ} (ht : t < x.2.1) :
    (arr x i)[t]? = some (Signed.encode (psum (64 * x.1) (x.2.2.1.take i) x.2.2.2 t)) := by
  simp [arr, scat, ht]

/-- The entry number `i`. -/
def entAt (y : ScatIn × ℕ) : Ent := y.1.2.2.1[y.2]?.getD (0, 0, false, 0)

theorem entAt_eq {y : ScatIn × ℕ} (h : y.2 < y.1.2.2.1.length) : entAt y = y.1.2.2.1[y.2] := by
  simp [entAt, h]

/-- The new value of the array entry that an entry of the matrix changes. -/
def newVal (y : ScatIn × ℕ) (w : ℕ) : ℕ :=
  Signed.encode (Signed.decode w + term (64 * y.1.1) y.1.2.2.2 (entAt y))

theorem arr_succ (x : ScatIn) {i : ℕ} (hi : i < x.2.2.1.length) (hlt : (entAt (x, i)).1 < x.2.1) :
    (arr x i).set (entAt (x, i)).1 (newVal (x, i) ((arr x i)[(entAt (x, i)).1]?.getD 0)) =
      arr x (i + 1) := by
  refine List.ext_getElem? fun t => ?_
  rw [List.getElem?_set]
  have hlen : (arr x i).length = x.2.1 := by simp [arr, scat]
  have hlen' : (arr x (i + 1)).length = x.2.1 := by simp [arr, scat]
  by_cases ht : t < x.2.1
  · rw [getElem?_arr x (i + 1) ht, psum_take_succ _ _ _ _ hi, ← entAt_eq (y := (x, i)) hi]
    by_cases h : (entAt (x, i)).1 = t
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left rfl, getElem?_arr x i ht]
      simp [newVal]
    · rw [ite_eq_right h, ite_eq_right h, getElem?_arr x i ht, add_zero]
  · rw [List.getElem?_eq_none (by omega : (arr x (i + 1)).length ≤ t)]
    rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega)]

section Program

theorem restrict {X Y : Type*} {q : ℕ} {A : Layout X} {B : Layout Y}
    {F : X → (Fin q → List ℕ) → Y × (Fin q → List ℕ)}
    {dom dom' : X → (Fin q → List ℕ) → Prop} {size time : X → (Fin q → List ℕ) → ℕ}
    (h : Updates A B F dom size time) (hd : ∀ x a, dom' x a → dom x a) :
    Updates A B F dom' size time :=
  updates_precomp h id id 1 (fun _ _ _ h => h) hd (fun _ _ _ => rfl)
    (fun _ _ _ => by simp only [id]; omega) fun _ _ _ => by simp only [id]; omega

variable (k : ℕ)

/-- The passes of the loop: entry `i` exists. -/
def StepDom (y : ScatIn × ℕ) : Prop := ScatDom k y.1 ∧ y.2 < y.1.2.2.1.length

/-- The place and the value of an update. -/
theorem computes_term : Computes (scatL.prod .nat) (Layout.nat.prod .int)
    (fun y => ((entAt y).1, term (64 * y.1.1) y.1.2.2.2 (entAt y))) (StepDom k) (fun y => y.1.1)
    (fun _ => 0) := by
  have h0 := ident (scatL.prod .nat) (StepDom k) (fun y => y.1.1) (fun _ => 0)
  have hell : Amt (scatL.prod .nat) (StepDom k) (fun y => y.1.1) (fun _ => 0) fun y => y.1.1 :=
    ⟨fst (fst h0), 1, fun y _ => by omega⟩
  have hx := fst h0
  have hp := snd (snd hx)
  have hl := fst hp
  have hul := snd hp
  have hi := snd h0
  have he : Computes (scatL.prod .nat) entL entAt (StepDom k) (fun y => y.1.1) (fun _ => 0) :=
    comp (F := fun y : ScatIn × ℕ => (y.1.2.2.1, y.2)) (Computes.get entL (0, 0, false, 0) fun _ => 0)
      (pair hl hi) 0 (fun y hy => hy.2) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  have hmem : ∀ y, StepDom k y → entAt y ∈ y.1.2.2.1 := fun y hy => by
    rw [entAt_eq hy.2]; exact List.getElem_mem _
  have he2 := snd he
  have hsrc := fst he2
  have he3 := snd he2
  have hneg := fst he3
  have hexp := snd he3
  have hu : Num (scatL.prod .nat) (StepDom k) (fun y => y.1.1) (fun _ => 0)
      fun y => y.1.2.2.2.getD (entAt y).2.1 0 :=
    Num.get hul hsrc (fun y hy => (hy.1.lt _ (hmem y hy)).2) k fun y hy => hy.1.size_u
  have hs : Amt (scatL.prod .nat) (StepDom k) (fun y => y.1.1) (fun _ => 0)
      fun y => 64 * y.1.1 - (entAt y).2.2.2 :=
    (hell.cmul 64).sub ⟨hexp, 64, fun y hy => (hy.1.exp_le _ (hmem y hy)).trans (by
      change _ ≤ 64 * (y.1.1 + 1); omega)⟩
  exact pair (fst he) ((Num.ite hneg hu.neg hu).shift hs).1

/-- What the array holds when the loop is at entry `i`. -/
def LoopDom (y : ScatIn × ℕ) (a : Fin 1 → List ℕ) : Prop :=
  ScatDom k y.1 ∧ y.2 ≤ y.1.2.2.1.length ∧ a 0 = arr y.1 y.2

/-- One pass of the loop: add one entry of the matrix to the array. -/
def stepFn (y : ScatIn × ℕ) (a : Fin 1 → List ℕ) : ℕ × (Fin 1 → List ℕ) :=
  (y.2 + 1, Function.update a 0
    ((a 0).set (entAt y).1 (newVal y ((a 0)[(entAt y).1]?.getD 0))))

/-- The new value, from the update and the word that was in the array. -/
theorem computes_newVal : Computes (((scatL.prod .nat).prod (Layout.nat.prod .int)).prod .nat)
    (Layout.nat.prod .nat)
    (fun z => (z.1.2.1, Signed.encode (Signed.decode z.2 + z.1.2.2)))
    (fun z => Nat.size z.1.2.2.natAbs ≤ (k + 64) * (z.1.1.1.1 + 1) ∧
      ∃ v : ℤ, z.2 = Signed.encode v ∧ Nat.size v.natAbs ≤ (2 * k + 64) * (z.1.1.1.1 + 1))
    (fun z => z.1.1.1.1) (fun _ => 0) := by
  set dom : ((ScatIn × ℕ) × (ℕ × ℤ)) × ℕ → Prop := fun z =>
    Nat.size z.1.2.2.natAbs ≤ (k + 64) * (z.1.1.1.1 + 1) ∧
      ∃ v : ℤ, z.2 = Signed.encode v ∧ Nat.size v.natAbs ≤ (2 * k + 64) * (z.1.1.1.1 + 1)
  have h0 := ident (((scatL.prod .nat).prod (Layout.nat.prod .int)).prod .nat) dom
    (fun z => z.1.1.1.1) (fun _ => 0)
  have hu := snd (fst h0)
  have ht : Num (((scatL.prod .nat).prod (Layout.nat.prod .int)).prod .nat) dom
      (fun z => z.1.1.1.1) (fun _ => 0) fun z => z.1.2.2 := ⟨snd hu, k + 64, fun z hz => hz.1⟩
  have hw : Num (((scatL.prod .nat).prod (Layout.nat.prod .int)).prod .nat) dom
      (fun z => z.1.1.1.1) (fun _ => 0) fun z => Signed.decode z.2 := by
    refine ⟨comp (Computes.rewire (A := .nat) (B := .int) (F := Signed.decode)
      (dom := fun w => ∃ v : ℤ, w = Signed.encode v) (fun _ => 0) (fun i => i) ?_) (snd h0) 0
      (fun z hz => hz.2.imp fun _ h => h.1) (fun _ _ => by omega) (fun _ _ => by omega),
      2 * k + 64, fun z hz => ?_⟩
    · rintro x v s ⟨z, rfl⟩ h
      change v (0 : Fin 1) = Signed.encode (Signed.decode (Signed.encode z))
      rw [Signed.decode_encode]
      exact h
    · obtain ⟨-, v, hv, h⟩ := hz
      simp only [hv, Signed.decode_encode]
      exact h
  refine pair (fst hu) (comp (Computes.rewire (A := .int) (B := .nat) (F := Signed.encode)
      (dom := fun _ => True) (fun _ => 0) (fun i => i) fun _ _ _ _ h => h) (hw.add ht).1 0
      (fun _ _ => trivial) (fun _ _ => by omega) (fun _ _ => by omega))

theorem loopDom_word {y : ScatIn × ℕ} {a : Fin 1 → List ℕ} (hy : LoopDom k y a)
    (hlt : y.2 < y.1.2.2.1.length) : (a 0)[(entAt y).1]?.getD 0 =
      Signed.encode (psum (64 * y.1.1) (y.1.2.2.1.take y.2) y.1.2.2.2 (entAt y).1) := by
  rw [hy.2.2, getElem?_arr y.1 y.2 ((hy.1.lt _ (by
    rw [entAt_eq hlt]; exact List.getElem_mem _)).1)]
  rfl

theorem updates_step : Updates (scatL.prod .nat) .nat stepFn
    (fun y a => LoopDom k y a ∧ y.2 < y.1.2.2.1.length) (fun y _ => y.1.1) (fun _ _ => 0) := by
  have h1 := Updates.of_computes (q := 1) (B := Layout.nat.prod .int) (fun _ _ _ _ h => h)
    (computes_term k)
  have h2 : Updates (q := 1) ((scatL.prod .nat).prod (Layout.nat.prod .int)) .nat
      (fun z a => ((a 0)[z.2.1]?.getD 0, a)) (fun z a => z.2.1 < (a 0).length)
      (fun z _ => z.1.1.1) (fun _ _ => 0) :=
    updates_precomp (Updates.read (q := 1) 0 fun _ _ => 0) (fun z => z.2.1)
      (fun _ => Fin.natAdd (scatL.prod .nat).words (0 : Fin 2)) 1 (fun _ _ _ h => h.2.1)
      (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => by omega) fun _ _ _ => by omega
  have h3 := Updates.of_computes (q := 1) (B := Layout.nat.prod .nat) (fun _ _ _ _ h => h)
    (computes_newVal k)
  have h4 : Updates (q := 1) ((((scatL.prod .nat).prod (Layout.nat.prod .int)).prod .nat).prod
      (Layout.nat.prod .nat)) .unit
      (fun z a => ((), Function.update a 0 ((a 0).set z.2.1 z.2.2))) (fun z a => z.2.1 < (a 0).length)
      (fun z _ => z.1.1.1.1.1) (fun _ _ => 0) :=
    updates_precomp (Updates.write (q := 1) 0 fun _ _ => 0) (fun z => z.2)
      (fun i => Fin.natAdd (((scatL.prod .nat).prod (Layout.nat.prod .int)).prod .nat).words i) 1
      (fun _ _ _ h => h.2)
      (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => by omega) fun _ _ _ => by omega
  -- the next index
  have h5 : Computes (((((scatL.prod .nat).prod (Layout.nat.prod .int)).prod .nat).prod
      (Layout.nat.prod .nat)).prod .unit) .nat (fun z => z.1.1.1.1.2 + 1)
      (fun z => Nat.size z.1.1.1.1.2 ≤ k * (z.1.1.1.1.1.1 + 1)) (fun z => z.1.1.1.1.1.1)
      (fun _ => 0) := by
    have h0 := ident (((((scatL.prod .nat).prod (Layout.nat.prod .int)).prod .nat).prod
      (Layout.nat.prod .nat)).prod .unit) (fun z => Nat.size z.1.1.1.1.2 ≤ k * (z.1.1.1.1.1.1 + 1))
      (fun z => z.1.1.1.1.1.1) (fun _ => 0)
    have hi := snd (fst (fst (fst (fst h0))))
    have hadd := pair hi (natConst 1 _ _ _)
    refine comp (F := fun z : ((((ScatIn × ℕ) × (ℕ × ℤ)) × ℕ) × (ℕ × ℕ)) × Unit =>
      (z.1.1.1.1.2, 1)) computes_add hadd (k + 1) (fun _ _ => trivial) (fun z hz => ?_)
      (fun _ _ => Nat.zero_le _)
    have e : Nat.size 1 = 1 := by simp
    simp only [bits₂, e, Nat.add_mul]
    omega
  have h5' := Updates.of_computes (q := 1) (B := .nat) (fun _ _ _ _ h => h) h5
  have g4 := (restrict (dom' := fun z a => z.2.1 < (a 0).length ∧
    Nat.size z.1.1.1.2 ≤ k * (z.1.1.1.1.1 + 1)) h4 fun _ _ h => h.1).bind h5'
    fun z a hz => ⟨hz.2, le_rfl⟩
  have g3 := (restrict (dom' := fun z a => z.1.2.1 < (a 0).length ∧
      Nat.size z.1.1.2 ≤ k * (z.1.1.1.1 + 1) ∧
      Nat.size z.1.2.2.natAbs ≤ (k + 64) * (z.1.1.1.1 + 1) ∧
      ∃ v : ℤ, z.2 = Signed.encode v ∧ Nat.size v.natAbs ≤ (2 * k + 64) * (z.1.1.1.1 + 1)) h3
    fun _ _ h => h.2.2).bind g4 fun z a hz => ⟨⟨hz.1, hz.2.1⟩, le_rfl⟩
  have g2 := (restrict (dom' := fun z a => z.2.1 < (a 0).length ∧
      Nat.size z.1.2 ≤ k * (z.1.1.1 + 1) ∧
      Nat.size z.2.2.natAbs ≤ (k + 64) * (z.1.1.1 + 1) ∧
      ∃ v : ℤ, (a 0)[z.2.1]?.getD 0 = Signed.encode v ∧
        Nat.size v.natAbs ≤ (2 * k + 64) * (z.1.1.1 + 1)) h2
    fun _ _ h => h.1).bind g3 fun z a hz => ⟨hz, le_rfl⟩
  have g1 := (restrict (dom' := fun y a => LoopDom k y a ∧ y.2 < y.1.2.2.1.length) h1
    fun _ _ h => ⟨h.1.1, h.2⟩).bind g2 fun y a hy => ⟨⟨?_, ?_, ?_, ?_⟩, le_rfl⟩
  · exact g1
  · have h6 : entAt y ∈ y.1.2.2.1 := by rw [entAt_eq hy.2]; exact List.getElem_mem _
    have h7 : (a 0).length = y.1.2.1 := by rw [hy.1.2.2]; simp [arr, scat]
    change _ < (a 0).length
    rw [h7]
    exact (hy.1.1.lt _ h6).1
  · exact (Nat.size_le_size hy.2.le).trans hy.1.1.size_l
  · exact size_term hy.1.1 _
  · exact ⟨_, loopDom_word k hy.1 hy.2, size_psum hy.1.1 _ _⟩

/-- The whole loop. -/
theorem updates_loop : Updates (scatL.prod .nat) .nat
    (fun y _ => (y.1.2.2.1.length, fun _ => arr y.1 y.1.2.2.1.length)) (LoopDom k)
    (fun y _ => y.1.1) (fun y _ => y.1.2.2.1.length - y.2 + 1) := by
  have hgo : Computes (scatL.prod .nat) .bool (fun y => decide (y.2 < y.1.2.2.1.length))
      (fun y => ScatDom k y.1 ∧ y.2 ≤ y.1.2.2.1.length) (fun y => y.1.1) (fun _ => 0) := by
    have h0 := ident (scatL.prod .nat) (fun y => ScatDom k y.1 ∧ y.2 ≤ y.1.2.2.1.length)
      (fun y => y.1.1) (fun _ => 0)
    have hl := fst (snd (snd (fst h0)))
    have hn := comp (Computes.length entL fun _ => 0) hl 0 (fun _ _ => trivial)
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    refine comp computes_lt (pair (snd h0) hn) (2 * k) (fun _ _ => trivial) (fun y hy => ?_)
      (fun _ _ => Nat.zero_le _)
    have h1 := hy.1.size_l
    have h2 := Nat.size_le_size hy.2
    simp only [bits₂, Nat.mul_assoc]
    omega
  refine Updates.loop (fun _ _ _ _ h => h)
    (restrict (Updates.of_computes (fun _ _ _ _ h => h) hgo) fun _ _ h => ⟨h.1, h.2.1⟩)
    ((restrict (updates_step k) fun _ _ h => ⟨h.1, by simpa using h.2⟩)) ?_ ?_ ?_
  · intro y a hy hlt
    have hlt : y.2 < y.1.2.2.1.length := by simpa using hlt
    refine ⟨⟨hy.1, hlt, ?_⟩, le_rfl⟩
    have h1 := arr_succ y.1 hlt (hy.1.lt _ (by
      rw [entAt_eq hlt]; exact List.getElem_mem _)).1
    simp only [stepFn, Function.update_self, hy.2.2]
    exact h1
  · intro y a hy hge
    have hge : ¬ y.2 < y.1.2.2.1.length := by simpa using hge
    have e : y.2 = y.1.2.2.1.length := le_antisymm hy.2.1 (not_lt.1 hge)
    refine ⟨Prod.ext e.symm (funext fun i => ?_), by omega⟩
    rw [Subsingleton.elim i 0]
    exact (hy.2.2.trans (by rw [e])).symm
  · intro y a hy hlt
    have hlt : y.2 < y.1.2.2.1.length := by simpa using hlt
    refine ⟨rfl, ?_⟩
    simp only [stepFn]
    omega

theorem arr_zero (x : ScatIn) : arr x 0 = List.replicate x.2.1 0 := by
  refine List.ext_getElem (by simp [arr, scat]) fun t h1 h2 => ?_
  simp [arr, scat, psum, Signed.encode]

/-- The product with a sparse matrix, in one step for each row and each nonzero entry. -/
theorem computes_scat : Computes scatL Layout.int.list
    (fun x => scat (64 * x.1) x.2.1 x.2.2.1 x.2.2.2) (ScatDom k) (fun x => x.1)
    (fun x => x.2.1 + x.2.2.1.length) := by
  -- start the loop at entry `0`
  have hz : Updates (q := 1) scatL .nat (fun _ a => (0, a)) (fun x a => LoopDom k (x, 0) a)
      (fun x _ => x.1) (fun _ _ => 0) :=
    restrict (Updates.of_computes (fun _ _ _ _ h => h)
      (natConst (A := scatL) 0 (ScatDom k) (fun x => x.1) fun _ => 0)) fun _ _ h => h.1
  have hl := hz.bind (updates_loop k) fun x a h => ⟨h, le_rfl⟩
  have h0 := ident scatL (ScatDom k) (fun x => x.1) (fun x => x.2.1 + x.2.2.1.length)
  have hr := Updates.run (fun _ _ _ _ h => h) hl (n := fun x _ => x.2.1) (dom₀ := ScatDom k)
    (size₀ := fun x => x.1) (time₀ := fun x => x.2.1 + x.2.2.1.length)
    (fun _ => fst (snd h0)) fun x hx => ⟨⟨hx, Nat.zero_le _, (arr_zero x).symm⟩, le_rfl⟩
  have hr' := mono (T' := fun x => x.2.1 + x.2.2.1.length) hr (fun _ h => h) 3 fun x _ => by
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
    omega
  -- the array is a list of words, and each word is an integer
  have h1 := uncomap (B := Layout.nat.list.list) List.ofFn (snd hr')
  have h2 := comp (Computes.get Layout.nat.list [] fun _ => 0)
    (pair h1 (natConst 0 (ScatDom k) (fun x => x.1) fun x => x.2.1 + x.2.2.1.length)) 0
    (fun x _ => by simp) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  have h3 : Computes Layout.nat.list Layout.int.list (List.map Signed.decode)
      (fun l => ∃ l' : List ℤ, l = l'.map Signed.encode) (fun _ => 0) (fun _ => 0) := by
    refine Computes.rewire _ (fun i => i) ?_
    rintro x v s ⟨l, rfl⟩ ⟨g1, g2, g3⟩
    have e : (l.map Signed.encode).map Signed.decode = l := by
      rw [List.map_map]
      exact (List.map_congr_left fun z _ => Signed.decode_encode z).trans (List.map_id _)
    rw [e]
    refine ⟨g1.trans (by simp), ?_, fun i hi => ?_⟩
    · rw [List.length_map] at g2
      exact g2
    · have := g3 i (by simpa using hi)
      simp only [List.getElem_map] at this
      exact this
  refine congr (comp h3 h2 0 (fun x _ => ⟨scat (64 * x.1) x.2.1 x.2.2.1 x.2.2.2, ?_⟩)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)) fun x _ => ?_
  · simp [arr]
  · simp [arr, Function.comp_def]

end Program

end BoxProgram

end MinCostFlowRandomizedNearLinear
