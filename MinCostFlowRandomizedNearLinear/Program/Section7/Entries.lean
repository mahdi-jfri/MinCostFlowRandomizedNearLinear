module

public import MinCostFlowRandomizedNearLinear.Paper.Section7Defs
public import MinCostFlowRandomizedNearLinear.Program.Data
public import MinCostFlowRandomizedNearLinear.Program.Section7.Scatter

/-!
# The nonzero entries of `A`, `Aᵀ`, `B` and `Bᵀ`

`Rep` says that a list of entries describes a matrix. We go from the rows of `M` to the four lists that
Algorithm 5 uses, and show that `scat` is the product of the matrix with a vector.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace BoxProgram

/-- The value of an entry. -/
noncomputable def val (a : Ent) : ℝ := SparseRows.value a.2

variable {T S : Type*} [Fintype T] [Fintype S]

/-- The list `l` describes the matrix `N`. Row `t` has the number `tix t`, and column `s` has the number
`six s`. We say it with sums over all entries, for every function `f` of the place. -/
def Rep (l : List Ent) (N : Matrix T S ℝ) (tix : T → ℕ) (six : S → ℕ) : Prop :=
  ∀ f : ℕ → ℕ → ℝ, (l.map fun a => val a * f a.1 a.2.1).sum = ∑ t, ∑ s, N t s * f (tix t) (six s)

theorem val_eq (a : Ent) : val a = (if a.2.2.1 then -1 else 1) / 2 ^ a.2.2.2 := rfl

theorem abs_val (a : Ent) : |val a| = 1 / 2 ^ a.2.2.2 := by
  rw [val_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ a.2.2.2)]
  split_ifs <;> simp

/-! ### The product -/

theorem term_eq {E : ℕ} (u : List ℤ) {a : Ent} (h : a.2.2.2 ≤ E) :
    (term E u a : ℝ) = 2 ^ E * (val a * (u.getD a.2.1 0 : ℝ)) := by
  have e : (2 : ℝ) ^ E = 2 ^ (E - a.2.2.2) * 2 ^ a.2.2.2 := by rw [← pow_add]; congr 1; omega
  rw [val_eq, e, term]
  push_cast
  split_ifs <;> field_simp

theorem psum_eq {E : ℕ} {l : List Ent} (u : List ℤ) (t : ℕ) (h : ∀ a ∈ l, a.2.2.2 ≤ E) :
    (psum E l u t : ℝ) =
      2 ^ E * (l.map fun a => val a * (if a.1 = t then (u.getD a.2.1 0 : ℝ) else 0)).sum := by
  induction l with
  | nil => simp [psum]
  | cons a l ih =>
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons, mul_add, ← ih]
    unfold psum
    by_cases hat : a.1 = t
    · rw [List.filter_cons_of_pos (by simpa using hat), List.map_cons, List.sum_cons, ite_eq_left hat,
        ← term_eq u (h a List.mem_cons_self)]
      push_cast; rfl
    · rw [List.filter_cons_of_neg (by simpa using hat), ite_eq_right hat]
      simp

/-- `scat` is the product with the matrix. -/
theorem dyadic_scat {l : List Ent} {N : Matrix T S ℝ} {tix : T → ℕ} {six : S → ℕ}
    (hl : Rep l N tix six) (htix : Function.Injective tix) {E : ℕ} (hE : ∀ a ∈ l, a.2.2.2 ≤ E)
    {n : ℕ} (u : List ℤ) (e : ℕ) (t : T) (ht : tix t < n) :
    dyadic (e + E) (scat E n l u) (tix t) = ∑ s, N t s * dyadic e u (six s) := by
  classical
  have h1 : (scat E n l u).getD (tix t) 0 = psum E l u (tix t) := by
    rw [List.getD_eq_getElem _ _ (by rwa [length_scat])]
    simp [scat]
  have h2 := hl fun i j => if i = tix t then (u.getD j 0 : ℝ) else 0
  have h3 : ∑ t', ∑ s, N t' s * (if tix t' = tix t then (u.getD (six s) 0 : ℝ) else 0) =
      ∑ s, N t s * (u.getD (six s) 0 : ℝ) := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ hne
      simp [htix.ne hne]
    · intro h; exact absurd (Finset.mem_univ t) h
  unfold dyadic
  rw [h1, psum_eq u _ hE, h2, h3, pow_add, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  field_simp

/-! ### From one matrix to another -/

/-- Exchange rows and columns. -/
def swapE (l : List Ent) : List Ent := l.map fun a => (a.2.1, a.1, a.2.2)

/-- Forget the signs. -/
def absE (l : List Ent) : List Ent := l.map fun a => (a.1, a.2.1, false, a.2.2.2)

/-- Add the negative of every column `j`, with the number `c + j`. -/
def dblE (c : ℕ) (l : List Ent) : List Ent :=
  l ++ l.map fun a => (a.1, c + a.2.1, !a.2.2.1, a.2.2.2)

theorem Rep.swap {l : List Ent} {N : Matrix T S ℝ} {tix : T → ℕ} {six : S → ℕ}
    (h : Rep l N tix six) : Rep (swapE l) N.transpose six tix := fun f => by
  have h1 := h fun i j => f j i
  rw [Finset.sum_comm] at h1
  rw [swapE, List.map_map]
  exact h1

/-- The number of a column of `A = (M, -M)`. -/
def cix {c : ℕ} : Fin c ⊕ Fin c → ℕ := Sum.elim (fun j => j) fun j => c + j

theorem cix_injective {c : ℕ} : Function.Injective (cix (c := c)) := by
  rintro (i | i) (j | j) h <;> simp only [cix, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

theorem cix_lt {c : ℕ} (j : Fin c ⊕ Fin c) : cix j < 2 * c := by
  rcases j with j | j <;> simp only [cix, Sum.elim_inl, Sum.elim_inr] <;> omega

theorem exists_cix {c i : ℕ} (h : i < 2 * c) : ∃ j : Fin c ⊕ Fin c, cix j = i := by
  by_cases hi : i < c
  · exact ⟨.inl ⟨i, hi⟩, rfl⟩
  · exact ⟨.inr ⟨i - c, by omega⟩, by simp only [cix, Sum.elim_inr]; omega⟩

/-- The entries of `(N, N')`, where `N'` has the entries of `N` with other signs. -/
theorem rep_append {c : ℕ} {l l' : List Ent} {N N' : Matrix T (Fin c) ℝ} {tix : T → ℕ}
    (h : Rep l N tix fun j => j) (h' : Rep l' N' tix fun j => j) :
    Rep (l ++ l'.map fun a => (a.1, c + a.2.1, a.2.2)) (Matrix.fromCols N N') tix cix := fun f => by
  have h1 := h f
  have h2 := h' fun i j => f i (c + j)
  rw [List.map_append, List.sum_append, h1, List.map_map]
  have h3 : ((fun a => val a * f a.1 a.2.1) ∘ fun a : Ent => (a.1, c + a.2.1, a.2.2)) =
      fun a => val a * f a.1 (c + a.2.1) := rfl
  rw [h3, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_sum_type]
  rfl

theorem Rep.neg {l : List Ent} {N : Matrix T S ℝ} {tix : T → ℕ} {six : S → ℕ}
    (h : Rep l N tix six) : Rep (l.map fun a => (a.1, a.2.1, !a.2.2.1, a.2.2.2)) (-N) tix six :=
  fun f => by
    have h1 := h fun i j => -f i j
    have h2 : ∀ a : Ent, val (a.1, a.2.1, !a.2.2.1, a.2.2.2) = -val a := fun a => by
      simp only [val_eq]
      cases a.2.2.1 <;> simp [neg_div]
    simpa [List.map_map, Function.comp_def, h2] using h1

/-! ### The rows of `M` -/

/-- The nonzero entries of `M`, row after row. -/
def baseE (rows : SparseRows) : List Ent :=
  ((List.range rows.length).map fun i => (rows.getD i []).map fun a => (i, a)).flatten

theorem mem_baseE {rows : SparseRows} {a : Ent} (h : a ∈ baseE rows) :
    a.1 < rows.length ∧ ∃ row ∈ rows, a.2 ∈ row := by
  simp only [baseE, List.mem_flatten, List.mem_map, List.mem_range] at h
  obtain ⟨_, ⟨i, hi, rfl⟩, h⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  rw [List.getD_eq_getElem _ _ hi] at hb
  exact ⟨hi, _, List.getElem_mem hi, hb⟩

/-- A sum over the entries of a row, sorted by columns. -/
theorem sum_row {c : ℕ} (g : ℕ → ℝ) (w : ℕ × Bool × ℕ → ℝ) :
    ∀ row : List (ℕ × Bool × ℕ), (∀ a ∈ row, a.1 < c) →
      (row.map fun a => w a * g a.1).sum =
        ∑ j : Fin c, ((row.filter fun a => a.1 = (j : ℕ)).map w).sum * g j
  | [], _ => by simp
  | a :: row, h => by
    have ih := sum_row g w row fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨a.1, ha⟩),
      ← Finset.add_sum_erase (a := (⟨a.1, ha⟩ : Fin c)) _ _ (Finset.mem_univ _), ← add_assoc]
    congr 1
    · rw [List.filter_cons_of_pos (by simp), List.map_cons, List.sum_cons]
      ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : a.1 ≠ (j : ℕ) := fun e => (Finset.ne_of_mem_erase hj) (Fin.ext e.symm)
      rw [List.filter_cons_of_neg (by simpa using this)]

/-- The sum over all entries, row by row. -/
theorem sum_baseE (rows : SparseRows) (F : Ent → ℝ) : ((baseE rows).map F).sum =
    ∑ i : Fin rows.length, ((rows.getD i []).map fun a => F (i, a)).sum := by
  have h := Finset.sum_range (n := rows.length)
    fun i => ((rows.getD i []).map fun a => F (i, a)).sum
  rw [← h, baseE, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  simp only [Function.comp_def, List.map_map]
  rfl

theorem rep_base {rows : SparseRows} {c L e : ℕ} (h : rows.IsValid rows.length c L e) :
    Rep (baseE rows) (rows.matrix rows.length c) (fun i => i) fun j => j := fun f => by
  rw [sum_baseE]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_row (f i) SparseRows.value _ fun a ha => h.col_lt _
    (by rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem _) a ha

/-- A row has at most one entry in every column. -/
theorem abs_sum_filter (j : ℕ) {row : List (ℕ × Bool × ℕ)} (hn : (row.map Prod.fst).Nodup) :
    |((row.filter fun a => a.1 = j).map SparseRows.value).sum| =
      ((row.filter fun a => a.1 = j).map fun a => |SparseRows.value a|).sum := by
  have hlen : (row.filter fun a => a.1 = j).length ≤ 1 := by
    have h1 := List.nodup_iff_count_le_one.1 hn j
    rw [List.count, List.countP_map, List.countP_eq_length_filter] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 2
  generalize row.filter (fun a => a.1 = j) = l at hlen ⊢
  match l, hlen with
  | [], _ => simp
  | [a], _ => simp
  | _ :: _ :: _, hlen => simp at hlen

/-- So the entries of `|M|` are the entries of `M` without their signs. -/
theorem abs_matrix {rows : SparseRows} {c L e : ℕ} (h : rows.IsValid rows.length c L e)
    (i : Fin rows.length) (j : Fin c) : |rows.matrix rows.length c i j| =
      (((rows.getD i []).filter fun a => a.1 = (j : ℕ)).map fun a => |SparseRows.value a|).sum :=
  abs_sum_filter j (h.nodup _ (by rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem _))

theorem rep_absE {rows : SparseRows} {c L e : ℕ} (h : rows.IsValid rows.length c L e) :
    Rep (absE (baseE rows)) ((rows.matrix rows.length c).map fun a => |a|) (fun i => i) fun j => j :=
  fun f => by
  have h2 : ∀ a : Ent, val (a.1, a.2.1, false, a.2.2.2) = |SparseRows.value a.2| := fun a => by
    rw [show |SparseRows.value a.2| = |val a| from rfl, abs_val, val_eq]; simp
  rw [absE, List.map_map, sum_baseE]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : ((fun a => val a * f a.1 a.2.1) ∘ fun a : Ent => (a.1, a.2.1, false, a.2.2.2)) =
      fun a => |SparseRows.value a.2| * f a.1 a.2.1 := funext fun a => by
    rw [← h2 a]; rfl
  simp only [h3, Matrix.map_apply, abs_matrix h]
  exact sum_row (f i) (fun a => |SparseRows.value a|) (rows.getD i []) fun a ha => h.col_lt _
    (by rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem _) a ha

section Four

variable {rows : SparseRows} {c L e : ℕ}

theorem absE_dblE (l : List Ent) : absE (dblE c l) =
    absE l ++ (absE l).map fun a => (a.1, c + a.2.1, a.2.2) := by
  simp [absE, dblE, Function.comp_def]

/-- The entries of `A = (M, -M)`. -/
theorem rep_A (h : rows.IsValid rows.length c L e) (X : BoxData (Fin rows.length) (Fin c))
    (hM : X.M = rows.matrix rows.length c) :
    Rep (dblE c (baseE rows)) X.A (fun i => i) cix := by
  have h1 := rep_append (rep_base h) (rep_base h).neg
  rw [List.map_map] at h1
  rw [BoxData.A, hM]
  exact h1

/-- The entries of `B = |A|`. -/
theorem rep_B (h : rows.IsValid rows.length c L e) (X : BoxData (Fin rows.length) (Fin c))
    (hM : X.M = rows.matrix rows.length c) :
    Rep (absE (dblE c (baseE rows))) X.B (fun i => i) cix := by
  have h1 := rep_append (rep_absE h) (rep_absE h)
  rw [absE_dblE]
  have e : X.B = Matrix.fromCols ((rows.matrix rows.length c).map fun a => |a|)
      ((rows.matrix rows.length c).map fun a => |a|) := by
    ext i j
    rw [BoxData.B, BoxData.A, hM]
    rcases j with j | j <;> simp
  rw [e]
  exact h1

end Four

end BoxProgram

end MinCostFlowRandomizedNearLinear
