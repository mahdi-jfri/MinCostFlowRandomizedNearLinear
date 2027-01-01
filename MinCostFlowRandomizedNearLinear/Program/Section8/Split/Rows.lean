module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Paths

/-!
# The rows and the capacities (for Lemma 8.7)

`idx` gives the number of a row of the network. We show that `row`, `L` and `u` are the incidence matrix,
the numbers `L(C)` and the capacities of the paper.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

/-- The entry of a sparse row in column `c`. -/
def ent (l : List (ℕ × Bool)) (c : ℕ) : ℝ :=
  ((l.filter fun a => decide (a.1 = c)).map fun a => if a.2 then (-1 : ℝ) else 1).sum

theorem ent_append (l l' : List (ℕ × Bool)) (c : ℕ) : ent (l ++ l') c = ent l c + ent l' c := by
  unfold ent; rw [List.filter_append, List.map_append, List.sum_append]

theorem ent_eq_zero {l : List (ℕ × Bool)} {c : ℕ} (h : ∀ a ∈ l, a.1 ≠ c) : ent l c = 0 := by
  unfold ent
  rw [List.filter_eq_nil_iff.2 fun a ha => by simpa using h a ha]; rfl

theorem ent_map {l : List ℕ} (hl : l.Nodup) (neg : Bool) (c : ℕ) :
    ent (l.map fun c => (c, neg)) c = if c ∈ l then (if neg then -1 else 1) else 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    have h1 : ent ((x :: l).map fun c => (c, neg)) c =
        (if x = c then (if neg then (-1 : ℝ) else 1) else 0) + ent (l.map fun c => (c, neg)) c := by
      unfold ent
      rw [List.map_cons, List.filter_cons]
      by_cases h : x = c <;> simp [h]
    rw [h1, ih hl.2]
    by_cases h : x = c
    · subst h; simp [hl.1]
    · simp [h, Ne.symm h]

/-- The sum of a column, as a real number. -/
theorem cast_csum (D : ℕ) (rows : ℕ → List (ℕ × Bool)) (g : ℕ → ℤ) (c : ℕ) :
    ((csum D rows g c : ℤ) : ℝ) = ∑ r ∈ Finset.range D, ent (rows r) c * g r := by
  have h1 : ∀ (l : List (ℕ × Bool)) (z : ℤ), (((l.map fun a => signed a.2 z).sum : ℤ) : ℝ) =
      (l.map fun a => if a.2 then (-1 : ℝ) else 1).sum * z := fun l z => by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.cast_add, ih, add_mul]
      congr 1
      unfold signed
      cases a.2 <;> simp
  unfold csum
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Int.cast_add, ih, Finset.sum_range_succ]
    congr 1
    rw [List.map_singleton, List.sum_singleton, h1]
    rfl

variable {X : Raw} {H : CutGraph (Fin X.n) (Fin X.m)} {S : SplitData (Fin X.n)}

open scoped Classical in
/-- The number of a node. -/
noncomputable def Raw.num (X : Raw) (C : Finset (Fin X.n)) : ℕ :=
  if h : ∃ c, (∃ v : Fin X.n, c ∈ X.path v) ∧ X.node c = C then h.choose else 0

/-- The number of a row. -/
noncomputable def Raw.idx (X : Raw) (S : SplitData (Fin X.n)) : S.Row (Fin X.m) → ℕ
  | .inl e => e
  | .inr (.inl C) => X.m + X.num C.1
  | .inr (.inr (.inl v)) => X.m + 2 * X.n + v
  | .inr (.inr (.inr v)) => X.m + 3 * X.n + v

namespace Agrees

theorem num_spec (hA : Agrees X H S) {C : Finset (Fin X.n)} (hC : C ∈ S.nodes) :
    (∃ v : Fin X.n, X.num C ∈ X.path v) ∧ X.node (X.num C) = C := by
  obtain ⟨v, hv⟩ := SplitData.nodes_nonempty hC
  obtain ⟨c, h1, h2⟩ := hA.exists_node hC hv
  have h : ∃ c, (∃ v : Fin X.n, c ∈ X.path v) ∧ X.node c = C := ⟨c, ⟨v, h1⟩, h2⟩
  unfold Raw.num
  rw [dite_eq_left h]
  exact h.choose_spec

theorem num_lt (hA : Agrees X H S) {C : Finset (Fin X.n)} (hC : C ∈ S.nodes) : X.num C < 2 * X.n := by
  obtain ⟨⟨v, hv⟩, -⟩ := hA.num_spec hC
  exact hA.path_lt v.2 hv

theorem num_node (hA : Agrees X H S) {c : ℕ} {v : Fin X.n} (hv : c ∈ X.path v) : X.num (X.node c) = c := by
  obtain ⟨⟨w, hw⟩, h⟩ := hA.num_spec (hA.node_mem hv)
  exact hA.node_inj (v := w) (Raw.mem_node.2 hw) h

theorem num_singleton (hA : Agrees X H S) (v : Fin X.n) : X.num {v} = v := by
  rw [← node_lt]; exact hA.num_node (v := v) (mem_path.2 (.inl rfl))

theorem mem_path_num (hA : Agrees X H S) {C : Finset (Fin X.n)} (hC : C ∈ S.nodes) (v : Fin X.n) :
    X.num C ∈ X.path v ↔ v ∈ C := by
  rw [← Raw.mem_node, (hA.num_spec hC).2]

theorem idx_lt (hA : Agrees X H S) (r : S.Row (Fin X.m)) : X.idx S r < X.D := by
  unfold Raw.D Raw.idx
  rcases r with e | C | v | v
  · have := e.2; dsimp only; omega
  · have := hA.num_lt C.2; dsimp only; omega
  · have := v.2; dsimp only; omega
  · have := v.2; dsimp only; omega

theorem idx_injective (hA : Agrees X H S) : Function.Injective (X.idx S) := by
  intro r r' h
  unfold Raw.idx at h
  rcases r with e | C | v | v <;> rcases r' with e' | C' | v' | v' <;> dsimp only at h
  · exact congrArg _ (Fin.ext h)
  · have := e.2; omega
  · have := e.2; omega
  · have := e.2; omega
  · have := e'.2; omega
  · have h1 : X.num C.1 = X.num C'.1 := by omega
    have h2 : C = C' := Subtype.ext (by rw [← (hA.num_spec C.2).2, h1, (hA.num_spec C'.2).2])
    rw [h2]
  · have := hA.num_lt C.2; omega
  · have := hA.num_lt C.2; omega
  · have := e'.2; omega
  · have := hA.num_lt C'.2; omega
  · rw [Fin.ext (by omega : (v : ℕ) = v')]
  · have := v.2; omega
  · have := e'.2; omega
  · have := hA.num_lt C'.2; omega
  · have := v'.2; omega
  · rw [Fin.ext (by omega : (v : ℕ) = v')]

/-- A sum over all rows is a sum over the rows of the network, if the other rows give zero. -/
theorem sum_rows (hA : Agrees X H S) (f : ℕ → ℝ)
    (hf : ∀ c < 2 * X.n, (∀ v : Fin X.n, c ∉ X.path v) → f (X.m + c) = 0) :
    ∑ r ∈ Finset.range X.D, f r = ∑ r : S.Row (Fin X.m), f (X.idx S r) := by
  classical
  have h1 : ∑ C : S.nodes, f (X.m + X.num C.1) = ∑ c ∈ Finset.range (2 * X.n), f (X.m + c) := by
    refine Finset.sum_of_injOn (fun C => X.num C.1) ?_ ?_ ?_ ?_
    · intro C _ C' _ h
      exact Subtype.ext (by rw [← (hA.num_spec C.2).2, ← (hA.num_spec C'.2).2]; exact congrArg _ h)
    · intro C _; exact Finset.mem_coe.2 (Finset.mem_range.2 (hA.num_lt C.2))
    · intro c hc h
      refine hf c (Finset.mem_range.1 hc) fun v hv => h ?_
      exact ⟨⟨X.node c, hA.node_mem hv⟩, by simp, hA.num_node hv⟩
    · intro C _; rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change _ = ∑ e : Fin X.m, f e + (∑ C : S.nodes, f (X.m + X.num C.1) + (∑ v : Fin X.n, f (X.m + 2 * X.n + v) +
    ∑ v : Fin X.n, f (X.m + 3 * X.n + v)))
  rw [h1, ← Finset.sum_range, ← Finset.sum_range fun v => f (X.m + 2 * X.n + v),
    ← Finset.sum_range fun v => f (X.m + 3 * X.n + v)]
  have h2 : X.D = X.m + (2 * X.n + (X.n + X.n)) := by unfold Raw.D; ring
  rw [h2, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  congr 2
  congr 1
  · exact Finset.sum_congr rfl fun v _ => by congr 1; ring
  · exact Finset.sum_congr rfl fun v _ => by congr 1; ring

/-! ### The entries of the rows -/

theorem mem_diff {l l' : List ℕ} {neg : Bool} {a : ℕ × Bool} :
    a ∈ Raw.diff l l' neg ↔ a.1 ∈ l ∧ a.1 ∉ l' ∧ a.2 = neg := by
  unfold Raw.diff
  rw [List.mem_map]
  have h : ∀ c, (l'.filter fun c' => decide (c' = c)).length = 0 ↔ c ∉ l' := fun c => by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun h hc => h c hc rfl, fun h x hx e => h (e ▸ hx)⟩
  simp only [List.mem_filter, decide_eq_true_eq, h]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨hc.1, hc.2, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨a.1, ⟨h1, h2⟩, by rw [← h3]⟩

theorem ent_diff {l l' : List ℕ} (hl : l.Nodup) (neg : Bool) (c : ℕ) :
    ent (Raw.diff l l' neg) c = if c ∈ l ∧ c ∉ l' then (if neg then -1 else 1) else 0 := by
  unfold Raw.diff
  rw [ent_map (hl.filter _)]
  have h : (l'.filter fun c' => decide (c' = c)).length = 0 ↔ c ∉ l' := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun h hc => h c hc rfl, fun h x hx e => h (e ▸ hx)⟩
  simp only [List.mem_filter, decide_eq_true_eq, h]

theorem src_lt (hA : Agrees X H S) {e : ℕ} (he : e < X.m) : X.src e < X.n := by
  rw [← hA.src_eq ⟨e, he⟩]; exact Fin.isLt _

theorem tgt_lt (hA : Agrees X H S) {e : ℕ} (he : e < X.m) : X.tgt e < X.n := by
  rw [← hA.tgt_eq ⟨e, he⟩]; exact Fin.isLt _

theorem nodup_path (hA : Agrees X H S) {v : ℕ} (hv : v < X.n) : (X.path v).Nodup := hA.path_nodup ⟨v, hv⟩

/-- The four kinds of rows. -/
theorem row_cases {r : ℕ} (hr : r < X.D) : r < X.m ∨ (∃ c < 2 * X.n, r = X.m + c) ∨
    (∃ v < X.n, r = X.m + 2 * X.n + v) ∨ ∃ v < X.n, r = X.m + 3 * X.n + v := by
  unfold Raw.D at hr
  by_cases h1 : r < X.m
  · exact .inl h1
  · by_cases h2 : r < X.m + 2 * X.n
    · exact .inr (.inl ⟨r - X.m, by omega, by omega⟩)
    · by_cases h3 : r < X.m + 3 * X.n
      · exact .inr (.inr (.inl ⟨r - (X.m + 2 * X.n), by omega, by omega⟩))
      · exact .inr (.inr (.inr ⟨r - (X.m + 3 * X.n), by omega, by omega⟩))

theorem row_edge {e : ℕ} (h : e < X.m) : X.row e =
    Raw.diff (X.path (X.src e)) (X.path (X.tgt e)) false ++ Raw.diff (X.path (X.tgt e)) (X.path (X.src e)) true :=
  ite_eq_left h

theorem row_link {c : ℕ} (h : c < 2 * X.n) : X.row (X.m + c) = [(c, false)] := by
  unfold Raw.row
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem row_left {v : ℕ} (h : v < X.n) : X.row (X.m + 2 * X.n + v) = (X.path v).map fun c => (c, true) := by
  unfold Raw.row
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem row_right {v : ℕ} : X.row (X.m + 3 * X.n + v) = (X.path v).map fun c => (c, true) := by
  unfold Raw.row
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A row lists every column at most once. -/
theorem nodup_row (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) : ((X.row r).map Prod.fst).Nodup := by
  have hd : ∀ (l l' : List ℕ) neg, (Raw.diff l l' neg).map Prod.fst =
      l.filter fun c => decide ((l'.filter fun c' => decide (c' = c)).length = 0) := fun l l' neg => by
    unfold Raw.diff; rw [List.map_map]; exact List.map_id _
  have hp : ∀ l : List ℕ, (l.map fun c => (c, true)).map Prod.fst = l := fun l => by
    rw [List.map_map]; exact List.map_id _
  rcases row_cases hr with h | ⟨c, h, rfl⟩ | ⟨v, h, rfl⟩ | ⟨v, h, rfl⟩
  · rw [row_edge h, List.map_append, List.nodup_append']
    refine ⟨by rw [hd]; exact (hA.nodup_path (hA.src_lt h)).filter _,
      by rw [hd]; exact (hA.nodup_path (hA.tgt_lt h)).filter _, fun c h1 h2 => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h2
    exact (mem_diff.1 ha).2.1 (e ▸ (mem_diff.1 hb).1)
  · rw [row_link h]; simp
  · rw [row_left h, hp]; exact hA.nodup_path h
  · rw [row_right, hp]; exact hA.nodup_path h

theorem length_row_le (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) : (X.row r).length ≤ 2 * X.κ := by
  have hκ : 32 ≤ X.κ := by rw [hA.κ_eq]; exact hA.hH.κ_ge
  have hd : ∀ (l l' : List ℕ) neg, (Raw.diff l l' neg).length ≤ l.length := fun l l' neg => by
    unfold Raw.diff; rw [List.length_map]; exact List.length_filter_le _ _
  rcases row_cases hr with h | ⟨c, h, rfl⟩ | ⟨v, h, rfl⟩ | ⟨v, h, rfl⟩
  · rw [row_edge h, List.length_append]
    have h1 := (hd (X.path (X.src r)) (X.path (X.tgt r)) false).trans (hA.path_length_le _)
    have h2 := (hd (X.path (X.tgt r)) (X.path (X.src r)) true).trans (hA.path_length_le _)
    omega
  · rw [row_link h, List.length_singleton]; omega
  · rw [row_left h, List.length_map]; have := hA.path_length_le v; omega
  · rw [row_right, List.length_map]; have := hA.path_length_le v; omega

theorem col_lt (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) : ∀ a ∈ X.row r, a.1 < 2 * X.n := by
  intro a ha
  rcases row_cases hr with h | ⟨c, h, rfl⟩ | ⟨v, h, rfl⟩ | ⟨v, h, rfl⟩
  · rw [row_edge h, List.mem_append] at ha
    rcases ha with ha | ha
    · exact hA.path_lt (hA.src_lt h) (mem_diff.1 ha).1
    · exact hA.path_lt (hA.tgt_lt h) (mem_diff.1 ha).1
  · rw [row_link h, List.mem_singleton] at ha; rw [ha]; exact h
  · rw [row_left h, List.mem_map] at ha; obtain ⟨c, hc, rfl⟩ := ha; exact hA.path_lt h hc
  · rw [row_right, List.mem_map] at ha; obtain ⟨c, hc, rfl⟩ := ha; exact hA.path_lt h hc

/-- In a list without repeated columns every entry is alone in its column. -/
theorem filter_col {Y : Type*} {l : List (ℕ × Y)} (hl : (l.map Prod.fst).Nodup) {a : ℕ × Y} (ha : a ∈ l) :
    (l.filter fun b => decide (b.1 = a.1)) = [a] := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.1 ha with rfl | ha
    · have h1 : (l.filter fun b => decide (b.1 = a.1)) = [] := List.filter_eq_nil_iff.2 fun b hb => by
        have : b.1 ≠ a.1 := fun h => hl.1 (h ▸ List.mem_map_of_mem hb)
        simpa using this
      rw [List.filter_cons, h1]; simp
    · have h1 : b.1 ≠ a.1 := fun h => hl.1 (h ▸ List.mem_map_of_mem ha)
      rw [List.filter_cons, ih hl.2 ha]; simp [h1]

theorem ent_of_mem {l : List (ℕ × Bool)} (hl : (l.map Prod.fst).Nodup) {a : ℕ × Bool} (ha : a ∈ l) :
    ent l a.1 = if a.2 then -1 else 1 := by
  unfold ent; rw [filter_col hl ha]; simp

/-- The entries are `0`, `1` and `-1`. -/
theorem ent_values {l : List (ℕ × Bool)} (hl : (l.map Prod.fst).Nodup) (c : ℕ) : ent l c = 0 ∨ |ent l c| = 1 := by
  by_cases h : ∃ a ∈ l, a.1 = c
  · obtain ⟨a, ha, rfl⟩ := h
    rw [ent_of_mem hl ha]
    right; split_ifs <;> simp
  · exact .inl (ent_eq_zero fun a ha e => h ⟨a, ha, e⟩)

theorem ent_abs {l : List (ℕ × Bool)} (hl : (l.map Prod.fst).Nodup) (c : ℕ) :
    ent (l.map fun a => (a.1, false)) c = |ent l c| := by
  by_cases h : ∃ a ∈ l, a.1 = c
  · obtain ⟨a, ha, rfl⟩ := h
    have h1 : ent (l.map fun a => (a.1, false)) (a.1, false).1 = _ := ent_of_mem (by rw [List.map_map]; exact hl)
      (List.mem_map.2 ⟨a, ha, rfl⟩)
    rw [h1, ent_of_mem hl ha]
    cases a.2 <;> simp
  · rw [ent_eq_zero fun a ha e => h ⟨a, ha, e⟩, abs_zero, ent_eq_zero]
    intro a ha e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact h ⟨b, hb, e⟩

/-- The entry of a row of the network at a node. -/
theorem ent_idx (hA : Agrees X H S) (r : S.Row (Fin X.m)) (C : S.nodes) :
    ent (X.row (X.idx S r)) (X.num C.1) = S.chi H r C := by
  classical
  rcases r with e | C' | v | v
  · have hs := hA.mem_path_num C.2 (H.graph.src e)
    have ht := hA.mem_path_num C.2 (H.graph.tgt e)
    rw [hA.src_eq] at hs
    rw [hA.tgt_eq] at ht
    change ent (X.row e) _ = S.chi H (.inl e) C
    rw [row_edge e.2, ent_append, ent_diff (hA.nodup_path (hA.src_lt e.2)), ent_diff (hA.nodup_path (hA.tgt_lt e.2))]
    simp only [hs, ht]
    unfold SplitData.chi
    by_cases h1 : H.graph.src e ∈ C.1 <;> by_cases h2 : H.graph.tgt e ∈ C.1 <;> simp [h1, h2]
  · change ent (X.row (X.m + X.num C'.1)) _ = S.chi H (.inr (.inl C')) C
    rw [row_link (hA.num_lt C'.2)]
    unfold SplitData.chi
    dsimp only
    by_cases h : C' = C
    · subst h; simp [ent]
    · have h1 : X.num C'.1 ≠ X.num C.1 := fun h1 => h (Subtype.ext (by
        rw [← (hA.num_spec C'.2).2, h1, (hA.num_spec C.2).2]))
      rw [ite_eq_right h, ent_eq_zero]
      simpa using h1
  · change ent (X.row (X.m + 2 * X.n + v)) _ = S.chi H (.inr (.inr (.inl v))) C
    rw [row_left v.2, ent_map (hA.nodup_path v.2)]
    simp only [hA.mem_path_num C.2]
    unfold SplitData.chi
    by_cases h : v ∈ C.1 <;> simp [h]
  · change ent (X.row (X.m + 3 * X.n + v)) _ = S.chi H (.inr (.inr (.inr v))) C
    rw [row_right, ent_map (hA.nodup_path v.2)]
    simp only [hA.mem_path_num C.2]
    unfold SplitData.chi
    by_cases h : v ∈ C.1 <;> simp [h]

/-- The rows of the network do not touch a column that belongs to no node. -/
theorem ent_dead (hA : Agrees X H S) {c : ℕ} (hc : ∀ v : Fin X.n, c ∉ X.path v) (r : S.Row (Fin X.m)) :
    ent (X.row (X.idx S r)) c = 0 := by
  refine ent_eq_zero fun a ha h => ?_
  subst h
  rcases r with e | C' | v | v
  · change a ∈ X.row e at ha
    rw [row_edge e.2, List.mem_append] at ha
    rcases ha with ha | ha
    · exact hc ⟨_, hA.src_lt e.2⟩ (mem_diff.1 ha).1
    · exact hc ⟨_, hA.tgt_lt e.2⟩ (mem_diff.1 ha).1
  · change a ∈ X.row (X.m + X.num C'.1) at ha
    rw [row_link (hA.num_lt C'.2), List.mem_singleton] at ha
    obtain ⟨⟨v, hv⟩, -⟩ := hA.num_spec C'.2
    exact hc v (by rw [ha]; exact hv)
  · change a ∈ X.row (X.m + 2 * X.n + v) at ha
    rw [row_left v.2, List.mem_map] at ha
    obtain ⟨c, h1, rfl⟩ := ha
    exact hc v h1
  · change a ∈ X.row (X.m + 3 * X.n + v) at ha
    rw [row_right, List.mem_map] at ha
    obtain ⟨c, h1, rfl⟩ := ha
    exact hc v h1

theorem ent_absRow (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) (c : ℕ) : ent (X.absRow r) c = |ent (X.row r) c| :=
  ent_abs (hA.nodup_row hr) c

/-- The sum of a column over the rows of the network. -/
theorem sum_col (hA : Agrees X H S) (C : S.nodes) (φ : ℝ → ℝ) (hφ : φ 0 = 0) (g : ℕ → ℝ) :
    ∑ r ∈ Finset.range X.D, φ (ent (X.row r) (X.num C.1)) * g r = ∑ r, φ (S.chi H r C) * g (X.idx S r) := by
  rw [hA.sum_rows]
  · exact Finset.sum_congr rfl fun r _ => by rw [hA.ent_idx]
  · intro c hc h
    rw [row_link hc, ent_eq_zero, hφ, zero_mul]
    intro a ha e
    rw [List.mem_singleton] at ha
    obtain ⟨⟨v, hv⟩, -⟩ := hA.num_spec C.2
    rw [ha] at e
    change c = X.num C.1 at e
    exact h v (by rw [e]; exact hv)

/-! ### Capacities -/

theorem cw_eq (hA : Agrees X H S) (e : Fin X.m) :
    (X.cw e : ℕ) = open scoped Classical in if S.cand (H.graph.src e) (H.graph.tgt e) then H.w e else 0 := by
  classical
  have h : S.cand (H.graph.src e) (H.graph.tgt e) ↔ X.cnd (X.src e) = X.cnd (X.tgt e) := by
    rw [hA.cnd_iff, hA.src_eq, hA.tgt_eq]
  unfold Raw.cw
  rw [← hA.w_eq]
  by_cases h1 : S.cand (H.graph.src e) (H.graph.tgt e)
  · rw [ite_eq_left (h.1 h1), ite_eq_left h1]
  · rw [ite_eq_right fun h2 => h1 (h.2 h2), ite_eq_right h1]

theorem val_edge {e : ℕ} (h : e < X.m) : X.val e = X.τ * X.cw e := ite_eq_left h

theorem val_link {c : ℕ} (h : c < 2 * X.n) : X.val (X.m + c) = 0 := by
  unfold Raw.val; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem val_left {v : ℕ} (h : v < X.n) : X.val (X.m + 2 * X.n + v) = X.nuL v := by
  unfold Raw.val
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem val_right {v : ℕ} : X.val (X.m + 3 * X.n + v) = X.nuR v := by
  unfold Raw.val
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- `L` is the number `L(C)`. -/
theorem L_eq (hA : Agrees X H S) (C : S.nodes) : X.L (X.num C.1) = S.L H C.1 := by
  classical
  have h1 : ((csum X.D X.absRow (fun r => (X.val r : ℤ)) (X.num C.1) : ℤ) : ℝ) = S.L H C.1 := by
    rw [cast_csum]
    have h2 : ∑ r ∈ Finset.range X.D, ent (X.absRow r) (X.num C.1) * (((X.val r : ℕ) : ℤ) : ℝ) =
        ∑ r ∈ Finset.range X.D, |ent (X.row r) (X.num C.1)| * (X.val r : ℝ) :=
      Finset.sum_congr rfl fun r hr => by rw [hA.ent_absRow (Finset.mem_range.1 hr)]; norm_num
    rw [h2, hA.sum_col C (fun x => |x|) abs_zero fun r => (X.val r : ℝ), Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have e1 : ∀ e : Fin X.m, |S.chi H (.inl e) C| * (X.val (X.idx S (.inl e)) : ℝ) =
        S.τ * (if S.cand (H.graph.src e) (H.graph.tgt e) ∧ ¬(H.graph.src e ∈ C.1 ↔ H.graph.tgt e ∈ C.1)
          then (H.w e : ℝ) else 0) := fun e => by
      change |S.chi H (.inl e) C| * (X.val (e : ℕ) : ℝ) = _
      rw [val_edge e.2, hA.cw_eq, hA.τ_eq]
      unfold SplitData.chi
      by_cases h1 : S.cand (H.graph.src e) (H.graph.tgt e) <;>
        by_cases h2 : H.graph.src e ∈ C.1 <;> by_cases h3 : H.graph.tgt e ∈ C.1 <;>
        simp [h1, h2, h3]
    have e2 : ∀ C' : S.nodes, |S.chi H (.inr (.inl C')) C| * (X.val (X.idx S (.inr (.inl C'))) : ℝ) = 0 :=
      fun C' => by
        change _ * (X.val (X.m + X.num C'.1) : ℝ) = 0
        rw [val_link (hA.num_lt C'.2)]; simp
    have e3 : ∀ v : Fin X.n, |S.chi H (.inr (.inr (.inl v))) C| * (X.val (X.idx S (.inr (.inr (.inl v)))) : ℝ) =
        if v ∈ C.1 then (S.νL v : ℝ) else 0 := fun v => by
      change _ * (X.val (X.m + 2 * X.n + v) : ℝ) = _
      rw [val_left v.2, hA.νL_eq]
      unfold SplitData.chi
      by_cases h : v ∈ C.1 <;> simp [h]
    have e4 : ∀ v : Fin X.n, |S.chi H (.inr (.inr (.inr v))) C| * (X.val (X.idx S (.inr (.inr (.inr v)))) : ℝ) =
        if v ∈ C.1 then (S.νR v : ℝ) else 0 := fun v => by
      change _ * (X.val (X.m + 3 * X.n + v) : ℝ) = _
      rw [val_right, hA.νR_eq]
      unfold SplitData.chi
      by_cases h : v ∈ C.1 <;> simp [h]
    simp only [e1, e2, e3, e4]
    rw [SplitData.L_cast, ← Finset.mul_sum, Finset.sum_const_zero, zero_add]
    unfold CutGraph.weightOf SplitData.ν
    rw [Finset.sum_filter]
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
    push_cast
    rw [Finset.sum_add_distrib]
  have h2 : csum X.D X.absRow (fun r => (X.val r : ℤ)) (X.num C.1) = S.L H C.1 := by exact_mod_cast h1
  unfold Raw.L
  rw [h2, Int.natAbs_natCast]

theorem Q_eq (hA : Agrees X H S) : 2 * X.Q = H.R := by
  unfold Raw.Q CutGraph.R
  rw [CutGraph.Q₀_eq, hA.κ_eq, hA.rounds_eq]; ring

theorem u_edge {e : ℕ} (h : e < X.m) : X.u e = 2 * X.Q * (X.τ * X.cw e) := ite_eq_left h

theorem u_link {c : ℕ} (h : c < 2 * X.n) : X.u (X.m + c) = if X.par c = c then 0 else X.L c := by
  unfold Raw.u; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem u_left {v : ℕ} (h : v < X.n) : X.u (X.m + 2 * X.n + v) = 2 * X.Q * X.nuL v := by
  unfold Raw.u
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem u_right {v : ℕ} : X.u (X.m + 3 * X.n + v) = 2 * X.Q * X.nuR v := by
  unfold Raw.u
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The capacities. -/
theorem u_eq (hA : Agrees X H S) (r : S.Row (Fin X.m)) : X.u (X.idx S r) = S.capR H r := by
  classical
  rcases r with e | C | v | v
  · change X.u e = if S.cand (H.graph.src e) (H.graph.tgt e) then H.R * (S.τ * H.w e) else 0
    rw [u_edge e.2, hA.Q_eq, hA.cw_eq, hA.τ_eq]
    split_ifs <;> simp
  · change X.u (X.m + X.num C.1) = if ∃ C', S.IsParent C' C.1 then S.L H C.1 else 0
    obtain ⟨⟨v, hv⟩, h⟩ := hA.num_spec C.2
    have h1 := hA.par_ne_iff hv
    rw [h] at h1
    rw [u_link (hA.num_lt C.2), hA.L_eq]
    by_cases h2 : ∃ C', S.IsParent C' C.1
    · rw [ite_eq_left h2, ite_eq_right (h1.2 h2)]
    · rw [ite_eq_right h2, ite_eq_left (not_not.1 fun h3 => h2 (h1.1 h3))]
  · change X.u (X.m + 2 * X.n + v) = H.R * S.νL v
    rw [u_left v.2, hA.Q_eq, hA.νL_eq]
  · change X.u (X.m + 3 * X.n + v) = H.R * S.νR v
    rw [u_right, hA.Q_eq, hA.νR_eq]

/-- A link that belongs to no node has capacity zero. -/
theorem u_dead (hA : Agrees X H S) {c : ℕ} (h : c < 2 * X.n) (hc : ∀ v : Fin X.n, c ∉ X.path v) :
    X.u (X.m + c) = 0 := by
  rw [u_link h, ite_eq_left]
  by_contra h1
  obtain ⟨v, hv, -⟩ := hA.par_spec h1
  exact hc v hv

/-- Every row belongs to the network or has capacity zero. -/
theorem exists_row (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) :
    (∃ r' : S.Row (Fin X.m), X.idx S r' = r) ∨ X.u r = 0 ∧ ∃ c < 2 * X.n, r = X.m + c := by
  rcases row_cases hr with h | ⟨c, h, rfl⟩ | ⟨v, h, rfl⟩ | ⟨v, h, rfl⟩
  · exact .inl ⟨.inl ⟨r, h⟩, rfl⟩
  · by_cases hc : ∃ v : Fin X.n, c ∈ X.path v
    · obtain ⟨v, hv⟩ := hc
      exact .inl ⟨.inr (.inl ⟨X.node c, hA.node_mem hv⟩), congrArg (X.m + ·) (hA.num_node hv)⟩
    · exact .inr ⟨hA.u_dead h (not_exists.1 hc), c, h, rfl⟩
  · exact .inl ⟨.inr (.inr (.inl ⟨v, h⟩)), rfl⟩
  · exact .inl ⟨.inr (.inr (.inr ⟨v, h⟩)), rfl⟩

theorem u_le (hA : Agrees X H S) {r : ℕ} (hr : r < X.D) : X.u r ≤ 2 ^ (10 * X.κ) := by
  rcases hA.exists_row hr with ⟨r', rfl⟩ | ⟨h, -⟩
  · rw [hA.u_eq, hA.κ_eq]; exact SplitData.capR_le hA.hH hA.hS r'
  · rw [h]; exact Nat.zero_le _

end Agrees

end SplitProgram

end MinCostFlowRandomizedNearLinear
