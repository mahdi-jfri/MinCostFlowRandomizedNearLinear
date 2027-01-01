module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Field.GeomSum
public import MinCostFlowRandomizedNearLinear.Paper.Section6Defs

/-!
# Lemma 6.3: helpers on `up` and on one column tree
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma6_3

/-! ## The function `up` -/

theorem up_pos {x : ℝ} (hx : 0 < x) : 0 < up x := by
  rw [up, ite_eq_right (not_le.2 hx)]
  positivity

theorem up_nonneg (x : ℝ) : 0 ≤ up x := by
  unfold up
  split_ifs
  · exact le_rfl
  · positivity

theorem le_up (x : ℝ) : x ≤ up x := by
  unfold up
  split_ifs with h
  · exact h
  · exact_mod_cast Int.self_le_zpow_clog (b := 2) (by norm_num) x

theorem up_le_two_mul {x : ℝ} (hx : 0 ≤ x) : up x ≤ 2 * x := by
  unfold up
  split_ifs with h
  · linarith
  · have h1 := Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) (not_le.1 h)
    rw [Nat.cast_ofNat, zpow_sub_one₀ (by norm_num)] at h1
    linarith

/-- `up x` is the least power of two that is at least `x`. -/
theorem up_le {x y : ℝ} (hy : IsPowTwo y) (hxy : x ≤ y) : up x ≤ y := by
  obtain ⟨k, rfl⟩ := hy
  unfold up
  split_ifs with h
  · positivity
  · have h1 := Int.clog_mono_right (b := 2) (not_le.1 h) hxy
    have h2 := Int.clog_zpow (R := ℝ) (b := 2) (by norm_num) k
    rw [Nat.cast_ofNat] at h2
    rw [h2] at h1
    exact zpow_le_zpow_right₀ (by norm_num) h1

theorem up_eq {y : ℝ} (hy : IsPowTwo y) : up y = y :=
  le_antisymm (up_le hy le_rfl) (le_up y)

theorem up_mono {x y : ℝ} (hxy : x ≤ y) : up x ≤ up y := by
  by_cases hy : y ≤ 0
  · rw [up, ite_eq_left (hxy.trans hy)]
    exact up_nonneg y
  · refine up_le ⟨Int.clog 2 y, ?_⟩ (hxy.trans (le_up y))
    rw [up, ite_eq_right hy]

/-! ## Trees with distinct leaves -/

variable {R : Type*} [DecidableEq R]

open RowTree

/-- The labels of the leaves, with multiplicity. -/
def leaves : RowTree R → Multiset R
  | leaf i => {i}
  | node a b => leaves a + leaves b

theorem mem_rows {t : RowTree R} {i : R} : i ∈ t.rows ↔ i ∈ leaves t := by
  induction t with
  | leaf k => simp [rows, leaves]
  | node a b iha ihb => simp [rows, leaves, iha, ihb]

theorem rows_nonempty (t : RowTree R) : t.rows.Nonempty := by
  induction t with
  | leaf k => simp [rows]
  | node a b iha _ => exact iha.mono Finset.subset_union_left

theorem self_mem_nodes (t : RowTree R) : t ∈ t.nodes := by
  cases t <;> simp [nodes]

theorem rows_subset {t x : RowTree R} (hx : x ∈ t.nodes) : x.rows ⊆ t.rows := by
  induction t with
  | leaf k =>
    rw [nodes, Finset.mem_singleton] at hx
    rw [hx]
  | node a b iha ihb =>
    rw [nodes, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact subset_rfl
    · exact (iha hx).trans Finset.subset_union_left
    · exact (ihb hx).trans Finset.subset_union_right

/-- The children of a node of the tree are nodes of the tree. -/
theorem child_mem {t x c : RowTree R} (hx : x ∈ t.nodes) (hc : x.IsParent c) : c ∈ t.nodes := by
  induction t with
  | leaf k =>
    rw [nodes, Finset.mem_singleton] at hx
    obtain ⟨a, b, h, -⟩ := hc
    rw [hx] at h
    cases h
  | node a b iha ihb =>
    rw [nodes, Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with rfl | hx | hx
    · obtain ⟨a', b', h, h'⟩ := hc
      cases h
      rcases h' with rfl | rfl
      · exact .inr (.inl (self_mem_nodes _))
      · exact .inr (.inr (self_mem_nodes _))
    · exact .inr (.inl (iha hx))
    · exact .inr (.inr (ihb hx))

theorem rows_disjoint {a b : RowTree R} (h : (leaves (node a b)).Nodup) :
    Disjoint a.rows b.rows := by
  rw [Finset.disjoint_left]
  intro i ha hb
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 h).2.2 (mem_rows.1 ha) (mem_rows.1 hb)

omit [DecidableEq R] in
theorem nodup_left {a b : RowTree R} (h : (leaves (node a b)).Nodup) : (leaves a).Nodup :=
  (Multiset.nodup_add.1 h).1

omit [DecidableEq R] in
theorem nodup_right {a b : RowTree R} (h : (leaves (node a b)).Nodup) : (leaves b).Nodup :=
  (Multiset.nodup_add.1 h).2.1

theorem nodup_node {t x : RowTree R} (h : (leaves t).Nodup) (hx : x ∈ t.nodes) :
    (leaves x).Nodup := by
  induction t with
  | leaf k =>
    rw [nodes, Finset.mem_singleton] at hx
    rwa [hx]
  | node a b iha ihb =>
    rw [nodes, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact h
    · exact iha (nodup_left h) hx
    · exact ihb (nodup_right h) hx

/-- A node of `a` is not a node of `b`, because the leaves are distinct. -/
theorem nodes_disjoint {a b x : RowTree R} (h : Disjoint a.rows b.rows) (ha : x ∈ a.nodes) :
    x ∉ b.nodes := by
  intro hb
  obtain ⟨i, hi⟩ := rows_nonempty x
  exact Finset.disjoint_left.1 h (rows_subset ha hi) (rows_subset hb hi)

theorem node_notMem_left {a b : RowTree R} (h : Disjoint a.rows b.rows) :
    node a b ∉ a.nodes := by
  intro hm
  obtain ⟨i, hi⟩ := rows_nonempty b
  exact Finset.disjoint_right.1 h hi (rows_subset hm (Finset.mem_union_right _ hi))

theorem node_notMem_right {a b : RowTree R} (h : Disjoint a.rows b.rows) :
    node a b ∉ b.nodes := by
  intro hm
  obtain ⟨i, hi⟩ := rows_nonempty a
  exact Finset.disjoint_left.1 h hi (rows_subset hm (Finset.mem_union_left _ hi))

/-- A tree with distinct leaves is not a child of one of its nodes. -/
theorem not_parent_root {t x : RowTree R} (h : (leaves t).Nodup) (hx : x ∈ t.nodes) :
    ¬x.IsParent t := by
  rintro ⟨a, b, rfl, hc⟩
  have hd := rows_disjoint (nodup_node h hx)
  rcases hc with rfl | rfl
  · exact node_notMem_left hd hx
  · exact node_notMem_right hd hx

/-- A node is the root or has a parent. -/
theorem exists_parent {t x : RowTree R} (hx : x ∈ t.nodes) :
    x = t ∨ ∃ x' ∈ t.nodes, x'.IsParent x := by
  induction t with
  | leaf k =>
    rw [nodes, Finset.mem_singleton] at hx
    exact .inl hx
  | node a b iha ihb =>
    simp only [nodes, Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with rfl | hx | hx
    · exact .inl rfl
    · rcases iha hx with rfl | ⟨x', hx', hp⟩
      · exact .inr ⟨_, .inl rfl, _, _, rfl, .inl rfl⟩
      · exact .inr ⟨x', .inr (.inl hx'), hp⟩
    · rcases ihb hx with rfl | ⟨x', hx', hp⟩
      · exact .inr ⟨_, .inl rfl, _, _, rfl, .inr rfl⟩
      · exact .inr ⟨x', .inr (.inr hx'), hp⟩

/-- A node has at most one parent, because the leaves are distinct. -/
theorem parent_unique {t x y z : RowTree R} (h : (leaves t).Nodup) (hy : y ∈ t.nodes)
    (hz : z ∈ t.nodes) (hyx : y.IsParent x) (hzx : z.IsParent x) : y = z := by
  induction t with
  | leaf k =>
    rw [nodes, Finset.mem_singleton] at hy hz
    rw [hy, hz]
  | node a b iha ihb =>
    have hd := rows_disjoint h
    -- A child of the root is not a child of a node below the root.
    have key : ∀ z ∈ a.nodes ∪ b.nodes, z.IsParent x → ¬(node a b).IsParent x := by
      rintro z hz hzx ⟨a', b', he, hx⟩
      cases he
      rcases Finset.mem_union.1 hz with h1 | h1 <;> rcases hx with rfl | rfl
      · exact not_parent_root (nodup_left h) h1 hzx
      · exact nodes_disjoint hd (child_mem h1 hzx) (self_mem_nodes _)
      · exact nodes_disjoint hd (self_mem_nodes _) (child_mem h1 hzx)
      · exact not_parent_root (nodup_right h) h1 hzx
    rw [nodes, Finset.mem_insert] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · rfl
    · exact absurd hyx (key z hz hzx)
    · exact absurd hzx (key y hy hyx)
    · rcases Finset.mem_union.1 hy with hy | hy <;> rcases Finset.mem_union.1 hz with hz | hz
      · exact iha (nodup_left h) hy hz
      · exact absurd (child_mem hz hzx) (nodes_disjoint hd (child_mem hy hyx))
      · exact absurd (child_mem hy hyx) (nodes_disjoint hd (child_mem hz hzx))
      · exact ihb (nodup_right h) hy hz

theorem leaf_mem_nodes {t : RowTree R} {i : R} : leaf i ∈ t.nodes ↔ i ∈ t.rows := by
  induction t with
  | leaf k => simp [nodes, rows]
  | node a b iha ihb => simp [nodes, rows, iha, ihb]

/-- A binary tree has fewer than twice as many nodes as leaves. -/
theorem card_nodes (t : RowTree R) : t.nodes.card + 1 ≤ 2 * Multiset.card (leaves t) := by
  induction t with
  | leaf k => simp [nodes, leaves]
  | node a b iha ihb =>
    have h1 := Finset.card_insert_le (node a b) (a.nodes ∪ b.nodes)
    have h2 := Finset.card_union_le a.nodes b.nodes
    simp only [nodes, leaves, Multiset.card_add]
    omega

/-! ## Masses -/

theorem mass_nonneg (v : R → ℝ) (t : RowTree R) : 0 ≤ t.mass v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_mono (v : R → ℝ) {x y : RowTree R} (h : x.rows ⊆ y.rows) : x.mass v ≤ y.mass v :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem sq_le_mass (v : R → ℝ) {x : RowTree R} {i : R} (h : i ∈ x.rows) : v i ^ 2 ≤ x.mass v :=
  Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) h

theorem mass_node (v : R → ℝ) {a b : RowTree R} (h : Disjoint a.rows b.rows) :
    (node a b).mass v = a.mass v + b.mass v :=
  Finset.sum_union h

theorem child_rows {x c : RowTree R} (h : x.IsParent c) : c.rows ⊆ x.rows := by
  obtain ⟨a, b, rfl, rfl | rfl⟩ := h
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

/-- At every node of the tree, the children of each child weigh at most as much as the other child. -/
def Huff (v : R → ℝ) : RowTree R → Prop
  | leaf _ => True
  | node a b => Huff v a ∧ Huff v b ∧ (∀ c, a.IsParent c → c.mass v ≤ b.mass v) ∧
      ∀ c, b.IsParent c → c.mass v ≤ a.mass v

/-- What stays true while the tree of a column is built: the leaves are the nonzero entries, and a
child of a node without a parent weighs at most as much as every node without a parent. -/
structure Inv [Fintype R] (v : R → ℝ) (s : Multiset (RowTree R)) : Prop where
  leaves_eq : (s.map leaves).sum = (Finset.univ.filter fun i => v i ≠ 0).val
  huff : ∀ t ∈ s, Huff v t
  child : ∀ t ∈ s, ∀ c, t.IsParent c → ∀ t' ∈ s, c.mass v ≤ t'.mass v

omit [DecidableEq R] in
theorem not_leaf_parent {i : R} {c : RowTree R} : ¬(leaf i).IsParent c := by
  rintro ⟨a, b, h, -⟩
  cases h

variable [Fintype R]

theorem inv_start (v : R → ℝ) :
    Inv v ((Finset.univ.filter fun i => v i ≠ 0).val.map leaf) where
  leaves_eq := by
    rw [Multiset.map_map]
    exact Multiset.sum_map_singleton _
  huff := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
    trivial
  child := by
    intro t ht c hc
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
    exact absurd hc not_leaf_parent

theorem inv_step {v : R → ℝ} {s s' : Multiset (RowTree R)} (h : Inv v s) (hs : MergeStep v s s') :
    Inv v s' := by
  obtain ⟨a, b, rest, rfl, rfl, hmin⟩ := hs
  have ha : a ∈ a ::ₘ b ::ₘ rest := Multiset.mem_cons_self _ _
  have hb : b ∈ a ::ₘ b ::ₘ rest := Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have hr : ∀ t ∈ rest, t ∈ a ::ₘ b ::ₘ rest := fun t ht =>
    Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht)
  have hna : a.mass v ≤ (node a b).mass v := mass_mono v Finset.subset_union_left
  have hnb : b.mass v ≤ (node a b).mass v := mass_mono v Finset.subset_union_right
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.leaves_eq]
    simp only [Multiset.map_cons, Multiset.sum_cons, leaves, add_assoc]
  · intro t ht
    rcases Multiset.mem_cons.1 ht with rfl | ht
    · exact ⟨h.huff a ha, h.huff b hb, fun c hc => h.child a ha c hc b hb,
        fun c hc => h.child b hb c hc a ha⟩
    · exact h.huff t (hr t ht)
  · intro t ht c hc t' ht'
    rcases Multiset.mem_cons.1 ht with rfl | ht <;> rcases Multiset.mem_cons.1 ht' with rfl | h1
    · exact mass_mono v (child_rows hc)
    · obtain ⟨a', b', he, hc⟩ := hc
      cases he
      rcases hc with rfl | rfl
      · exact (hmin t' h1).1
      · exact (hmin t' h1).2
    · exact (h.child t (hr t ht) c hc a ha).trans hna
    · exact h.child t (hr t ht) c hc t' (hr t' h1)

theorem inv_tree {v : R → ℝ} {T : RowTree R} (hT : IsColumnTree v T) : Inv v {T} := by
  unfold IsColumnTree at hT
  generalize ({T} : Multiset (RowTree R)) = s at hT
  induction hT with
  | refl => exact inv_start v
  | tail _ hs ih => exact inv_step ih hs

theorem tree_leaves {v : R → ℝ} {T : RowTree R} (hT : IsColumnTree v T) :
    leaves T = (Finset.univ.filter fun i => v i ≠ 0).val := by
  simpa using (inv_tree hT).leaves_eq

theorem tree_nodup {v : R → ℝ} {T : RowTree R} (hT : IsColumnTree v T) : (leaves T).Nodup := by
  rw [tree_leaves hT]
  exact Finset.nodup _

theorem tree_rows {v : R → ℝ} {T : RowTree R} (hT : IsColumnTree v T) {i : R} :
    i ∈ T.rows ↔ v i ≠ 0 := by
  rw [mem_rows, tree_leaves hT, Finset.mem_val, Finset.mem_filter]
  simp

theorem tree_huff {v : R → ℝ} {T : RowTree R} (hT : IsColumnTree v T) : Huff v T :=
  (inv_tree hT).huff T (Multiset.mem_singleton_self T)

/-! ## The path from a leaf to the root -/

omit [Fintype R]

/-- The number of steps from the leaf of row `i` up to the root. -/
def steps (i : R) : RowTree R → ℕ
  | leaf _ => 0
  | node a b => if i ∈ a.rows then steps i a + 1 else steps i b + 1

/-- The ancestor that is `a` steps above the leaf of `i` has mass at least `2^⌊a/2⌋ v_i²`. The parent
of the parent of a node has at least twice its mass, by `Huff`. -/
theorem mass_ge (v : R → ℝ) (i : R) : ∀ t : RowTree R, (leaves t).Nodup → Huff v t → i ∈ t.rows →
    2 ^ (steps i t / 2) * v i ^ 2 ≤ t.mass v := by
  -- One step above a child that is itself a node.
  have two : ∀ (c : RowTree R) (n : ℕ) (m m' : ℝ), 2 ^ (n / 2) * v i ^ 2 ≤ c.mass v →
      c.mass v ≤ m → c.mass v ≤ m' → 2 ^ ((n + 1 + 1) / 2) * v i ^ 2 ≤ m + m' := by
    intro c n m m' h1 h2 h3
    have : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
    rw [this, pow_succ]
    linarith
  have side : ∀ a b : RowTree R, Huff v a → (leaves a).Nodup → i ∈ a.rows →
      (∀ c, a.IsParent c → c.mass v ≤ b.mass v) →
      (∀ c, a.IsParent c → i ∈ c.rows → 2 ^ (steps i c / 2) * v i ^ 2 ≤ c.mass v) →
      2 ^ ((steps i a + 1) / 2) * v i ^ 2 ≤ a.mass v + b.mass v := by
    intro a b _ hd hi hab ih
    cases a with
    | leaf k =>
      have h1 := sq_le_mass v hi
      have h2 := mass_nonneg v b
      simp only [steps]
      norm_num
      linarith
    | node c d =>
      by_cases hc : i ∈ c.rows
      · have hp : (node c d).IsParent c := ⟨c, d, rfl, .inl rfl⟩
        rw [steps, ite_eq_left hc]
        exact two c _ _ _ (ih c hp hc) (mass_mono v (child_rows hp)) (hab c hp)
      · have hp : (node c d).IsParent d := ⟨c, d, rfl, .inr rfl⟩
        have hd : i ∈ d.rows := (Finset.mem_union.1 hi).resolve_left hc
        rw [steps, ite_eq_right hc]
        exact two d _ _ _ (ih d hp hd) (mass_mono v (child_rows hp)) (hab d hp)
  -- Induction over the tree, for the tree and its children at once.
  have main : ∀ t : RowTree R, (leaves t).Nodup → Huff v t →
      (i ∈ t.rows → 2 ^ (steps i t / 2) * v i ^ 2 ≤ t.mass v) ∧
      ∀ c, t.IsParent c → i ∈ c.rows → 2 ^ (steps i c / 2) * v i ^ 2 ≤ c.mass v := by
    intro t
    induction t with
    | leaf k =>
      intro _ _
      refine ⟨fun hi => ?_, fun c hc => absurd hc not_leaf_parent⟩
      simpa [steps] using sq_le_mass v hi
    | node a b iha ihb =>
      intro hd hh
      obtain ⟨ha, hb, hab, hba⟩ := hh
      have iha := iha (nodup_left hd) ha
      have ihb := ihb (nodup_right hd) hb
      constructor
      · intro hi
        rw [mass_node v (rows_disjoint hd)]
        by_cases hia : i ∈ a.rows
        · rw [steps, ite_eq_left hia]
          exact side a b ha (nodup_left hd) hia hab iha.2
        · have hib : i ∈ b.rows := (Finset.mem_union.1 hi).resolve_left hia
          rw [steps, ite_eq_right hia, add_comm (a.mass v)]
          exact side b a hb (nodup_right hd) hib hba ihb.2
      · rintro c ⟨a', b', he, hc⟩ hi
        cases he
        rcases hc with rfl | rfl
        · exact iha.1 hi
        · exact ihb.1 hi
  exact fun t h1 h2 => (main t h1 h2).1

/-- `p_x` for the column `v`. -/
noncomputable def pOf (v : R → ℝ) (x : RowTree R) : ℝ :=
  up √(x.mass v)

theorem pOf_pos {v : R → ℝ} {x : RowTree R} (h : ∀ i ∈ x.rows, v i ≠ 0) : 0 < pOf v x := by
  obtain ⟨i, hi⟩ := rows_nonempty x
  have h1 : 0 < v i ^ 2 := by have := h i hi; positivity
  exact up_pos (Real.sqrt_pos.2 (h1.trans_le (sq_le_mass v hi)))

theorem pOf_mono (v : R → ℝ) {x y : RowTree R} (h : x.rows ⊆ y.rows) : pOf v x ≤ pOf v y :=
  up_mono (Real.sqrt_le_sqrt (mass_mono v h))

/-- The ancestor of the leaf of `i` that is `a` steps above it has `|v_i| / p ≤ 2^(-⌊a/2⌋/2)`. -/
theorem ratio_le {v : R → ℝ} {i : R} {t : RowTree R} (hd : (leaves t).Nodup) (hh : Huff v t)
    (hi : i ∈ t.rows) (h0 : ∀ i ∈ t.rows, v i ≠ 0) :
    |v i| / pOf v t ≤ √(1 / 2) ^ (steps i t / 2) := by
  have h1 := mass_ge v i t hd hh hi
  rw [div_le_iff₀ (pOf_pos h0)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_up _) (by positivity))
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mass_nonneg v t), ← pow_mul, mul_comm _ 2, pow_mul,
    Real.sq_sqrt (by norm_num)]
  calc v i ^ 2 = (1 / 2) ^ (steps i t / 2) * (2 ^ (steps i t / 2) * v i ^ 2) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The sum over the ancestors of the leaf of `i` is at most the sum over the steps. -/
theorem path_sum_le {v : R → ℝ} {i : R} : ∀ {t : RowTree R}, (leaves t).Nodup → Huff v t →
    i ∈ t.rows → (∀ i ∈ t.rows, v i ≠ 0) →
    ∑ x ∈ t.nodes with i ∈ x.rows, |v i| / pOf v x ≤
      ∑ a ∈ Finset.range (steps i t + 1), √(1 / 2) ^ (a / 2) := by
  intro t
  induction t with
  | leaf k =>
    intro hd hh hi h0
    have h := ratio_le hd hh hi h0
    rw [nodes, Finset.filter_singleton, ite_eq_left hi, Finset.sum_singleton]
    simpa [steps] using h
  | node a b iha ihb =>
    intro hd hh hi h0
    have h := ratio_le hd hh hi h0
    have hdis := rows_disjoint hd
    have h0a : ∀ i ∈ a.rows, v i ≠ 0 := fun i h => h0 i (Finset.mem_union_left _ h)
    have h0b : ∀ i ∈ b.rows, v i ≠ 0 := fun i h => h0 i (Finset.mem_union_right _ h)
    rw [nodes, Finset.filter_insert, ite_eq_left hi, Finset.filter_union]
    by_cases hia : i ∈ a.rows
    · have hb : b.nodes.filter (fun x => i ∈ x.rows) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun x hx hix =>
          Finset.disjoint_left.1 hdis hia (rows_subset hx hix)
      have hs : steps i (node a b) = steps i a + 1 := by rw [steps, ite_eq_left hia]
      rw [hb, Finset.union_empty, Finset.sum_insert fun hm =>
        node_notMem_left hdis (Finset.mem_filter.1 hm).1, hs, Finset.sum_range_succ, add_comm]
      rw [hs] at h
      exact add_le_add (iha (nodup_left hd) hh.1 hia h0a) h
    · have hib : i ∈ b.rows := (Finset.mem_union.1 hi).resolve_left hia
      have ha : a.nodes.filter (fun x => i ∈ x.rows) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun x hx hix => hia (rows_subset hx hix)
      have hs : steps i (node a b) = steps i b + 1 := by rw [steps, ite_eq_right hia]
      rw [ha, Finset.empty_union, Finset.sum_insert fun hm =>
        node_notMem_right hdis (Finset.mem_filter.1 hm).1, hs, Finset.sum_range_succ, add_comm]
      rw [hs] at h
      exact add_le_add (ihb (nodup_right hd) hh.2.1 hib h0b) h

/-- Every value of `⌊a/2⌋` occurs at most twice, so the sum over the steps is below
`2 / (1 - 2^(-1/2)) < 7`. -/
theorem half_sum_lt (n : ℕ) : ∑ a ∈ Finset.range n, √(1 / 2 : ℝ) ^ (a / 2) < 7 := by
  set r : ℝ := √(1 / 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 5 / 7 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hdouble : ∀ m : ℕ, ∑ a ∈ Finset.range (2 * m), r ^ (a / 2) =
      2 * ∑ q ∈ Finset.range m, r ^ q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e1 : 2 * m / 2 = m := by omega
      have e2 : (2 * m + 1) / 2 = m := by omega
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, e1, e2]
      ring
  have hgeom : (∑ q ∈ Finset.range n, r ^ q) * (1 - r) = 1 - r ^ n := geom_sum_mul_neg r n
  have hle : ∑ a ∈ Finset.range n, r ^ (a / 2) ≤ ∑ a ∈ Finset.range (2 * n), r ^ (a / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => pow_nonneg hr0 _
  rw [hdouble] at hle
  refine hle.trans_lt ?_
  have h1 : (∑ q ∈ Finset.range n, r ^ q) * (1 - r) ≤ 1 := by
    rw [hgeom]
    linarith [pow_nonneg hr0 n]
  have h2 : ∑ q ∈ Finset.range n, r ^ q ≤ 1 / (1 - r) := (le_div_iff₀ (by linarith)).2 h1
  have h3 : 1 / (1 - r) < 7 / 2 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  linarith

/-- Part (c) for one tree: `p_x ≤ 4 ∑_i v_i² / p_x`, and the sums are exchanged. -/
theorem sum_pOf_le {v : R → ℝ} {t : RowTree R} (h0 : ∀ i ∈ t.rows, v i ≠ 0)
    (hb : ∀ i ∈ t.rows, ∑ x ∈ t.nodes with i ∈ x.rows, |v i| / pOf v x ≤ 7) :
    ∑ x ∈ t.nodes, pOf v x ≤ 28 * ∑ i ∈ t.rows, |v i| := by
  have h1 : ∀ x ∈ t.nodes, pOf v x ≤ ∑ i ∈ t.rows,
      if i ∈ x.rows then 4 * |v i| * (|v i| / pOf v x) else 0 := by
    intro x hx
    have hs := rows_subset hx
    have hp : 0 < pOf v x := pOf_pos fun i hi => h0 i (hs hi)
    have h2 : pOf v x ≤ 2 * √(x.mass v) := up_le_two_mul (Real.sqrt_nonneg _)
    have h3 : pOf v x ^ 2 ≤ 4 * x.mass v := by
      calc pOf v x ^ 2 ≤ (2 * √(x.mass v)) ^ 2 := pow_le_pow_left₀ hp.le h2 2
        _ = 4 * x.mass v := by rw [mul_pow, Real.sq_sqrt (mass_nonneg v x)]; norm_num
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs]
    have h4 : ∑ i ∈ x.rows, 4 * |v i| * (|v i| / pOf v x) = 4 * x.mass v / pOf v x := by
      rw [RowTree.mass, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sq_abs (v i)]
      ring
    rw [h4, le_div_iff₀ hp, ← sq]
    exact h3
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (hb i hi) (by positivity : 0 ≤ 4 * |v i|)
  linarith

end Lemma6_3

end MinCostFlowRandomizedNearLinear
