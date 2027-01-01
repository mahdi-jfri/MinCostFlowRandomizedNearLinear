module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeNodes

/-!
# Helpers for Lemma 8.29: the output is the cut tree

The list `outputL` stores the tree `ℱ_i` after suppression.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

section Output

variable (c : Ctx) (hc : c.Ok) (P : ℕ → Setoid (Fin c.n)) (i : ℕ)

include hc in
/-- The numbers of all groups. -/
theorem mem_flatten (k : ℕ) : k ∈ (levels c ((seq P i).map labels) i).2.flatten ↔
    ∃ j v, 1 ≤ j ∧ j ≤ i ∧ k = keyAt c P i j v := by
  rw [levels_eq c hc P i i le_rfl, List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hk⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
    have hs := List.mem_range.mp hs
    obtain ⟨v, hv, h⟩ := List.getElem_of_mem hk
    have hv' : v < c.n := by simpa [groupKeys] using hv
    refine ⟨i - s, ⟨v, hv'⟩, by omega, by omega, ?_⟩
    rw [← groupKeys_eq, ← h]
    simp [List.getD_eq_getElem?_getD, hv]
  · rintro ⟨j, v, h1, h2, rfl⟩
    refine ⟨_, List.mem_map.mpr ⟨i - j, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [show i - (i - j) = j by omega, ← groupKeys_eq]
    have hv : (v : ℕ) < (groupKeys c (counts c.n (labels (meet c P i j))) (labels (meet c P i j))).length := by
      simp [groupKeys]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
    exact List.getElem_mem hv

/-- What the search for the next larger number returns: the value of the last list with a larger number. -/
theorem above_spec (G : ℕ → List ℕ) (k a t : ℕ) :
    (above ((List.range t).map G) k a = 0 ∧ ∀ s < t, ¬k < (G s).getD a 0) ∨
      ∃ s < t, above ((List.range t).map G) k a = (G s).getD a 0 ∧ k < (G s).getD a 0 ∧
        ∀ s' < t, s < s' → ¬k < (G s').getD a 0 := by
  induction t with
  | zero => exact .inl ⟨rfl, fun s hs => by omega⟩
  | succ t ih =>
    have h : above ((List.range (t + 1)).map G) k a =
        if decide (k < (G t).getD a 0) then (G t).getD a 0 else above ((List.range t).map G) k a := by
      unfold above
      rw [List.range_succ, List.map_append, List.foldl_append]
      rfl
    rw [h]
    by_cases hk : k < (G t).getD a 0
    · rw [ite_eq_left (by simpa using hk)]
      exact .inr ⟨t, by omega, rfl, hk, fun s' h1 h2 => by omega⟩
    · rw [ite_eq_right (by simpa using hk)]
      rcases ih with ⟨h1, h2⟩ | ⟨s, h1, h2, h3, h4⟩
      · refine .inl ⟨h1, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h' | rfl
        · exact h2 s h'
        · exact hk
      · refine .inr ⟨s, by omega, h2, h3, fun s' hs hs' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h' | rfl
        · exact h4 s' h' hs'
        · exact hk

include hc in
/-- A larger number belongs to a larger group. -/
theorem ssubset_of_keyAt {j j' : ℕ} {a : Fin c.n} (h : keyAt c P i j a < keyAt c P i j' a) :
    group P i j a ⊂ group P i j' a := by
  have hne : group P i j a ≠ group P i j' a := fun h' => by
    rw [keyAt_congr c P i h'] at h
    exact lt_irrefl _ h
  rcases Nat.le_total j j' with hj | hj
  · exact (Lemma8_23.group_mono P i hj a).ssubset_of_ne hne
  · have := keyAt_lt c hc P i ((Lemma8_23.group_mono P i hj a).ssubset_of_ne hne.symm)
    omega

include hc in
/-- The leaves come first, in the order of the vertices. -/
theorem idxOf_leaf (hbot : P 1 = ⊥) (hi : 1 ≤ i) {S : List ℕ} (hS : S.Pairwise (· < ·))
    (hmem : ∀ k, k ∈ S ↔ ∃ j v, 1 ≤ j ∧ j ≤ i ∧ k = keyAt c P i j v) (v : Fin c.n) :
    keyAt c P i 1 v = 2 ^ c.κ + v ∧ S.idxOf (keyAt c P i 1 v) = v := by
  have h1 : ∀ v : Fin c.n, keyAt c P i 1 v = 2 ^ c.κ + v := fun v => by
    obtain ⟨a, h2, h3⟩ := exists_least c P i 1 v
    rw [Lemma8_23.group_one P i hbot hi, Finset.mem_singleton] at h3
    rw [keyAt, h2, h3, Lemma8_23.group_one P i hbot hi, Finset.card_singleton, Nat.one_mul]
  refine ⟨h1 v, ?_⟩
  have hn := n_lt c hc
  have hS' : S = ((List.range c.n).map fun u => 2 ^ c.κ + u) ++
      S.filter fun k => decide (2 ^ c.κ + c.n ≤ k) := by
    refine hS.eq_of_mem_iff ?_ fun k => ?_
    · refine List.pairwise_append.mpr ⟨?_, hS.filter _, ?_⟩
      · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
      · intro x hx y hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        have h2 := List.mem_range.mp hu
        have h3 : 2 ^ c.κ + c.n ≤ y := by simpa using (List.mem_filter.mp hy).2
        omega
    · rw [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hk
        obtain ⟨j, u, h2, h3, rfl⟩ := (hmem k).mp hk
        obtain ⟨a, h4, h5⟩ := exists_least c P i j u
        by_cases hcard : (group P i j u).card = 1
        · refine .inl ⟨a, List.mem_range.mpr a.2, ?_⟩
          rw [keyAt, hcard, h4, Nat.one_mul]
        · refine .inr ⟨hk, ?_⟩
          have h6 : 0 < (group P i j u).card := Finset.card_pos.mpr ⟨a, h5⟩
          have h7 := Nat.mul_le_mul_right (2 ^ c.κ) (show 2 ≤ (group P i j u).card by omega)
          unfold keyAt
          omega
      · rintro (⟨u, hu, rfl⟩ | ⟨hk, -⟩)
        · exact (hmem _).mpr ⟨1, ⟨u, List.mem_range.mp hu⟩, le_rfl, hi, (h1 ⟨u, List.mem_range.mp hu⟩).symm⟩
        · exact hk
  have hnodup : S.Nodup := hS.imp fun h => h.ne
  have hv : (v : ℕ) < S.length := by
    rw [hS']
    simp only [List.length_append, List.length_map, List.length_range]
    exact Nat.lt_add_right _ v.2
  have hget : S[(v : ℕ)] = keyAt c P i 1 v := by
    rw [h1]
    have h2 : S[(v : ℕ)]? = some (2 ^ c.κ + (v : ℕ)) := by
      rw [hS', List.getElem?_append_left (by simp)]
      simp
    rw [List.getElem?_eq_getElem hv] at h2
    exact Option.some.inj h2
  rw [← hget]
  exact hnodup.idxOf_getElem _ hv

end Output

/-- The list `out` stores the tree `T`: node `x` has the number `num x`, the leaf of `v` has the number `v`, and
the entry of a node is the number of its parent. -/
def StoresL {n : ℕ} (T : CutTree (Fin n)) (out : List (Option ℕ)) : Prop :=
  ∃ num : T.Node ≃ Fin out.length, (∀ v, (num (T.leaf v) : ℕ) = v) ∧
    ∀ x, out[num x] = (T.parent x).map fun x' => (num x' : ℕ)

/-- **The output.** The list stores the tree `T`, which is `ℱ_i` after suppression: the nodes have numbers, the
leaf of `v` has the number `v`, and entry `x` is the number of the parent of node `x`. -/
theorem outputL_stores (c : Ctx) (hc : c.Ok) (P : ℕ → Setoid (Fin c.n)) (i : ℕ) (hbot : P 1 = ⊥) (hi : 1 ≤ i)
    {T : CutTree (Fin c.n)} (hT : Lemma8_23.IsSuppressed P i T) :
    StoresL T (outputL c ((seq P i).map labels)) := by
  have hlen : ((seq P i).map labels).length = i := by rw [List.length_map, length_seq]
  obtain ⟨S, hSdef⟩ : ∃ S, S = sorted (levels c ((seq P i).map labels) i).2.flatten := ⟨_, rfl⟩
  have hS : S.Pairwise (· < ·) := hSdef ▸ sorted_pairwise _
  have hmem : ∀ k, k ∈ S ↔ ∃ j v, 1 ≤ j ∧ j ≤ i ∧ k = keyAt c P i j v := fun k => by
    rw [hSdef, mem_sorted, mem_flatten c hc P i]
  have hnodup : S.Nodup := hS.imp fun h => h.ne
  obtain ⟨p, hp⟩ : ∃ p, p = parents c (levels c ((seq P i).map labels) i).2 S := ⟨_, rfl⟩
  have hout : outputL c ((seq P i).map labels) = treeOf S p := by
    rw [outputL, hlen, hp, hSdef]
  have hlen' : (treeOf S p).length = S.length := by simp [treeOf]
  rw [hout]
  -- The number of the leaf set of a node.
  choose jx vx hj1 hj2 hx using hT.leaves_eq
  let K : T.Node → ℕ := fun x => keyAt c P i (jx x) (vx x)
  have hK : ∀ x j v, T.leaves x = group P i j v → K x = keyAt c P i j v := fun x j v h =>
    keyAt_congr c P i ((hx x).symm.trans h)
  have hKS : ∀ x, K x ∈ S := fun x => (hmem _).mpr ⟨jx x, vx x, hj1 x, hj2 x, rfl⟩
  have hidx : ∀ x, S.idxOf (K x) < (treeOf S p).length := fun x => by
    rw [hlen']
    exact List.idxOf_lt_length_iff.mpr (hKS x)
  have hbij : Function.Bijective fun x => (⟨S.idxOf (K x), hidx x⟩ : Fin (treeOf S p).length) := by
    constructor
    · intro x y h
      have h1 : S.idxOf (K x) = S.idxOf (K y) := congrArg Fin.val h
      have h2 : K x = K y := (List.idxOf_inj (hKS x)).mp h1
      refine Lemma8_23.leaves_injective hT ?_
      rw [hx x, hx y]
      exact group_eq_of_keyAt c hc P i h2
    · intro t
      have ht : (t : ℕ) < S.length := hlen' ▸ t.2
      obtain ⟨j, v, h1, h2, h3⟩ := (hmem _).mp (List.getElem_mem ht)
      obtain ⟨x, h4, -⟩ := hT.unique j v h1 h2
      refine ⟨x, Fin.ext ?_⟩
      change S.idxOf (K x) = t
      rw [hK x j v h4, ← h3]
      exact hnodup.idxOf_getElem _ ht
  refine ⟨Equiv.ofBijective _ hbij, fun v => ?_, fun x => ?_⟩
  · change S.idxOf (K (T.leaf v)) = v
    have h1 : T.leaves (T.leaf v) = group P i 1 v := by
      rw [Lemma8_23.leaves_leaf, Lemma8_23.group_one P i hbot hi]
    rw [hK _ _ _ h1]
    exact (idxOf_leaf c hc P i hbot hi hS hmem v).2
  · -- The entry of node `x`.
    obtain ⟨a, ha, hax⟩ := exists_least c P i (jx x) (vx x)
    have hgx : group P i (jx x) a = T.leaves x := by
      rw [hx x]
      exact Lemma8_23.group_eq_of_mem P i hax
    have hax : a ∈ T.leaves x := by rw [hx x]; exact hax
    have hKa : K x = keyAt c P i (jx x) a := hK x _ _ hgx.symm
    let G : ℕ → List ℕ := fun s =>
      groupKeys c (counts c.n (labels (meet c P i (i - s)))) (labels (meet c P i (i - s)))
    have hG : ∀ s, (G s).getD a 0 = keyAt c P i (i - s) a := fun s => groupKeys_eq c P i (i - s) a
    obtain ⟨q, hq⟩ : ∃ q, q = above ((List.range i).map G) (K x) a := ⟨_, rfl⟩
    have hpget : p.getD (S.idxOf (K x)) 0 = q := by
      have h1 : S.idxOf (K x) < S.length := hlen' ▸ hidx x
      rw [hp, parents, levels_eq c hc P i i le_rfl, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem h1, List.getElem_idxOf h1, Option.map_some, Option.getD_some, hq]
      congr 1
      rw [← ha]
      exact key_mod c P i hc _ _
    have hentry : (treeOf S p)[S.idxOf (K x)]'(hidx x) = if q = 0 then none else some (S.idxOf q) := by
      have h1 : S.idxOf (K x) < p.length := by
        rw [hp, parents, List.length_map]
        exact hlen' ▸ hidx x
      have h2 : (p.map fun k => S.idxOf k).getD (S.idxOf (K x)) 0 = S.idxOf q := by
        rw [← hpget]
        simp [List.getD_eq_getElem?_getD, h1]
      simp only [treeOf, List.getElem_map, List.getElem_range, hpget, h2, decide_eq_true_eq]
    change (treeOf S p)[S.idxOf (K x)]'(hidx x) = (T.parent x).map fun x' => S.idxOf (K x')
    rw [hentry]
    have hspec := above_spec G (K x) a i
    rw [← hq] at hspec
    simp only [hG] at hspec
    rcases hpar : T.parent x with _ | y
    · -- The root contains all vertices, so no group is larger.
      have hroot : ∀ u, u ∈ T.leaves x := fun u => by
        rw [Lemma8_23.mem_leaves, (T.parent_none x).mp hpar]
        exact T.below_root _
      rcases hspec with ⟨h1, -⟩ | ⟨s, -, -, h1, -⟩
      · rw [ite_eq_left h1]
        rfl
      · rw [hKa] at h1
        have h2 := ssubset_of_keyAt c hc P i h1
        rw [hgx] at h2
        exact absurd (fun u _ => hroot u) h2.2
    · have hsub := Lemma8_23.leaves_mono T (Lemma8_23.isAbove_parent T hpar)
      have hne : T.leaves x ≠ T.leaves y := fun h => Lemma8_23.parent_ne_self T
        (hpar.trans (congrArg some (Lemma8_23.leaves_injective hT h).symm))
      have hgy : group P i (jx y) a = T.leaves y := by
        have := hsub hax
        rw [hx y] at this ⊢
        exact Lemma8_23.group_eq_of_mem P i this
      have hKy : K y = keyAt c P i (jx y) a := hK y _ _ hgy.symm
      have hlt : K x < keyAt c P i (jx y) a := by
        rw [hKa]
        refine keyAt_lt c hc P i ?_
        rw [hgx, hgy]
        exact hsub.ssubset_of_ne hne
      have hjy : i - (i - jx y) = jx y := by have := hj2 y; omega
      have h1y := hj1 y
      rcases hspec with ⟨-, h1⟩ | ⟨s, hs, h1, h2, h3⟩
      · have := h1 (i - jx y) (by omega)
        rw [hjy] at this
        exact absurd hlt this
      · -- The group that was found lies between `x` and its parent, so it is the parent.
        have hle : i - s ≤ jx y := by
          by_contra h
          have := h3 (i - jx y) (by omega) (by omega)
          rw [hjy] at this
          exact this hlt
        obtain ⟨z, hz, -⟩ := hT.unique (i - s) a (by omega) (by omega)
        have hzy : T.leaves z ⊆ T.leaves y := by
          rw [hz, ← hgy]
          exact Lemma8_23.group_mono P i hle a
        have hxz : T.leaves x ⊂ T.leaves z := by
          rw [hKa] at h2
          rw [hz, ← hgx]
          exact ssubset_of_keyAt c hc P i h2
        have hyz : T.leaves y ⊆ T.leaves z := by
          rcases Lemma8_23.isAbove_total T ((Lemma8_23.mem_leaves T).mp hax)
            ((Lemma8_23.mem_leaves T).mp (hxz.1 hax)) with h | h
          · rcases Lemma8_23.eq_or_isAbove_parent T hpar h with rfl | h
            · exact absurd hxz (ssubset_irrefl _)
            · exact Lemma8_23.leaves_mono T h
          · exact absurd (Lemma8_23.leaves_mono T h) hxz.2
        have hqy : q = K y := by
          rw [h1]
          exact (hK y _ _ ((hyz.antisymm hzy).trans hz)).symm
        rw [ite_eq_right (by rw [h1]; omega), hqy]
        rfl

end TreeProgram

end MinCostFlowRandomizedNearLinear
