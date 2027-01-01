module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_23
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeChoices
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeSort

/-!
# Helpers for Lemma 8.29: the nodes of the cut tree

A group is given by its size and its least vertex, in one number: the size times `2^κ` plus the least vertex. All
groups are sorted by these numbers, without repetitions, and this order gives the numbers of the nodes. The
leaves come first, in the order of the vertices. The parent of a group is the next larger group that contains its
least vertex. This is `ℱ_i` after suppression, since only one node remains for every leaf set.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## The program on lists -/

/-- The label of every vertex counts the vertices with this label. -/
def counts (n : ℕ) (cur : List ℕ) : List ℕ :=
  (List.range n).map fun a => weightAt (cur.map fun k => (k, 1)) a

/-- The numbers of the groups that contain the vertices. -/
def groupKeys (c : Ctx) (cnt cur : List ℕ) : List ℕ :=
  (List.range c.n).map fun v => cnt.getD (cur.getD v 0) 0 * 2 ^ c.κ + cur.getD v 0

/-- The groups of the next lower level. -/
def refine (c : Ctx) (lab cur : List ℕ) : List ℕ :=
  canon ((List.range c.n).map fun v => lab.getD v 0 * 2 ^ c.κ + cur.getD v 0)

/-- One pass goes to the next lower level and stores the numbers of its groups. -/
def levelStep (c : Ctx) (pl : List (List ℕ)) (s : List ℕ × List (List ℕ)) (t : ℕ) :
    List ℕ × List (List ℕ) :=
  (refine c (pl.getD (pl.length - 1 - t) []) s.1, s.2 ++ [groupKeys c
    (counts c.n (refine c (pl.getD (pl.length - 1 - t) []) s.1)) (refine c (pl.getD (pl.length - 1 - t) []) s.1)])

/-- The numbers of the groups at the `t` highest levels. -/
def levels (c : Ctx) (pl : List (List ℕ)) (t : ℕ) : List ℕ × List (List ℕ) :=
  (List.range t).foldl (levelStep c pl) ((List.range c.n).map fun _ => 0, [])

/-- The number of the next larger group that contains `a`, or `0` if there is none. -/
def above (acc : List (List ℕ)) (k a : ℕ) : ℕ :=
  acc.foldl (fun r l => if decide (k < l.getD a 0) then l.getD a 0 else r) 0

/-- The numbers of the parents. -/
def parents (c : Ctx) (acc : List (List ℕ)) (S : List ℕ) : List ℕ :=
  S.map fun k => above acc k (k - k / 2 ^ c.κ * 2 ^ c.κ)

/-- The tree, from the sorted numbers `S` of the nodes and the numbers `p` of the parents. -/
def treeOf (S p : List ℕ) : List (Option ℕ) :=
  (List.range S.length).map fun t =>
    if decide (p.getD t 0 = 0) then none else some ((p.map fun k => S.idxOf k).getD t 0)

/-- The output of Algorithm 6. -/
def outputL (c : Ctx) (pl : List (List ℕ)) : List (Option ℕ) :=
  treeOf (sorted (levels c pl pl.length).2.flatten)
    (parents c (levels c pl pl.length).2 (sorted (levels c pl pl.length).2.flatten))

/-! ## The numbers of the groups -/

section Groups

variable (c : Ctx) (hc : c.Ok) (P : ℕ → Setoid (Fin c.n)) (i : ℕ)

/-- The partition into the groups at level `j`. -/
def meet (j : ℕ) : Setoid (Fin c.n) where
  r v u := ∀ l, j ≤ l → l ≤ i → P l v u
  iseqv := ⟨fun v l _ _ => (P l).refl v, fun h l h1 h2 => (P l).symm (h l h1 h2),
    fun h h' l h1 h2 => (P l).trans (h l h1 h2) (h' l h1 h2)⟩

theorem meet_iff {j : ℕ} {v u : Fin c.n} : meet c P i j v u ↔ u ∈ group P i j v :=
  (Lemma8_23.mem_group P i).symm

/-- The number of the group of `v` at level `j`. -/
noncomputable def keyAt (j : ℕ) (v : Fin c.n) : ℕ :=
  (group P i j v).card * 2 ^ c.κ + (labels (meet c P i j)).getD v 0

include hc in
theorem n_lt : c.n < 2 ^ c.κ := hc.lt_pow (by omega)

include hc in
theorem label_lt (j : ℕ) (v : Fin c.n) : (labels (meet c P i j)).getD v 0 < 2 ^ c.κ :=
  (labels_lt _ v).trans (n_lt c hc)

include hc in
theorem refine_eq {j : ℕ} (hj : j ≤ i) :
    refine c (labels (P j)) (labels (meet c P i (j + 1))) = labels (meet c P i j) := by
  refine canon_eq _ _ fun v u => ?_
  have hv := label_lt c hc P i (j + 1) v
  have hu := label_lt c hc P i (j + 1) u
  have key : ∀ a b a' b' N : ℕ, b < N → b' < N → (a * N + b = a' * N + b' ↔ a = a' ∧ b = b') := by
    intro a b a' b' N h h'
    constructor
    · intro e
      have h1 := congrArg (· / N) e
      have h2 := congrArg (· % N) e
      simp only [Nat.mul_comm _ N, Nat.mul_add_div (by omega : N > 0), Nat.div_eq_of_lt h,
        Nat.div_eq_of_lt h', Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at h1 h2
      exact ⟨by omega, h2⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [key _ _ _ _ _ hv hu, labels_eq_iff, labels_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩ l h3 h4
    rcases Nat.eq_or_lt_of_le h3 with rfl | h5
    · exact h1
    · exact h2 l h5 h4
  · intro h
    exact ⟨h j le_rfl hj, fun l h1 h2 => h l (by omega) h2⟩

theorem weightAt_ones (l : List ℕ) (a : ℕ) : weightAt (l.map fun k => (k, 1)) a = l.count a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h := weightAt_append [(b, 1)] (l.map fun k => (k, 1)) a
    rw [List.singleton_append] at h
    rw [List.map_cons, h, ih, List.count_cons]
    rw [Nat.add_comm]
    congr 1
    by_cases h : b = a <;> simp [weightAt, h]

theorem groupKeys_eq (j : ℕ) (v : Fin c.n) :
    (groupKeys c (counts c.n (labels (meet c P i j))) (labels (meet c P i j))).getD v 0 = keyAt c P i j v := by
  classical
  rw [groupKeys, getD_range_map _ _ v.2, counts, getD_range_map _ _ (labels_lt _ v), weightAt_ones, keyAt]
  congr 2
  have h1 : labels (meet c P i j) = (List.finRange c.n).map fun u : Fin c.n =>
      (labels (meet c P i j)).getD u 0 := by
    refine List.ext_getElem (by simp [length_labels]) fun a h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, h1]
  generalize hm : (labels (meet c P i j)).getD (v : ℕ) 0 = m
  rw [h1, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have h2 : group P i j v = ((List.finRange c.n).filter fun u : Fin c.n =>
      ((fun x => x == m) ∘ fun u : Fin c.n => (labels (meet c P i j)).getD u 0) u).toFinset := by
    ext u
    rw [← meet_iff, ← labels_eq_iff, hm]
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Function.comp_apply,
      beq_iff_eq]
    exact eq_comm
  rw [h2, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]

include hc in
/-- The `t` highest levels. -/
theorem levels_eq (t : ℕ) (ht : t ≤ i) : levels c ((seq P i).map labels) t =
    (labels (meet c P i (i - t + 1)), (List.range t).map fun s =>
      groupKeys c (counts c.n (labels (meet c P i (i - s)))) (labels (meet c P i (i - s)))) := by
  induction t with
  | zero =>
    have h : meet c P i (i - 0 + 1) = ⊤ := by
      refine Setoid.eq_top_iff.mpr fun v u l h1 h2 => ?_
      omega
    rw [h, labels_top]
    rfl
  | succ t ih =>
    have hs : levels c ((seq P i).map labels) (t + 1) =
        levelStep c ((seq P i).map labels) (levels c ((seq P i).map labels) t) t := by
      unfold levels
      rw [List.range_succ, List.foldl_append]
      rfl
    have hget : ((seq P i).map labels).getD (((seq P i).map labels).length - 1 - t) [] = labels (P (i - t)) := by
      rw [List.length_map, length_seq, seq, List.map_map, getD_range_map _ _ (by omega), Function.comp_apply]
      congr 2
      omega
    have h1 := refine_eq c hc P i (Nat.sub_le i t)
    rw [hs, ih (by omega), levelStep]
    dsimp only
    rw [hget, h1, List.range_succ, List.map_append, show i - (t + 1) + 1 = i - t by omega]
    rfl

/-- Every group has a number, and larger groups have larger numbers. -/
theorem key_mod (hc : c.Ok) (j : ℕ) (v : Fin c.n) : keyAt c P i j v - keyAt c P i j v / 2 ^ c.κ * 2 ^ c.κ =
    (labels (meet c P i j)).getD v 0 := by
  have h := label_lt c hc P i j v
  have h1 : keyAt c P i j v / 2 ^ c.κ = (group P i j v).card := by
    rw [keyAt, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt h, Nat.add_zero]
  rw [h1, keyAt]
  omega

/-- The least vertex of a group lies in the group. -/
theorem exists_least (j : ℕ) (v : Fin c.n) : ∃ a : Fin c.n, (labels (meet c P i j)).getD v 0 = a ∧
    a ∈ group P i j v := by
  obtain ⟨a, h1, h2, -⟩ := labels_spec (meet c P i j) v
  exact ⟨a, h1, (meet_iff c P i).mp h2⟩

theorem keyAt_congr {j j' : ℕ} {v v' : Fin c.n} (h : group P i j v = group P i j' v') :
    keyAt c P i j v = keyAt c P i j' v' := by
  obtain ⟨a, h1, h2, h3⟩ := labels_spec (meet c P i j) v
  obtain ⟨b, h4, h5, h6⟩ := labels_spec (meet c P i j') v'
  rw [meet_iff] at h2 h5
  have h7 := h3 b ((meet_iff c P i).mpr (h ▸ h5))
  have h8 := h6 a ((meet_iff c P i).mpr (h ▸ h2))
  rw [keyAt, keyAt, h, h1, h4]
  omega

include hc in
theorem keyAt_lt {j j' : ℕ} {v : Fin c.n} (h : group P i j v ⊂ group P i j' v) :
    keyAt c P i j v < keyAt c P i j' v := by
  have h1 := Finset.card_lt_card h
  have h2 := label_lt c hc P i j v
  have h3 := Nat.mul_le_mul_right (2 ^ c.κ) (Nat.succ_le_of_lt h1)
  rw [Nat.succ_mul] at h3
  unfold keyAt
  omega

include hc in
/-- Different groups have different numbers. -/
theorem group_eq_of_keyAt {j j' : ℕ} {v v' : Fin c.n} (h : keyAt c P i j v = keyAt c P i j' v') :
    group P i j v = group P i j' v' := by
  obtain ⟨a, h1, h2⟩ := exists_least c P i j v
  obtain ⟨b, h3, h4⟩ := exists_least c P i j' v'
  have h5 := key_mod c P i hc j v
  rw [h, key_mod c P i hc j' v', h3, h1] at h5
  have h6 : b = a := Fin.ext h5
  subst h6
  rw [← Lemma8_23.group_eq_of_mem P i h2, ← Lemma8_23.group_eq_of_mem P i h4]
  have h7 : keyAt c P i j b = keyAt c P i j' b := by
    rw [keyAt_congr c P i (Lemma8_23.group_eq_of_mem P i h2), h,
      keyAt_congr c P i (Lemma8_23.group_eq_of_mem P i h4)]
  rcases Nat.le_total j j' with hj | hj
  · by_contra hne
    exact absurd (keyAt_lt c hc P i ((Lemma8_23.group_mono P i hj b).ssubset_of_ne hne)) (by omega)
  · by_contra hne
    exact absurd (keyAt_lt c hc P i ((Lemma8_23.group_mono P i hj b).ssubset_of_ne (Ne.symm hne))) (by omega)

end Groups

end TreeProgram

end MinCostFlowRandomizedNearLinear
