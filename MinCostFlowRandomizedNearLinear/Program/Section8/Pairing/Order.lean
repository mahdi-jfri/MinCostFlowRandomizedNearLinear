module

public import Mathlib.Data.Finset.Sort
public import MinCostFlowRandomizedNearLinear.Program.Section8.Pairing.Eliminate

/-!
# The order of the elimination

The loop over the nodes in the proof of Lemma 8.15, and the paragraph "Time". If `j` nodes with records are
left and there are `M` records, then the first node of the heap has at most `2 M / j` records. So the
elimination of all nodes takes at most `∑ 2 M / j` pairings. The terms with `j` between two powers of two
sum to at most `2 M`: this is the paper's "halving the number of nodes costs `O(M₀)` steps".
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

open FlowRecord

/-! ## The heap -/

/-- Every graph has a heap. -/
theorem exists_heap {G : Graph} (hG : G.2.1 ≤ 2 ^ G.1) : IsHeap G (heapOf G) := by
  let key : ℕ → ℕ := fun x => deg (G.2.2 x) * 2 ^ G.1 + x
  let S : Finset ℕ := ((Finset.range G.2.1).filter fun x => 0 < deg (G.2.2 x)).image key
  have hmod : ∀ x < G.2.1, key x % 2 ^ G.1 = x := fun x hx => by
    simp only [key]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hx.trans_le hG)]
  have h : IsHeap G ((S.sort (· ≤ ·)).map fun k => (k, k % 2 ^ G.1)) := by
    refine ⟨List.pairwise_map.2 (Finset.sortedLT_sort S).pairwise, fun a => ?_⟩
    simp only [List.mem_map, Finset.mem_sort, S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨k, ⟨x, ⟨h1, h2⟩, rfl⟩, rfl⟩
      dsimp only
      rw [hmod x h1]
      exact ⟨h1, h2, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨a.1, ⟨a.2, ⟨h1, h2⟩, h3.symm⟩, Prod.ext rfl (by dsimp only; rw [h3]; exact hmod _ h1)⟩
  rw [heapOf_eq h]
  exact h

/-- The first entry of the heap, if there is one. -/
noncomputable def heapHead (st : St) : Option (ℕ × ℕ) := (heapOf (st.1, st.2.1, idsOf st.2.2)).head?

/-- The first node of the heap has records, and no node has fewer records. -/
theorem heapHead_some {st : St} (h : Ok st) {a : ℕ × ℕ} (ha : heapHead st = some a) :
    a.2 < st.2.1 ∧ 0 < deg (idsOf st.2.2 a.2) ∧
      ∀ y < st.2.1, 0 < deg (idsOf st.2.2 y) → deg (idsOf st.2.2 a.2) ≤ deg (idsOf st.2.2 y) := by
  have hh := exists_heap (G := (st.1, st.2.1, idsOf st.2.2)) h.le
  obtain ⟨h1, h2, h3⟩ := (hh.2 a).1 (List.mem_of_mem_head? ha)
  dsimp only at h1 h2 h3
  refine ⟨h1, h2, fun y hy hd => ?_⟩
  have h4 := keyed_head_le hh.1 ha ((hh.2 (deg (idsOf st.2.2 y) * 2 ^ st.1 + y, y)).2 ⟨hy, hd, rfl⟩)
  dsimp only at h4
  rw [h3] at h4
  have h5 := hy.trans_le h.le
  by_contra hc
  have h6 := Nat.mul_le_mul_right (2 ^ st.1) (Nat.succ_le_of_lt (not_le.1 hc))
  rw [Nat.succ_mul] at h6
  omega

/-- If the heap is empty, then all nodes are eliminated. -/
theorem heapHead_none {st : St} (h : Ok st) (ha : heapHead st = none) :
    ∀ y < st.2.1, deg (idsOf st.2.2 y) = 0 := by
  have hh := exists_heap (G := (st.1, st.2.1, idsOf st.2.2)) h.le
  intro y hy
  by_contra hd
  have h4 := (hh.2 (deg (idsOf st.2.2 y) * 2 ^ st.1 + y, y)).2 ⟨hy, Nat.pos_of_ne_zero hd, rfl⟩
  rw [List.head?_eq_none_iff.1 ha] at h4
  simp at h4

/-! ## Counting -/

/-- "Every record has two ends." -/
theorem sum_countAt_le (s : Finset ℕ) (L : Multiset (FlowRecord ℕ)) :
    ∑ x ∈ s, countAt x L ≤ 2 * L.card := by
  classical
  induction L using Multiset.induction_on with
  | empty => simp [countAt]
  | cons r L ih =>
    have h1 : ∀ x, countAt x (r ::ₘ L) ≤ countAt x L + ((if r.tail = x then 1 else 0) +
        if r.head = x then 1 else 0) := by
      intro x
      unfold countAt
      rw [Multiset.countP_cons]
      by_cases h1 : r.tail = x <;> by_cases h2 : r.head = x <;> simp [h1, h2]
    have h2 : ∀ a, ∑ x ∈ s, (if a = x then 1 else 0) ≤ 1 := by
      intro a; rw [Finset.sum_ite_eq]; split_ifs <;> omega
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Multiset.card_cons]
    have := h2 r.tail
    have := h2 r.head
    omega

/-- The nodes with records that are left. -/
def leftNodes (st : St) : Finset ℕ :=
  (Finset.range st.2.1).filter fun x => 0 < deg (idsOf st.2.2 x)

/-- The first node of the heap has at most `2 M / j` records. -/
theorem heapHead_deg {st : St} (h : Ok st) {a : ℕ × ℕ} (ha : heapHead st = some a) :
    0 < (leftNodes st).card ∧
      deg (idsOf st.2.2 a.2) ≤ 2 * st.2.2.length / (leftNodes st).card := by
  obtain ⟨h1, h2, h3⟩ := heapHead_some h ha
  have hm : a.2 ∈ leftNodes st := Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
  have hpos := Finset.card_pos.2 ⟨_, hm⟩
  refine ⟨hpos, (Nat.le_div_iff_mul_le hpos).2 ?_⟩
  calc deg (idsOf st.2.2 a.2) * (leftNodes st).card
      = ∑ _x ∈ leftNodes st, deg (idsOf st.2.2 a.2) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ leftNodes st, countAt x (toL st.2.2) := Finset.sum_le_sum fun x hx => by
        obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hx
        rw [← h.deg_eq]
        exact h3 x (Finset.mem_range.1 g1) g2
    _ ≤ 2 * st.2.2.length := by rw [← card_toL]; exact sum_countAt_le _ _

/-- The bound on the number of steps when `j` nodes and `M` records are left. -/
def cost (M j : ℕ) : ℕ := 3 + ∑ i ∈ Finset.range j, (2 * M / (i + 1) + 3)

theorem cost_mono {M M' j j' : ℕ} (hM : M ≤ M') (hj : j ≤ j') : cost M j ≤ cost M' j' := by
  unfold cost
  refine Nat.add_le_add_left ((Finset.sum_le_sum fun i _ => Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_left 2 hM)) 3).trans ?_) 3
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

theorem cost_succ (M j : ℕ) : cost M (j + 1) = cost M j + (2 * M / (j + 1) + 3) := by
  unfold cost; rw [Finset.sum_range_succ]; omega

/-- "Halving the number of nodes costs `O(M₀)` steps." So `∑_{j < 2^k} M / (j+1) ≤ k M`. -/
theorem sum_div_le (M k : ℕ) : ∑ i ∈ Finset.range (2 ^ k - 1), M / (i + 1) ≤ k * M := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := Nat.two_pow_pos k
    have e : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [pow_succ]; omega
    rw [e, Finset.sum_range_add, Nat.succ_mul]
    refine Nat.add_le_add ih ?_
    calc ∑ i ∈ Finset.range (2 ^ k), M / (2 ^ k - 1 + i + 1)
        ≤ ∑ _i ∈ Finset.range (2 ^ k), M / 2 ^ k :=
          Finset.sum_le_sum fun i _ => Nat.div_le_div_left (by omega) hp
      _ = 2 ^ k * (M / 2 ^ k) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ M := Nat.mul_div_le M _

/-- After `O(κ)` halvings all nodes are eliminated. -/
theorem cost_le {M j k : ℕ} (h : j < 2 ^ k) : cost M j ≤ 3 + 3 * j + k * (2 * M) := by
  unfold cost
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h1 : ∑ i ∈ Finset.range j, 2 * M / (i + 1) ≤ ∑ i ∈ Finset.range (2 ^ k - 1), 2 * M / (i + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have := h1.trans (sum_div_le (2 * M) k)
  omega

/-! ## The loop -/

/-- What holds between the eliminations: inflow equals outflow at all nodes. -/
def AllInv (st : St) : Prop := Ok st ∧ ∀ x < st.2.1, netInflow x (toL st.2.2) = 0

/-- A node with records is left. -/
noncomputable def goAll (st : St) : Bool := (heapHead st).isSome

/-- Eliminate the first node of the heap. -/
noncomputable def passAll (st : St) : St := elimNode (((heapHead st).getD (0, 0)).2, st)

/-- Eliminate all nodes. -/
noncomputable def elimAll (st : St) : St := iter goAll passAll st

/-- Pairings at one node are pairings. -/
theorem steps_lift {x : ℕ} {L L' : Multiset (FlowRecord ℕ)} (h : Relation.ReflTransGen (PairStep x) L L') :
    Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) L L' :=
  h.lift id fun _ _ h => ⟨x, h⟩

theorem steps_card {L L' : Multiset (FlowRecord ℕ)}
    (h : Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) L L') : L'.card ≤ L.card := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => obtain ⟨x, h⟩ := h; exact h.card_le.trans ih

theorem steps_net {Δ : ℝ} {Rel : ℕ → ℕ → Prop} (hRel : ∀ a b c, Rel a b → Rel b c → Rel a c)
    {L L' : Multiset (FlowRecord ℕ)}
    (h : Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) L L') (hL : IsRecords Δ Rel L) (y : ℕ) :
    netInflow y L' = netInflow y L := by
  induction h with
  | refl => rfl
  | tail h1 h ih =>
    obtain ⟨x, h⟩ := h
    exact (netInflow_step h (steps_keep (fun _ _ h => h) hRel hL h1).1 y).trans ih

theorem countAt_eq_zero {x : ℕ} {L : Multiset (FlowRecord ℕ)} :
    countAt x L = 0 ↔ ∀ r ∈ L, r.tail ≠ x ∧ r.head ≠ x := by
  rw [← not_iff_not, ← Ne, ← Nat.pos_iff_ne_zero, countAt_pos]
  push Not
  refine exists_congr fun r => and_congr_right fun _ => ?_
  tauto

/-- The elimination of the first node of the heap. -/
theorem passAll_spec {st : St} (h : AllInv st) {a : ℕ × ℕ} (ha : heapHead st = some a) :
    AllInv (passAll st) ∧ (passAll st).1 = st.1 ∧ (passAll st).2.1 = st.2.1 ∧
      Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) (toL st.2.2) (toL (passAll st).2.2) ∧
      (leftNodes (passAll st)).card < (leftNodes st).card := by
  obtain ⟨h1, h2, h3⟩ := heapHead_some h.1 ha
  have e : passAll st = elimNode (a.2, st) := by unfold passAll; rw [ha]; rfl
  rw [e]
  have hy : NodeInv (a.2, st) := ⟨h.1, h1.trans_le h.1.le, h.2 _ h1⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := elimNode_spec hy
  have g4' := steps_lift g4
  have hRel : ∀ a b c : ℕ, True → True → True := fun _ _ _ _ _ => trivial
  refine ⟨⟨g1, fun x hx => ?_⟩, g2, g3, g4', ?_⟩
  · rw [steps_net hRel g4' h.1.isRecords]
    exact h.2 x (g3 ▸ hx)
  · -- No new ends appear, and the node is gone.
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩)
    · obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hx
      rw [g3] at k1
      refine Finset.mem_filter.2 ⟨k1, Nat.pos_of_ne_zero fun h0 => k2.ne' ?_⟩
      rw [h.1.deg_eq] at h0
      rw [g1.deg_eq, countAt_eq_zero]
      exact (steps_keep (fun _ _ h => h) hRel h.1.isRecords g4').2.2.2 x (countAt_eq_zero.1 h0)
    · have hm : a.2 ∈ leftNodes st := Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
      rw [← he] at hm
      exact (Finset.mem_filter.1 hm).2.ne' g5

theorem heapHead_isSome {st : St} (h : goAll st = true) : ∃ a, heapHead st = some a :=
  Option.isSome_iff_exists.1 h

/-- The elimination of all nodes is a sequence of pairings, and no node has records at the end. -/
theorem elimAll_spec {st : St} (h : AllInv st) :
    Ok (elimAll st) ∧ (elimAll st).1 = st.1 ∧ (elimAll st).2.1 = st.2.1 ∧
      Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) (toL st.2.2) (toL (elimAll st).2.2) ∧
      ∀ x < st.2.1, deg (idsOf (elimAll st).2.2 x) = 0 := by
  have hl := iter_induct (go := goAll) (f := passAll)
    (Inv := fun s => AllInv s ∧ s.1 = st.1 ∧ s.2.1 = st.2.1 ∧
      Relation.ReflTransGen (fun A B => ∃ x, PairStep x A B) (toL st.2.2) (toL s.2.2))
    (μ := fun s => (leftNodes s).card) (fun s hs hg => by
      obtain ⟨a, ha⟩ := heapHead_isSome hg
      obtain ⟨g1, g2, g3, g4, g5⟩ := passAll_spec hs.1 ha
      exact ⟨⟨g1, g2.trans hs.2.1, g3.trans hs.2.2.1, hs.2.2.2.trans g4⟩, g5⟩) st ⟨h, rfl, rfl, .refl⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hl
  refine ⟨h1.1, h2, h3, h4, fun x hx => ?_⟩
  have h6 : heapHead (elimAll st) = none := by
    cases hh : heapHead (elimAll st) with
    | none => rfl
    | some a =>
      have : goAll (elimAll st) = true := by unfold goAll; rw [hh]; rfl
      exact absurd (this.symm.trans h5) (by simp)
  exact heapHead_none h1.1 h6 x (h3 ▸ hx)

/-- The number of records at the first node of the heap. -/
noncomputable def headDeg (st : St) : ℕ := (heapHead st).elim 0 fun a => deg (idsOf st.2.2 a.2)

/-- The program that eliminates all nodes. -/
theorem elimAll_log : Computes stateL stateL elimAll AllInv (fun st => st.1)
    (fun st => (st.1 + 1) * cost st.2.2.length (leftNodes st).card) := by
  have hh : ∀ D : Unit × St → Prop, (∀ y, D y → AllInv y.2) →
      TreeLog (Layout.unit.prod stateL) (Layout.prod .nat .nat).option (fun y => heapHead y.2) D
        (fun y => y.2.1) := fun D hD =>
    graphHead (F := fun y : Unit × St => (y.2.1, y.2.2.1, idsOf y.2.2.2)) (stGraph (snd self))
      (fun _ _ => rfl) fun y hy => (hD y hy).1.graph
  let t : Unit × St → ℕ := fun y => (y.2.1 + 1) * (headDeg y.2 + 2)
  have hst : ∀ y : Unit × St, y.2.1 ≤ 1 * (t y + 1) := fun y => by
    have : (y.2.1 + 1) * 1 ≤ t y := Nat.mul_le_mul_left _ (by omega)
    omega
  have hgo : Computes (Layout.unit.prod stateL) .bool (fun y => goAll y.2) (fun y => AllInv y.2)
      (fun y => y.2.1) t :=
    (isSome (hh _ fun _ h => h)).weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
      fun y _ => hst y
  have hf : Computes (Layout.unit.prod stateL) stateL (fun y => passAll y.2)
      (fun y => AllInv y.2 ∧ goAll y.2 = true) (fun y => y.2.1) t := by
    have h1 : TreeLog (Layout.unit.prod stateL) (Layout.nat.prod stateL)
        (fun y => (((heapHead y.2).getD (0, 0)).2, y.2)) (fun y => AllInv y.2 ∧ goAll y.2 = true)
        (fun y => y.2.1) :=
      pair (snd (B := .nat) (C := .nat) (getD (0, 0) (hh _ fun _ h => h.1) fun y hy => hy.2)) (snd self)
    refine (Computes.comp elimNode_log h1 (fun y hy => ?_) fun _ _ => le_rfl).weaken 2 (fun _ h => h)
      (fun _ _ => rfl) (fun _ _ => by omega) fun y hy => ?_
    · obtain ⟨a, ha⟩ := heapHead_isSome hy.2
      obtain ⟨g1, -, -⟩ := heapHead_some hy.1.1 ha
      rw [ha]
      exact ⟨hy.1.1, g1.trans_le hy.1.1.le, hy.1.2 _ g1⟩
    · obtain ⟨a, ha⟩ := heapHead_isSome hy.2
      have e : t y = (y.2.1 + 1) * (deg (idsOf y.2.2.2 a.2) + 1) + (y.2.1 + 1) := by
        simp only [t, headDeg, ha, Option.elim]; ring
      rw [e, ha]
      change y.2.1 + (y.2.1 + 1) * (deg (idsOf y.2.2.2 a.2) + 1) ≤ _
      omega
  have key : ∀ y : Unit × St, AllInv y.2 → goAll y.2 = true →
      t y + 1 + (y.2.1 + 1) * cost (passAll y.2).2.2.length (leftNodes (passAll y.2)).card ≤
        (y.2.1 + 1) * cost y.2.2.2.length (leftNodes y.2).card := by
    intro y hy hg
    obtain ⟨a, ha⟩ := heapHead_isSome hg
    obtain ⟨-, -, -, g4, g5⟩ := passAll_spec hy ha
    obtain ⟨g6, g7⟩ := heapHead_deg hy.1 ha
    have g8 := steps_card g4
    rw [card_toL, card_toL] at g8
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero g6.ne'
    have hd : headDeg y.2 = deg (idsOf y.2.2.2 a.2) := by unfold headDeg; rw [ha]; rfl
    have g9 : headDeg y.2 + 3 + cost (passAll y.2).2.2.length (leftNodes (passAll y.2)).card ≤
        cost y.2.2.2.length (leftNodes y.2).card := by
      rw [hj, Nat.succ_eq_add_one] at g5 g7 ⊢
      have := cost_mono g8 (Nat.lt_succ_iff.1 g5)
      rw [cost_succ, hd]
      omega
    refine le_trans ?_ (Nat.mul_le_mul_left (y.2.1 + 1) g9)
    simp only [t]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega
  have hloop := computes_iter (A := .unit) (S := stateL) (go := fun y => goAll y.2)
    (f := fun y => passAll y.2) (Inv := fun y => AllInv y.2) (size := fun y => y.2.1) (t := t)
    (T := fun y => (y.2.1 + 1) * cost y.2.2.2.length (leftNodes y.2).card) hgo hf (fun y hy => by
      cases hg : goAll y.2
      · have hd : headDeg y.2 = 0 := by
          unfold headDeg
          cases hh : heapHead y.2 with
          | none => rfl
          | some a => unfold goAll at hg; rw [hh] at hg; simp at hg
        have h3 : 3 ≤ cost y.2.2.2.length (leftNodes y.2).card := Nat.le_add_right _ _
        have := Nat.mul_le_mul_left (y.2.1 + 1) h3
        simp only [t, hd]
        omega
      · have := key y hy hg
        omega) fun y hy hg => by
      obtain ⟨a, ha⟩ := heapHead_isSome hg
      obtain ⟨g1, g2, -⟩ := passAll_spec hy ha
      refine ⟨g1, g2.le, ?_⟩
      dsimp only
      rw [g2]
      exact key y hy hg
  refine (Computes.comp hloop (pair unitL self) (fun _ h => h) fun _ _ => le_rfl).weaken 2
    (fun _ h => h) (fun _ _ => rfl) (fun st _ => by change st.1 ≤ _; omega) fun st _ => ?_
  have h3 : 3 ≤ cost st.2.2.length (leftNodes st).card := Nat.le_add_right _ _
  have := Nat.mul_le_mul_left (st.1 + 1) h3
  dsimp only
  omega

end PairProgram

end MinCostFlowRandomizedNearLinear
