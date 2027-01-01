module

public import MinCostFlowRandomizedNearLinear.Program.Prepare.Tools
public import MinCostFlowRandomizedNearLinear.Program.Prepare.Trees

/-!
# The preparation of Algorithm 2: programs for one pass of each loop

In all loops `b` bounds the number of bits and `κ` bounds the logarithm of the number of keys of a tree.
These two numbers are not stored.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PrepareProgram

variable {X Y : Type*} {A : Layout X} {B : Layout Y} {dom : X → Prop} {size time : X → ℕ}

/-- How an arc is stored. -/
abbrev arcL : Layout Arc := Layout.nat.prod (Layout.nat.prod (Layout.nat.prod .int))

/-- The bounds `b` and `κ`. They are not stored. -/
abbrev ghostL : Layout (ℕ × ℕ) := Layout.nothing (ℕ × ℕ)

theorem pow_le_bits {K b : ℕ} (hK : 1 ≤ K) : 2 ^ b ≤ 2 ^ (K * (b + 1)) :=
  two_pow_mono ((Nat.le_succ b).trans (Nat.le_mul_of_pos_left _ hK))

/-- The key of an arc. -/
theorem key_num {s : X → ℕ} {a : X → Arc} (hs : Computes A .nat s dom size time)
    (ha : Computes A arcL a dom size time) (h1 : ∀ x, dom x → s x ≤ size x)
    (h2 : ∀ x, dom x → (a x).1 < 2 ^ s x ∧ (a x).2.1 < 2 ^ s x)
    (h3 : ∀ x, dom x → (a x).2.2.2.natAbs ≤ 2 ^ size x) :
    Computes A .nat (fun x => key (s x) (a x)) dom size time := by
  have hs' : Num A s dom size time 1 := ⟨hs, fun x hx =>
    Nat.lt_two_pow_self.le.trans ((two_pow_mono (h1 x hx)).trans (pow_le_bits le_rfl))⟩
  have ht : Num A (fun x => (a x).1) dom size time 1 := ⟨p1 ha, fun x hx =>
    (h2 x hx).1.le.trans ((two_pow_mono (h1 x hx)).trans (pow_le_bits le_rfl))⟩
  have hh : Num A (fun x => (a x).2.1) dom size time 1 := ⟨p1 (p2 ha), fun x hx =>
    (h2 x hx).2.le.trans ((two_pow_mono (h1 x hx)).trans (pow_le_bits le_rfl))⟩
  have hc : IntNum A (fun x => (a x).2.2.2) dom size time 1 :=
    ⟨p2 (p2 (p2 ha)), fun x hx => (h3 x hx).trans (pow_le_bits le_rfl)⟩
  have h4 : ∀ x, dom x → s x ≤ 1 * (size x + 1) := fun x hx => by have := h1 x hx; omega
  exact ((((hc.encode.shl hs' 1 h4).add ht).shl hs' 1 h4).add hh).prog

/-! ## The groups -/

/-- The bounds in one pass of the grouping. -/
structure GroupDom (x : (ℕ × ℕ × ℕ) × List (ℕ × Arc) × Arc) : Prop where
  shift : x.1.1 ≤ x.1.2.1
  logs : x.1.2.2 ≤ x.1.2.1
  keyed : IsKeyed x.2.1
  bits : keyBits x.2.1 ≤ x.1.2.2
  old : ∀ k, (keyedFind x.2.1 k).elim 0 (fun b => b.2.2.1) ≤ 2 ^ x.1.2.1
  cap : x.2.2.2.2.1 ≤ 2 ^ x.1.2.1
  ends : x.2.2.1 < 2 ^ x.1.1 ∧ x.2.2.2.1 < 2 ^ x.1.1
  cost : 0 < x.2.2.2.2.1 → x.2.2.2.2.2.natAbs ≤ 2 ^ x.1.2.1

theorem groupStep_computes {D : Layout (List (ℕ × Arc))} (o : Ops arcL D) :
    Computes ((Layout.nat.prod ghostL).prod (D.prod arcL)) D (fun x => groupStep x.1.1 x.2.1 x.2.2)
      GroupDom (fun x => x.1.2.1) (fun x => x.1.2.2) := by
  set A := (Layout.nat.prod ghostL).prod (D.prod arcL)
  let dom : (ℕ × ℕ × ℕ) × List (ℕ × Arc) × Arc → Prop := fun x =>
    GroupDom x ∧ decide (0 < x.2.2.2.2.1) = true
  have hid := TreeFast.id A dom (fun x => x.1.2.1)
  have hs : Computes A .nat _ dom (fun x => x.1.2.1) (fun x => x.1.2.2) := slow hid.fst.fst
  have hT : Computes A D _ dom (fun x => x.1.2.1) (fun x => x.1.2.2) := slow hid.snd.fst
  have ha : Computes A arcL _ dom (fun x => x.1.2.1) (fun x => x.1.2.2) := slow hid.snd.snd
  have hk := key_num hs ha (fun x hx => hx.1.shift) (fun x hx => hx.1.ends)
    fun x hx => hx.1.cost (of_decide_eq_true hx.2)
  have hf := o.get hT hk (fun x hx => hx.1.keyed) (fun x hx => hx.1.bits) fun x hx => hx.1.logs
  have hold : Num A (fun x => (keyedFind x.2.1 (key x.1.1 x.2.2)).elim 0 (fun b => b.2.2.1)) dom
      (fun x => x.1.2.1) (fun x => x.1.2.2) 1 :=
    ⟨elim 0 (0, 0, 0, 0) hf (TreeFast.id arcL _ _).snd.snd.fst (TreeFast.natConst 0),
      fun x hx => (hx.1.old _).trans (pow_le_bits le_rfl)⟩
  have hcap : Num A (fun x => x.2.2.2.2.1) dom (fun x => x.1.2.1) (fun x => x.1.2.2) 1 :=
    ⟨p1 (p2 (p2 ha)), fun x hx => hx.1.cap.trans (pow_le_bits le_rfl)⟩
  have hv := pr (p1 ha) (pr (p1 (p2 ha)) (pr (hold.add hcap).prog (p2 (p2 (p2 ha)))))
  have hset := o.set hT hk hv (fun x hx => hx.1.keyed) (fun x hx => hx.1.bits) fun x hx => hx.1.logs
  have hid' := TreeFast.id A GroupDom (fun x => x.1.2.1)
  exact cond (isPos (slow hid'.snd.snd.snd.snd.fst)) hset
    (slow (TreeFast.id A (fun x => GroupDom x ∧ decide (0 < x.2.2.2.2.1) = false) _).snd.fst)

/-- What holds between two passes of the grouping: the tree belongs to the arcs `p` that were read. -/
def GroupInv (x : ℕ × ℕ × ℕ) (T : List (ℕ × Arc)) (l : List Arc) : Prop :=
  x.1 ≤ x.2.1 ∧ x.2.2 ≤ x.2.1 ∧ ∃ p, T = groupTree x.1 p ∧ Valid x.1 (p ++ l) ∧
    (∀ a ∈ p ++ l, 0 < a.2.2.1 → a.2.2.2.natAbs ≤ 2 ^ x.2.1) ∧
    ((p ++ l).map fun a => a.2.2.1).sum ≤ 2 ^ x.2.1 ∧
    Nat.size (groupTree x.1 (p ++ l)).length ≤ x.2.2

theorem groupInv_step {x : ℕ × ℕ × ℕ} {T : List (ℕ × Arc)} {a : Arc} {l : List Arc}
    (h : GroupInv x T (a :: l)) : GroupDom (x, T, a) ∧ GroupInv x (groupStep x.1 T a) l := by
  obtain ⟨h1, h2, p, rfl, h3, h4, h5, h6⟩ := h
  have hp : Valid x.1 p := fun a ha => h3 a (List.mem_append_left _ ha)
  obtain ⟨g1, g2⟩ := groupTree_spec x.1 p hp
  have h7 : (p.map fun a => a.2.2.1).sum + a.2.2.1 ≤ 2 ^ x.2.1 := by
    refine le_trans ?_ h5
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  refine ⟨⟨h1, h2, g1, (Nat.size_le_size (length_groupTree_le h3)).trans h6, fun k => ?_,
    (Nat.le_add_left _ _).trans h7, h3 a (by simp), h4 a (by simp)⟩, h1, h2, p ++ [a], ?_, ?_⟩
  · dsimp only
    cases h8 : keyedFind (groupTree x.1 p) k with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨b, hb, -, -, rfl⟩ := (g2 _ _).1 ((find_eq_some g1).1 h8)
      exact (capSum_le _ _ _).trans ((Nat.le_add_right _ _).trans h7)
  · unfold groupTree
    rw [List.foldl_append]
    rfl
  · rw [List.append_assoc]
    exact ⟨h3, h4, h5, h6⟩

/-- The grouping. -/
theorem group_loop {D : Layout (List (ℕ × Arc))} (o : Ops arcL D) :
    Computes ((Layout.nat.prod ghostL).prod (D.prod arcL.list)) D
      (fun x => x.2.2.foldl (groupStep x.1.1) x.2.1) (fun x => GroupInv x.1 x.2.1 x.2.2)
      (fun x => x.1.2.1) (fun x => x.2.2.length * (x.1.2.2 + 1)) :=
  Computes.fold_of (size := fun x : ℕ × ℕ × ℕ => x.2.1) (groupStep_computes o) GroupInv
    (fun x _ l => l.length * (x.2.2 + 1)) (fun _ _ _ _ h => groupInv_step h) fun x s y l _ => by
      rw [List.length_cons]
      dsimp only
      have : (l.length + 1) * (x.2.2 + 1) = l.length * (x.2.2 + 1) + (x.2.2 + 1) := by ring
      omega

/-! ## The numbers of the groups -/

/-- What holds between two passes when the groups get their numbers. -/
def IndexInv (x : ℕ × ℕ) (S : List (ℕ × ℕ) × ℕ) (l : List (ℕ × Arc)) : Prop :=
  x.2 ≤ x.1 ∧ IsKeyed S.1 ∧ S.1.length ≤ S.2 ∧ Nat.size (S.2 + l.length) ≤ x.2

theorem index_loop {D : Layout (List (ℕ × ℕ))} (o : Ops .nat D) :
    Computes (ghostL.prod ((D.prod .nat).prod (Layout.nat.prod arcL).list)) (D.prod .nat)
      (fun x => x.2.2.foldl indexStep x.2.1) (fun x => IndexInv x.1 x.2.1 x.2.2)
      (fun x => x.1.1) (fun x => x.2.2.length * (x.1.2 + 1)) := by
  set A := ghostL.prod ((D.prod .nat).prod (Layout.nat.prod arcL))
  let dom : (ℕ × ℕ) × (List (ℕ × ℕ) × ℕ) × ℕ × Arc → Prop := fun x => IndexInv x.1 x.2.1 [x.2.2]
  have hid := TreeFast.id A dom (fun x => x.1.1)
  have hT : Computes A D _ dom (fun x => x.1.1) (fun x => x.1.2) := slow hid.snd.fst.fst
  have hi : Num A (fun x => x.2.1.2) dom (fun x => x.1.1) (fun x => x.1.2) 1 :=
    ⟨slow hid.snd.fst.snd, fun x hx => by
      have h1 := (Nat.lt_size_self _).le.trans (two_pow_mono (hx.2.2.2.trans hx.1))
      exact ((Nat.le_add_right _ _).trans h1).trans (pow_le_bits le_rfl)⟩
  have hk : Computes A .nat _ dom (fun x => x.1.1) (fun x => x.1.2) := slow hid.snd.snd.fst
  have hstep := pr (o.set hT hk hi.prog (fun x hx => hx.2.1) (fun x hx => (Nat.size_le_size
    (hx.2.2.1.trans (Nat.le_add_right _ _))).trans hx.2.2.2) fun x hx => hx.1)
    (hi.add (.const 1)).prog
  refine Computes.fold_of (size := fun x : ℕ × ℕ => x.1) (f := fun x => indexStep x.2.1 x.2.2) hstep
    IndexInv (fun x _ l => l.length * (x.2 + 1)) (fun x s y l h => ?_) fun x s y l _ => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [List.length_cons] at h4
    refine ⟨⟨h1, h2, h3, (Nat.size_le_size ?_).trans h4⟩, h1, keyed_insert h2 _ _,
      (length_insert_le h2 _ _).trans (Nat.succ_le_succ h3), (Nat.size_le_size ?_).trans h4⟩
    · simp
    · change s.2 + 1 + l.length ≤ _
      omega
  · rw [List.length_cons]
    dsimp only
    have : (l.length + 1) * (x.2 + 1) = l.length * (x.2 + 1) + (x.2 + 1) := by ring
    omega

/-- The bounds when the number of the group of an arc is looked up. -/
structure FindDom (x : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × Arc) : Prop where
  shift : x.1.1 ≤ x.1.2.2.1
  logs : x.1.2.2.2 ≤ x.1.2.2.1
  keyed : IsKeyed x.1.2.1
  bits : keyBits x.1.2.1 ≤ x.1.2.2.2
  ends : x.2.1 < 2 ^ x.1.1 ∧ x.2.2.1 < 2 ^ x.1.1
  cost : 0 < x.2.2.2.1 → x.2.2.2.2.natAbs ≤ 2 ^ x.1.2.2.1

theorem groupOf_computes {D : Layout (List (ℕ × ℕ))} (o : Ops .nat D) :
    Computes ((Layout.nat.prod (D.prod ghostL)).prod arcL) .nat (fun x => groupOf x.1.1 x.1.2.1 x.2)
      FindDom (fun x => x.1.2.2.1) (fun x => x.1.2.2.2) := by
  set A := (Layout.nat.prod (D.prod ghostL)).prod arcL
  let dom : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × Arc → Prop := fun x =>
    FindDom x ∧ decide (0 < x.2.2.2.1) = true
  have hid := TreeFast.id A dom (fun x => x.1.2.2.1)
  have hs : Computes A .nat _ dom (fun x => x.1.2.2.1) (fun x => x.1.2.2.2) := slow hid.fst.fst
  have hT : Computes A D _ dom (fun x => x.1.2.2.1) (fun x => x.1.2.2.2) := slow hid.fst.snd.fst
  have ha : Computes A arcL _ dom (fun x => x.1.2.2.1) (fun x => x.1.2.2.2) := slow hid.snd
  have hk := key_num hs ha (fun x hx => hx.1.shift) (fun x hx => hx.1.ends)
    fun x hx => hx.1.cost (of_decide_eq_true hx.2)
  have hf := o.get hT hk (fun x hx => hx.1.keyed) (fun x hx => hx.1.bits) fun x hx => hx.1.logs
  have hid' := TreeFast.id A FindDom (fun x => x.1.2.2.1)
  exact cond (isPos (slow hid'.snd.snd.snd.fst))
    (elim 0 0 hf (TreeFast.id .nat _ _) (TreeFast.natConst 0)) (slow (TreeFast.natConst 0))

/-! ## The numbers of the vertices -/

theorem size_two_pow_le {b a : ℕ} (h : a ≤ 2 ^ b) : a + a ≤ 2 ^ (2 * (b + 1)) := by
  have h1 : 2 ^ (b + 1) ≤ 2 ^ (2 * (b + 1)) := two_pow_mono (by omega)
  rw [pow_succ] at h1
  omega

/-- What holds between two passes when the net inflows are stored. -/
def StartInv (x : ℕ × ℕ) (S : List (ℕ × ℤ) × ℕ) (l : List ℤ) : Prop :=
  x.2 ≤ x.1 ∧ IsKeyed S.1 ∧ S.1.length ≤ S.2 ∧ Nat.size (S.2 + l.length) ≤ x.2 ∧
    ∀ z ∈ l, z.natAbs ≤ 2 ^ x.1

theorem start_loop {D : Layout (List (ℕ × ℤ))} (o : Ops .int D) :
    Computes (ghostL.prod ((D.prod .nat).prod Layout.int.list)) (D.prod .nat)
      (fun x => x.2.2.foldl startStep x.2.1) (fun x => StartInv x.1 x.2.1 x.2.2)
      (fun x => x.1.1) (fun x => x.2.2.length * (x.1.2 + 1)) := by
  set A := ghostL.prod ((D.prod .nat).prod Layout.int)
  let dom : (ℕ × ℕ) × (List (ℕ × ℤ) × ℕ) × ℤ → Prop := fun x => StartInv x.1 x.2.1 [x.2.2]
  have hid := TreeFast.id A dom (fun x => x.1.1)
  have hT : Computes A D _ dom (fun x => x.1.1) (fun x => x.1.2) := slow hid.snd.fst.fst
  have hi : Num A (fun x => x.2.1.2) dom (fun x => x.1.1) (fun x => x.1.2) 1 :=
    ⟨slow hid.snd.fst.snd, fun x hx => by
      have h1 := (Nat.lt_size_self _).le.trans (two_pow_mono (hx.2.2.2.1.trans hx.1))
      exact ((Nat.le_add_right _ _).trans h1).trans (pow_le_bits le_rfl)⟩
  have hz : IntNum A (fun x => x.2.2) dom (fun x => x.1.1) (fun x => x.1.2) 1 :=
    ⟨slow hid.snd.snd, fun x hx => (hx.2.2.2.2 _ (by simp)).trans (pow_le_bits le_rfl)⟩
  have hstep := pr (o.set hT hi.prog (hz.add hz).prog (fun x hx => hx.2.1) (fun x hx =>
    (Nat.size_le_size (hx.2.2.1.trans (Nat.le_add_right _ _))).trans hx.2.2.2.1) fun x hx => hx.1)
    (hi.add (.const 1)).prog
  refine Computes.fold_of (size := fun x : ℕ × ℕ => x.1) (f := fun x => startStep x.2.1 x.2.2) hstep
    StartInv (fun x _ l => l.length * (x.2 + 1)) (fun x s y l h => ?_) fun x s y l _ => ?_
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rw [List.length_cons] at h4
    refine ⟨⟨h1, h2, h3, (Nat.size_le_size ?_).trans h4, fun z hz => h5 z ?_⟩, h1,
      keyed_insert h2 _ _, (length_insert_le h2 _ _).trans (Nat.succ_le_succ h3),
      (Nat.size_le_size ?_).trans h4, fun z hz => h5 z (by simp [hz])⟩
    · simp
    · rw [List.mem_singleton.1 hz]
      simp
    · change s.2 + 1 + l.length ≤ _
      omega
  · rw [List.length_cons]
    dsimp only
    have : (l.length + 1) * (x.2 + 1) = l.length * (x.2 + 1) + (x.2 + 1) := by ring
    omega

theorem addAt_computes {D : Layout (List (ℕ × ℤ))} (o : Ops .int D) {T : X → List (ℕ × ℤ)} {v : X → ℕ}
    {z : X → ℤ} {K K' : ℕ} (hT : Computes A D T dom size time) (hv : Computes A .nat v dom size time)
    (hz : IntNum A z dom size time K) (h1 : ∀ x, dom x → IsKeyed (T x))
    (h2 : ∀ x, dom x → keyBits (T x) ≤ time x) (h3 : ∀ x, dom x → time x ≤ size x)
    (h4 : ∀ x, dom x → ((keyedFind (T x) (v x)).elim 0 id).natAbs ≤ 2 ^ (K' * (size x + 1))) :
    Computes A D (fun x => addAt (T x) (v x) (z x)) dom size time := by
  have hold : IntNum A (fun x => (keyedFind (T x) (v x)).elim 0 id) dom size time K' :=
    ⟨elim 0 0 (o.get hT hv h1 h2 h3) (TreeFast.id .int _ _) (Computes.const (B := .int) 0 (fun _ => 0)
      (fun _ => rfl) _ _), h4⟩
  exact o.set hT hv (hold.add hz).prog h1 h2 h3

/-- What holds between two passes when the grouped arcs change the numbers of the vertices. -/
def ExcessInv (x : ℕ × ℕ) (V : List (ℕ × ℤ)) (l : List (ℕ × Arc)) : Prop :=
  x.2 ≤ x.1 ∧ ∃ n f, V = table n f ∧ Nat.size n ≤ x.2 ∧ (∀ e ∈ l, e.2.1 < n ∧ e.2.2.1 < n) ∧
    ∀ v < n, (f v).natAbs + (l.map fun e => e.2.2.2.1).sum ≤ 2 ^ (3 * (x.1 + 1))

theorem excess_loop {D : Layout (List (ℕ × ℤ))} (o : Ops .int D) :
    Computes (ghostL.prod (D.prod (Layout.nat.prod arcL).list)) D
      (fun x => x.2.2.foldl excessStep x.2.1) (fun x => ExcessInv x.1 x.2.1 x.2.2)
      (fun x => x.1.1) (fun x => x.2.2.length * (x.1.2 + 1)) := by
  set A := ghostL.prod (D.prod (Layout.nat.prod arcL))
  let dom : (ℕ × ℕ) × List (ℕ × ℤ) × ℕ × Arc → Prop := fun x => ExcessInv x.1 x.2.1 [x.2.2]
  have hid := TreeFast.id A dom (fun x => x.1.1)
  have hT : Computes A D _ dom (fun x => x.1.1) (fun x => x.1.2) := slow hid.snd.fst
  have ha : Computes A arcL _ dom (fun x => x.1.1) (fun x => x.1.2) := slow hid.snd.snd.snd
  have hcap : Num A (fun x => x.2.2.2.2.2.1) dom (fun x => x.1.1) (fun x => x.1.2) 3 :=
    ⟨p1 (p2 (p2 ha)), fun x hx => by
      obtain ⟨-, n, f, -, -, h1, h2⟩ := hx
      have h3 := h2 _ (h1 _ (List.mem_singleton_self _)).1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h3
      omega⟩
  have h₁ := addAt_computes (K' := 3) o hT (p1 ha) hcap.toInt
    (fun x hx => by
      obtain ⟨-, n, f, h, -⟩ := hx
      rw [h]
      exact keyed_table _ _)
    (fun x hx => by
      obtain ⟨-, n, f, h, h1, -⟩ := hx
      rw [h, keyBits, length_table]
      exact h1) (fun x hx => hx.1) (fun x hx => by
      obtain ⟨-, n, f, h, -, h1, h2⟩ := hx
      have h3 := (h1 _ (List.mem_singleton_self _)).1
      rw [h, find_table f h3]
      exact (Nat.le_add_right _ _).trans (h2 _ h3))
  have h₂ := addAt_computes (K' := 3) o h₁ (p1 (p2 ha)) hcap.toInt.neg
    (fun x hx => by
      obtain ⟨-, n, f, h, -, h1, h2⟩ := hx
      rw [h, addAt_table f (h1 _ (List.mem_singleton_self _)).1]
      exact keyed_table _ _)
    (fun x hx => by
      obtain ⟨-, n, f, h, h0, h1, h2⟩ := hx
      rw [h, addAt_table f (h1 _ (List.mem_singleton_self _)).1, keyBits, length_table]
      exact h0) (fun x hx => hx.1) (fun x hx => by
      obtain ⟨-, n, f, h, -, h1, h2⟩ := hx
      obtain ⟨h3, h4⟩ := h1 _ (List.mem_singleton_self _)
      rw [h, addAt_table f h3, find_table _ h4]
      have h5 := h2 _ h4
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h5
      refine le_trans ?_ h5
      dsimp only [Option.elim_some, id]
      split_ifs <;> omega)
  refine Computes.fold_of (size := fun x : ℕ × ℕ => x.1) (f := fun x => excessStep x.2.1 x.2.2) h₂
    ExcessInv (fun x _ l => l.length * (x.2 + 1)) (fun x s y l h => ?_) fun x s y l _ => ?_
  · obtain ⟨h1, n, f, rfl, h2, h3, h4⟩ := h
    have h5 := h3 y (by simp)
    simp only [List.map_cons, List.sum_cons] at h4
    refine ⟨⟨h1, n, f, rfl, h2, fun e he => ?_, fun v hv => ?_⟩, h1, n, _, excessStep_table f h5, h2,
      fun e he => h3 e (by simp [he]), fun v hv => ?_⟩
    · rw [List.mem_singleton.1 he]
      exact h5
    · have := h4 v hv
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · have h6 := h4 v hv
      have h7 := natAbs_contrib_le v y
      change (f v + contrib v y).natAbs + (l.map fun e => e.2.2.2.1).sum ≤ _
      omega
  · rw [List.length_cons]
    dsimp only
    have : (l.length + 1) * (x.2 + 1) = l.length * (x.2 + 1) + (x.2 + 1) := by ring
    omega

/-! ## Maxima, the sum of the net inflows, and the root arcs -/

/-- The largest value of `g` on a list. -/
def maxOf (g : Y → ℕ) (l : List Y) : ℕ := l.foldl (fun s y => max s (g y)) 0

theorem maxOf_le {g : Y → ℕ} {l : List Y} {a : ℕ} : maxOf g l ≤ a ↔ ∀ y ∈ l, g y ≤ a := by
  unfold maxOf
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l y ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, max_le_iff, ih]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩ z (hz | rfl)
      · exact h1 z hz
      · exact h2
    · exact fun h => ⟨fun z hz => h z (.inl hz), h y (.inr rfl)⟩

theorem maxOf_num {F : X → List Y} {g : Y → ℕ} {K : ℕ} (hF : Computes A B.list F dom size time)
    (hg : Computes ((Layout.nothing ℕ).prod (Layout.nat.prod B)) .nat (fun x => g x.2.2)
      (fun x => x.2.1 ≤ 2 ^ (K * (x.1 + 1)) ∧ g x.2.2 ≤ 2 ^ (K * (x.1 + 1))) (fun x => x.1) (fun _ => 0))
    (h1 : ∀ x, dom x → ∀ y ∈ F x, g y ≤ 2 ^ (K * (size x + 1)))
    (J : ℕ) (h2 : ∀ x, dom x → (F x).length ≤ J * (time x + 1)) :
    Num A (fun x => maxOf g (F x)) dom size time K := by
  have hs : Num ((Layout.nothing ℕ).prod (Layout.nat.prod B)) (fun x => x.2.1)
      (fun x => x.2.1 ≤ 2 ^ (K * (x.1 + 1)) ∧ g x.2.2 ≤ 2 ^ (K * (x.1 + 1))) (fun x => x.1)
      (fun _ => 0) K := ⟨(TreeFast.id _ _ _).snd.fst, fun x hx => hx.1⟩
  have hm := (hs.max ⟨hg, fun x hx => hx.2⟩).prog
  have hloop := Computes.fold_of (size := fun x : ℕ => x) (f := fun x => max x.2.1 (g x.2.2)) hm
    (fun x s l => s ≤ 2 ^ (K * (x + 1)) ∧ ∀ y ∈ l, g y ≤ 2 ^ (K * (x + 1))) (fun _ _ l => l.length)
    (fun x s y l h => ⟨⟨h.1, h.2 y (by simp)⟩, max_le h.1 (h.2 y (by simp)),
      fun z hz => h.2 z (by simp [hz])⟩) fun x s y l _ => by simp; omega
  refine ⟨?_, fun x hx => maxOf_le.2 (h1 x hx)⟩
  exact op (F := fun x => (size x, 0, F x)) hloop (pr (Computes.nothing _ _ _ _)
    (pr (slow (TreeFast.natConst 0)) hF)) (fun x hx => ⟨Nat.zero_le _, h1 x hx⟩) (J + 1)
    (fun x _ => by dsimp only; nlinarith [Nat.zero_le (J * (size x + 1))])
    fun x hx => (h2 x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ J))

theorem natAbs_sum_le (l : List ℤ) : l.sum.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    omega

theorem sum_num {F : X → List ℤ} {K : ℕ} (hF : Computes A Layout.int.list F dom size time)
    (h1 : ∀ x, dom x → ((F x).map Int.natAbs).sum ≤ 2 ^ (K * (size x + 1)))
    (J : ℕ) (h2 : ∀ x, dom x → (F x).length ≤ J * (time x + 1)) :
    IntNum A (fun x => (F x).sum) dom size time K := by
  let D : ℕ → ℤ → List ℤ → Prop := fun x s l =>
    s.natAbs + (l.map Int.natAbs).sum ≤ 2 ^ (K * (x + 1))
  set A' := (Layout.nothing ℕ).prod (Layout.int.prod .int)
  let dom' : ℕ × ℤ × ℤ → Prop := fun x => D x.1 x.2.1 [x.2.2]
  have hs : IntNum A' (fun x => x.2.1) dom' (fun x => x.1) (fun _ => 0) K :=
    ⟨(TreeFast.id _ _ _).snd.fst, fun x hx => (Nat.le_add_right _ _).trans hx⟩
  have hy : IntNum A' (fun x => x.2.2) dom' (fun x => x.1) (fun _ => 0) K :=
    ⟨(TreeFast.id _ _ _).snd.snd, fun x hx => by
      have h : x.2.1.natAbs + ([x.2.2].map Int.natAbs).sum ≤ _ := hx
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
      omega⟩
  have hloop := Computes.fold_of (size := fun x : ℕ => x) (f := fun x => x.2.1 + x.2.2)
    (hs.add hy).prog D (fun _ _ l => l.length) (fun x s y l h => by
      have h : s.natAbs + ((y :: l).map Int.natAbs).sum ≤ 2 ^ (K * (x + 1)) := h
      simp only [List.map_cons, List.sum_cons] at h
      refine ⟨?_, ?_⟩
      · change s.natAbs + ([y].map Int.natAbs).sum ≤ 2 ^ (K * (x + 1))
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · change (s + y).natAbs + (l.map Int.natAbs).sum ≤ 2 ^ (K * (x + 1))
        omega) fun x s y l _ => by simp; omega
  refine ⟨?_, fun x hx => (natAbs_sum_le _).trans (h1 x hx)⟩
  refine sub (op (F := fun x => (size x, 0, F x)) hloop (pr (Computes.nothing _ _ _ _)
    (pr (slow (Computes.const (B := .int) 0 (fun _ => 0) (fun _ => rfl) _ _)) hF))
    (fun x hx => ?_) (J + 1)
    (fun x _ => by dsimp only; nlinarith [Nat.zero_le (J * (size x + 1))])
    fun x hx => (h2 x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ J))) (fun _ h => h) fun x _ => ?_
  · change (0 : ℤ).natAbs + _ ≤ _
    simpa using h1 x hx
  · exact List.sum_eq_foldl

/-- The two root arcs of a vertex. -/
def rootArcs (n : ℕ) (L : ℤ) (e : ℕ × ℤ) : List Arc :=
  [(n, e.1, 1 + e.2.toNat, L), (e.1, n, 1 + (-e.2).toNat, L)]

theorem rootArcs_loop (K : ℕ) : Computes ((Layout.nat.prod (Layout.int.prod (Layout.nothing ℕ))).prod
      (Layout.nat.prod .int).list) arcL.list (fun x => x.2.flatMap (rootArcs x.1.1 x.1.2.1))
      (fun x => ∀ e ∈ x.2, e.2.natAbs ≤ 2 ^ (K * (x.1.2.2 + 1))) (fun x => x.1.2.2)
      (fun x => (x.2.map fun _ => 1 + 1).sum) := by
  set A := (Layout.nat.prod (Layout.int.prod (Layout.nothing ℕ))).prod
    (arcL.chain.prod (Layout.nat.prod .int))
  let dom : (ℕ × ℤ × ℕ) × ℕ × ℤ → Prop := fun x => x.2.2.natAbs ≤ 2 ^ (K * (x.1.2.2 + 1))
  let dom' : (ℕ × ℤ × ℕ) × List Arc × ℕ × ℤ → Prop := fun x => dom (x.1, x.2.2)
  have hid := TreeFast.id A dom' (fun x => x.1.2.2)
  have hn : TreeFast A .nat _ dom' (fun x => x.1.2.2) := hid.fst.fst
  have hL : TreeFast A .int _ dom' (fun x => x.1.2.2) := hid.fst.snd.fst
  have hv : TreeFast A .nat _ dom' (fun x => x.1.2.2) := hid.snd.snd.fst
  have hd : IntNum A (fun x => x.2.2.2) dom' (fun x => x.1.2.2) (fun _ => 0) K :=
    ⟨hid.snd.snd.snd, fun x hx => hx⟩
  have h1 := pr hn (pr hv (pr ((Num.const 1).add hd.toNat).prog hL))
  have h2 := pr hv (pr hn (pr ((Num.const 1).add hd.neg.toNat).prog hL))
  have hpush := Computes.push arcL (fun _ => 0)
  have h3 := fast (F := fun x => (_, _)) hpush (pr h2 (fast (F := fun x => (_, _)) hpush
    (pr h1 hid.snd.fst) fun _ _ => trivial)) fun _ _ => trivial
  exact Computes.collect (g := fun x : (ℕ × ℤ × ℕ) × ℕ × ℤ => rootArcs x.1.1 x.1.2.1 x.2) (dom := dom)
    (size := fun x => x.2.2) (t := fun _ => 1)
    (h3.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => Nat.zero_le _)
    fun _ _ => le_rfl

end PrepareProgram

end MinCostFlowRandomizedNearLinear
