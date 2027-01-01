module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Raw
public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_7.Network

/-!
# The numbers of the nodes (for Lemma 8.7)

We show that `path v` lists the nodes of the split network that contain `v`, from the smallest one to the
top, and that `par` and `top` are the parent of a node and the top of a vertex.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

theorem getD_of_lt {Y : Type*} {l : List Y} {i : ℕ} {d : Y} (hn : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; rfl

theorem ssub_irrefl {Y : Type*} {C : Finset Y} (h : C ⊂ C) : False := h.2 h.1

namespace Raw

variable {X : Raw}

/-! ### The least vertices -/

/-- `v` and `u` are in the same candidate and in the same blocks of the partitions in `ps`. -/
def Same (X : Raw) (ps : List (List ℕ)) (v u : ℕ) : Prop :=
  X.cnd v = X.cnd u ∧ ∀ p ∈ ps, p.getD v 0 = p.getD u 0

theorem key_eq_iff {c p : List ℕ} {v u : ℕ} (hv : p.getD v 0 < 2 ^ X.κ) (hu : p.getD u 0 < 2 ^ X.κ) :
    X.key c p v = X.key c p u ↔ c.getD v 0 = c.getD u 0 ∧ p.getD v 0 = p.getD u 0 := by
  unfold key
  generalize p.getD v 0 = a at *
  generalize p.getD u 0 = b at *
  generalize c.getD v 0 = c1 at *
  generalize c.getD u 0 = c2 at *
  constructor
  · intro h
    have h1 := congrArg (· / 2 ^ X.κ) h
    rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hv, Nat.mul_comm c2,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hu] at h1
    have h2 : c1 = c2 := by omega
    subst h2
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The first entry of a list of numbers in increasing order is its least entry. -/
theorem getD_zero_filter_range {n : ℕ} {P : ℕ → Bool} {v : ℕ} (hv : v < n) (hP : P v = true) :
    let x := ((List.range n).filter P).getD 0 0
    x < n ∧ P x = true ∧ ∀ u < n, P u = true → x ≤ u := by
  intro x
  have hmem : v ∈ (List.range n).filter P := List.mem_filter.2 ⟨List.mem_range.2 hv, hP⟩
  have hsort : ((List.range n).filter P).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  cases hl : (List.range n).filter P with
  | nil => rw [hl] at hmem; exact absurd hmem List.not_mem_nil
  | cons a l =>
    have hx : x = a := by simp only [x, hl]; rfl
    have ha : a ∈ (List.range n).filter P := by rw [hl]; exact List.mem_cons_self
    rw [hl, List.pairwise_cons] at hsort
    rw [hx]
    refine ⟨List.mem_range.1 (List.mem_filter.1 ha).1, (List.mem_filter.1 ha).2, fun u hu hPu => ?_⟩
    have h1 : u ∈ (List.range n).filter P := List.mem_filter.2 ⟨List.mem_range.2 hu, hPu⟩
    rw [hl] at h1
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact le_rfl
    · exact (hsort.1 u h1).le

theorem leadsOf_spec (hn : X.n ≤ 2 ^ X.κ) (ps : List (List ℕ))
    (hps : ∀ p ∈ ps, ∀ v < X.n, p.getD v 0 < X.n) :
    (∀ v < X.n, ∀ u < X.n, ((X.leadsOf ps).headD X.cand).getD v 0 = ((X.leadsOf ps).headD X.cand).getD u 0 ↔
      X.Same ps v u) ∧
    (ps ≠ [] → ∀ v < X.n, ((X.leadsOf ps).headD []).getD v 0 < X.n ∧
      X.Same ps v (((X.leadsOf ps).headD []).getD v 0) ∧
      ∀ u < X.n, X.Same ps v u → ((X.leadsOf ps).headD []).getD v 0 ≤ u) := by
  induction ps with
  | nil => exact ⟨fun v _ u _ => by simp [leadsOf, Same, cnd], fun h => absurd rfl h⟩
  | cons p ps ih =>
    have ih := (ih fun q hq => hps q (List.mem_cons_of_mem _ hq)).1
    have hp := hps p List.mem_cons_self
    set c := (X.leadsOf ps).headD X.cand
    have hkey : ∀ v < X.n, ∀ u < X.n, X.key c p u = X.key c p v ↔ X.Same (p :: ps) v u := fun v hv u hu => by
      rw [key_eq_iff ((hp u hu).trans_le hn) ((hp v hv).trans_le hn), ih u hu v hv]
      unfold Same
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1.symm, h3.symm, fun q hq => (h2 q hq).symm⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1.symm, fun q hq => (h3 q hq).symm⟩, h2.symm⟩
    have hval : ∀ v < X.n, (tab X.n (X.refine c p)).getD v 0 = X.refine c p v := fun v hv => getD_tab _ _ hv
    have hspec : ∀ v < X.n, X.refine c p v < X.n ∧ X.Same (p :: ps) v (X.refine c p v) ∧
        ∀ u < X.n, X.Same (p :: ps) v u → X.refine c p v ≤ u := fun v hv => by
      obtain ⟨h1, h2, h3⟩ := getD_zero_filter_range (P := fun u => decide (X.key c p u = X.key c p v)) hv (by simp)
      refine ⟨h1, (hkey v hv _ h1).1 (by simpa using h2), fun u hu h => h3 u hu ?_⟩
      simpa using (hkey v hv u hu).2 h
    change (∀ v < X.n, ∀ u < X.n, (tab X.n (X.refine c p)).getD v 0 = (tab X.n (X.refine c p)).getD u 0 ↔ _) ∧
      (_ → ∀ v < X.n, (tab X.n (X.refine c p)).getD v 0 < X.n ∧ X.Same (p :: ps) v ((tab X.n (X.refine c p)).getD v 0) ∧
        ∀ u < X.n, X.Same (p :: ps) v u → (tab X.n (X.refine c p)).getD v 0 ≤ u)
    refine ⟨fun v hv u hu => ?_, fun _ v hv => by rw [hval v hv]; exact hspec v hv⟩
    rw [hval v hv, hval u hu]
    constructor
    · intro h
      have h1 := (hspec v hv).2.1
      have h2 := (hspec u hu).2.1
      rw [← h] at h2
      exact ⟨h1.1.trans h2.1.symm, fun q hq => (h1.2 q hq).trans (h2.2 q hq).symm⟩
    · intro h
      unfold refine
      rw [(hkey u hu v hv).2 ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩]

theorem leadsOf_getD (ps : List (List ℕ)) {a : ℕ} (ha : a < ps.length) :
    (X.leadsOf ps).getD a [] = (X.leadsOf (ps.drop a)).headD [] := by
  induction ps generalizing a with
  | nil => exact absurd ha (Nat.not_lt_zero a)
  | cons p ps ih =>
    cases a with
    | zero => rfl
    | succ a =>
      rw [List.drop_succ_cons, ← ih (Nat.lt_of_succ_lt_succ ha)]
      rfl

end Raw

variable {X : Raw} {H : CutGraph (Fin X.n) (Fin X.m)} {S : SplitData (Fin X.n)}

namespace Agrees

theorem n_le (hA : Agrees X H S) : X.n ≤ 2 ^ X.κ := by
  have h := CutGraph.size_add_W_le hA.hH
  unfold CutGraph.size at h
  rw [Fintype.card_fin] at h
  rw [hA.κ_eq]
  omega

theorem n_pos (hA : Agrees X H S) : 0 < X.n := by
  have := hA.hH.two_le
  rw [Fintype.card_fin] at this
  omega

theorem i_pos (hA : Agrees X H S) : 0 < X.parts.length := by
  rw [hA.parts_length]; exact hA.hS.i_range.1

theorem getD_lt {l : List ℕ} (hl : ∀ v ∈ l, v < X.n) (hA : Agrees X H S) (v : ℕ) : l.getD v 0 < X.n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[v]? with
  | none => exact hA.n_pos
  | some a => exact hl a (List.mem_of_getElem? h)

/-- The least vertex: what it means, for `a < i`. -/
theorem lead_spec (hA : Agrees X H S) {a : ℕ} (ha : a < X.parts.length) :
    (∀ v < X.n, ∀ u < X.n, X.lead a v = X.lead a u ↔ X.Same (X.parts.drop a) v u) ∧
    ∀ v < X.n, X.lead a v < X.n ∧ X.Same (X.parts.drop a) v (X.lead a v) ∧
      ∀ u < X.n, X.Same (X.parts.drop a) v u → X.lead a v ≤ u := by
  have hne : X.parts.drop a ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨h1, h2⟩ := Raw.leadsOf_spec (X := X) hA.n_le (X.parts.drop a)
    fun p hp v _ => getD_lt (hA.part_lt p (List.mem_of_mem_drop hp)) hA v
  have h3 : ∀ d, (X.leadsOf (X.parts.drop a)).headD d = (X.leadsOf (X.parts.drop a)).headD [] := fun d => by
    cases h : X.parts.drop a with
    | nil => exact absurd h hne
    | cons p ps => rfl
  rw [h3] at h1
  have h4 : ∀ v, X.lead a v = ((X.leadsOf (X.parts.drop a)).headD []).getD v 0 := fun v => by
    unfold Raw.lead; rw [Raw.leadsOf_getD _ ha]
  simp only [h4]
  exact ⟨h1, h2 hne⟩

theorem lead_lt (hA : Agrees X H S) {a v : ℕ} (ha : a < X.parts.length) (hv : v < X.n) : X.lead a v < X.n :=
  ((hA.lead_spec ha).2 v hv).1

theorem lead_lead (hA : Agrees X H S) {a v : ℕ} (ha : a < X.parts.length) (hv : v < X.n) :
    X.lead a (X.lead a v) = X.lead a v :=
  (((hA.lead_spec ha).1 v hv _ (hA.lead_lt ha hv)).2 ((hA.lead_spec ha).2 v hv).2.1).symm

theorem lead_le (hA : Agrees X H S) {a v u : ℕ} (ha : a < X.parts.length) (hv : v < X.n) (hu : u < X.n)
    (h : X.lead a u = X.lead a v) : X.lead a v ≤ u :=
  ((hA.lead_spec ha).2 v hv).2.2 u hu (((hA.lead_spec ha).1 v hv u hu).1 h.symm)

theorem lead_mono (hA : Agrees X H S) {a a' v u : ℕ} (haa : a ≤ a') (ha : a' < X.parts.length) (hv : v < X.n)
    (hu : u < X.n) (h : X.lead a u = X.lead a v) : X.lead a' u = X.lead a' v := by
  have h1 := ((hA.lead_spec (haa.trans_lt ha)).1 u hu v hv).1 h
  refine ((hA.lead_spec ha).1 u hu v hv).2 ⟨h1.1, fun p hp => h1.2 p ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le haa
  rw [← List.drop_drop] at hp
  exact List.mem_of_mem_drop hp

/-- The nodes at level `a + 1`. -/
theorem mem_cls_iff (hA : Agrees X H S) {a : ℕ} (ha : a < X.parts.length) (v u : Fin X.n) :
    u ∈ S.cls (a + 1) v ↔ X.lead a u = X.lead a v := by
  rw [SplitData.mem_cls, eq_comm, (hA.lead_spec ha).1 v v.2 u u.2, hA.cnd_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    rw [List.length_drop] at hj
    have h3 := h1 (a + j + 1) (by omega) (by rw [← hA.parts_length]; omega)
    rw [hA.prt_iff _ (by rw [← hA.parts_length]; omega)] at h3
    unfold Raw.prt at h3
    rw [getD_of_lt (l := X.parts) (hn := by omega)] at h3
    rwa [List.getElem_drop]
  · rintro ⟨h1, h2⟩
    refine ⟨fun l h3 h4 => ?_, h1⟩
    obtain ⟨b, rfl⟩ : ∃ b, l = b + 1 := ⟨l - 1, by omega⟩
    rw [← hA.parts_length] at h4
    rw [hA.prt_iff _ (by rw [← hA.parts_length]; omega)]
    unfold Raw.prt
    rw [getD_of_lt (l := X.parts) (hn := by omega)]
    refine h2 _ (List.mem_iff_getElem.2 ⟨b - a, by rw [List.length_drop]; omega, ?_⟩)
    rw [List.getElem_drop]
    congr 1; omega

theorem lead_zero (hA : Agrees X H S) {v : ℕ} (hv : v < X.n) : X.lead 0 v = v := by
  have h1 := hA.lead_lt hA.i_pos hv
  have h2 := (hA.mem_cls_iff hA.i_pos ⟨v, hv⟩ ⟨_, h1⟩).2 (hA.lead_lead hA.i_pos hv)
  have h3 := (S.mem_cls.1 h2).1 1 le_rfl hA.hS.i_range.1
  rw [hA.hS.bot] at h3
  exact (congrArg Fin.val (h3 : (⟨v, hv⟩ : Fin X.n) = _)).symm

/-! ### New nodes -/

theorem mem_heads {a v u : ℕ} : u ∈ X.heads a v ↔ u < X.n ∧ X.lead a u = u ∧ X.lead (a + 1) u = X.lead (a + 1) v := by
  unfold Raw.heads
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  tauto

theorem heads_sorted (a v : ℕ) : (X.heads a v).Pairwise (· < ·) :=
  (List.pairwise_lt_range.filter _).filter _

theorem newId_congr {a v v' : ℕ} (h : X.lead (a + 1) v = X.lead (a + 1) v') : X.newId a v = X.newId a v' := by
  unfold Raw.newId Raw.heads; rw [h]

/-- A new node: its number tells the second child. -/
theorem newId_spec (hA : Agrees X H S) {a v : ℕ} (ha : a + 1 < X.parts.length) (_hv : v < X.n)
    (h : 0 < X.newId a v) : ∃ u, X.newId a v = X.n + u ∧ u < X.n ∧ X.lead a u = u ∧
      X.lead (a + 1) u = X.lead (a + 1) v ∧ X.lead (a + 1) u < u := by
  have hl : 1 < (X.heads a v).length := by
    by_contra hl
    unfold Raw.newId at h
    rw [ite_eq_right hl] at h
    exact lt_irrefl _ h
  unfold Raw.newId
  rw [ite_eq_left hl]
  refine ⟨_, rfl, ?_⟩
  rw [getD_of_lt (hn := hl)]
  have h1 := mem_heads.1 (List.getElem_mem hl)
  have h0 := mem_heads.1 (List.getElem_mem (Nat.lt_trans Nat.zero_lt_one hl))
  have h2 := List.pairwise_iff_getElem.1 (heads_sorted (X := X) a v) 0 1 (Nat.lt_trans Nat.zero_lt_one hl) hl Nat.zero_lt_one
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
  exact (hA.lead_le ha h1.1 h0.1 (h0.2.2.trans h1.2.2.symm)).trans_lt h2

/-- If there is no new node, then the node is already a node of the level below. -/
theorem same_of_newId (hA : Agrees X H S) {a v u : ℕ} (ha : a + 1 < X.parts.length) (hv : v < X.n) (hu : u < X.n)
    (h : X.newId a v = 0) (huv : X.lead (a + 1) u = X.lead (a + 1) v) : X.lead a u = X.lead a v := by
  have ha' : a < X.parts.length := by omega
  have hl : (X.heads a v).length ≤ 1 := by
    unfold Raw.newId at h
    split_ifs at h with hl
    · have := hA.n_pos; omega
    · omega
  have hmem : ∀ x < X.n, X.lead (a + 1) x = X.lead (a + 1) v → X.lead a x ∈ X.heads a v := fun x hx h' =>
    mem_heads.2 ⟨hA.lead_lt ha' hx, hA.lead_lead ha' hx,
      (hA.lead_mono (Nat.le_succ a) ha hx (hA.lead_lt ha' hx) (hA.lead_lead ha' hx)).trans h'⟩
  have h1 := hmem u hu huv
  have h2 := hmem v hv rfl
  obtain ⟨j, hj, e1⟩ := List.mem_iff_getElem.1 h1
  obtain ⟨j', hj', e2⟩ := List.mem_iff_getElem.1 h2
  obtain rfl : j = j' := by omega
  exact e1.symm.trans e2

theorem newId_inj (hA : Agrees X H S) {a a' v v' : ℕ} (ha : a + 1 < X.parts.length) (ha' : a' + 1 < X.parts.length)
    (hv : v < X.n) (hv' : v' < X.n) (h : 0 < X.newId a v) (he : X.newId a v = X.newId a' v') :
    a = a' ∧ X.lead (a + 1) v = X.lead (a + 1) v' := by
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := hA.newId_spec ha hv h
  obtain ⟨u', g1, g2, g3, g4, g5⟩ := hA.newId_spec ha' hv' (he ▸ h)
  obtain rfl : u = u' := by omega
  -- once a vertex is not the least one of its node, this stays so
  have key : ∀ b b' : ℕ, b < b' → b' + 1 < X.parts.length → X.lead (b + 1) u < u → X.lead b' u = u → False := by
    intro b b' hbb hb' hlt heq
    have h6 : b' < X.parts.length := by omega
    have h7 := hA.lead_lt (a := b + 1) (by omega) h2
    have h8 := hA.lead_mono (a := b + 1) hbb h6 h2 h7 (hA.lead_lead (by omega) h2)
    have := hA.lead_le h6 h2 h7 h8
    omega
  rcases lt_trichotomy a a' with h6 | h6 | h6
  · exact (key a a' h6 ha' h5 g3).elim
  · subst h6; exact ⟨rfl, h4.symm.trans g4⟩
  · exact (key a' a h6 ha g5 h3).elim

/-! ### The paths -/

theorem mem_path {v x : ℕ} : x ∈ X.path v ↔ x = v ∨ ∃ a, a + 1 < X.parts.length ∧ X.newId a v = x ∧ 0 < x := by
  unfold Raw.path
  rw [List.mem_cons, List.mem_filter, mem_tab]
  simp only [decide_eq_true_eq]
  constructor
  · rintro (h | ⟨⟨a, h1, h2⟩, h3⟩)
    · exact .inl h
    · exact .inr ⟨a, by omega, h2, h3⟩
  · rintro (h | ⟨a, h1, h2, h3⟩)
    · exact .inl h
    · exact .inr ⟨⟨a, by omega, h2⟩, h3⟩

end Agrees

/-- The leaf set of the node with the number `x`. -/
def Raw.node (X : Raw) (x : ℕ) : Finset (Fin X.n) := Finset.univ.filter fun v => x ∈ X.path v

theorem Raw.mem_node {x : ℕ} {v : Fin X.n} : v ∈ X.node x ↔ x ∈ X.path v := by simp [Raw.node]

namespace Agrees

theorem newId_ge {a v : ℕ} (h : 0 < X.newId a v) : X.n ≤ X.newId a v := by
  unfold Raw.newId at *
  by_cases hl : 1 < (X.heads a v).length
  · rw [ite_eq_left hl]; omega
  · rw [ite_eq_right hl] at h; exact absurd h (lt_irrefl _)

theorem node_lt (v : Fin X.n) : X.node v = {v} := by
  ext u
  rw [Raw.mem_node, mem_path, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨a, -, h2, h3⟩)
    · exact (Fin.ext h).symm
    · have := newId_ge (h2 ▸ h3)
      have := v.2
      omega
  · rintro rfl; exact .inl rfl

theorem node_new (hA : Agrees X H S) {a : ℕ} (ha : a + 1 < X.parts.length) (v : Fin X.n) (h : 0 < X.newId a v) :
    X.node (X.newId a v) = S.cls (a + 2) v := by
  ext u
  rw [Raw.mem_node, mem_path, hA.mem_cls_iff ha]
  constructor
  · rintro (h1 | ⟨a', h1, h2, -⟩)
    · have := newId_ge h; have := u.2; omega
    · obtain ⟨rfl, h3⟩ := hA.newId_inj ha h1 v.2 u.2 h h2.symm
      exact h3.symm
  · intro h1
    exact .inr ⟨a, ha, newId_congr h1, h⟩

theorem cls_one (hA : Agrees X H S) (v : Fin X.n) : S.cls 1 v = {v} := by
  ext u
  rw [show (1 : ℕ) = 0 + 1 from rfl, hA.mem_cls_iff hA.i_pos, hA.lead_zero u.2, hA.lead_zero v.2, Finset.mem_singleton,
    Fin.ext_iff]

/-- Every node that contains `v` has a number on the path of `v`. -/
theorem exists_mem_path (hA : Agrees X H S) (v : Fin X.n) : ∀ a < X.parts.length,
    ∃ x ∈ X.path v, X.node x = S.cls (a + 1) v
  | 0, _ => ⟨v, mem_path.2 (.inl rfl), by rw [node_lt, zero_add, hA.cls_one]⟩
  | a + 1, ha => by
    rcases Nat.eq_zero_or_pos (X.newId a v) with h | h
    · obtain ⟨x, h1, h2⟩ := hA.exists_mem_path v a (by omega)
      refine ⟨x, h1, h2.trans ?_⟩
      ext u
      rw [hA.mem_cls_iff (by omega), hA.mem_cls_iff ha]
      exact ⟨fun h3 => hA.lead_mono (Nat.le_succ a) ha v.2 u.2 h3, fun h3 => hA.same_of_newId ha v.2 u.2 h h3⟩
    · exact ⟨_, mem_path.2 (.inr ⟨a, ha, rfl, h⟩), hA.node_new ha v h⟩

theorem exists_node (hA : Agrees X H S) {C : Finset (Fin X.n)} (hC : C ∈ S.nodes) {v : Fin X.n} (hv : v ∈ C) :
    ∃ x ∈ X.path v, X.node x = C := by
  obtain ⟨j, hj, rfl⟩ := SplitData.exists_eq_cls hC hv
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  exact hA.exists_mem_path v a (by rw [hA.parts_length]; omega)

theorem node_mem (hA : Agrees X H S) {x : ℕ} {v : Fin X.n} (h : x ∈ X.path v) : X.node x ∈ S.nodes := by
  rcases mem_path.1 h with rfl | ⟨a, h1, rfl, h3⟩
  · rw [node_lt, ← hA.cls_one]
    exact S.cls_mem_nodes le_rfl hA.hS.i_range.1 v
  · rw [hA.node_new h1 v h3]
    exact S.cls_mem_nodes (by omega) (by rw [← hA.parts_length]; omega) v

theorem path_lt (hA : Agrees X H S) {x : ℕ} {v : ℕ} (hv : v < X.n) (h : x ∈ X.path v) : x < 2 * X.n := by
  rcases mem_path.1 h with rfl | ⟨a, h1, rfl, h3⟩
  · omega
  · obtain ⟨u, h4, h5, -⟩ := hA.newId_spec h1 hv h3
    omega

/-- The nodes on a path get larger. -/
theorem path_chain (hA : Agrees X H S) (v : Fin X.n) : (X.path v).Pairwise fun x y => X.node x ⊂ X.node y := by
  have hnew : ∀ a, a + 1 < X.parts.length → 0 < X.newId a v → ∃ u : Fin X.n, u ∈ S.cls (a + 2) v ∧
      u ∉ S.cls (a + 1) v := fun a ha h => by
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := hA.newId_spec ha v.2 h
    have ha' : a < X.parts.length := by omega
    -- either the second child or the first one is not the node of `v`
    by_cases h6 : X.lead a u = X.lead a v
    · refine ⟨⟨X.lead (a + 1) u, by omega⟩, (hA.mem_cls_iff ha _ _).2 ?_, fun h7 => ?_⟩
      · exact (hA.lead_lead ha h2).trans h4
      · have h8 : X.lead a (X.lead (a + 1) u) = X.lead a v := (hA.mem_cls_iff ha' _ _).1 h7
        have h9 := hA.lead_le ha' h2 (hA.lead_lt ha h2) (h8.trans h6.symm)
        omega
    · exact ⟨⟨u, h2⟩, (hA.mem_cls_iff ha _ _).2 h4, fun h7 => h6 ((hA.mem_cls_iff ha' _ _).1 h7)⟩
  have hlt : ∀ a b, b ≤ a → a + 1 < X.parts.length → 0 < X.newId a v → S.cls (b + 1) v ⊂ S.cls (a + 2) v := by
    intro a b hb ha h
    obtain ⟨u, h1, h2⟩ := hnew a ha h
    refine Finset.ssubset_iff_subset_ne.2 ⟨S.cls_mono (by omega) v, fun h3 => h2 ?_⟩
    exact S.cls_mono (by omega) v (h3 ▸ h1)
  unfold Raw.path tab
  rw [List.pairwise_cons, List.pairwise_filter, List.pairwise_map]
  refine ⟨fun y hy => ?_, List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab h1 h2 => ?_⟩
  · rw [List.mem_filter] at hy
    obtain ⟨hy, h1⟩ := hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    have ha := List.mem_range.1 ha
    have h1 : 0 < X.newId a v := by simpa using h1
    rw [hA.node_new (by omega) v h1, node_lt, ← hA.cls_one]
    exact hlt a 0 (Nat.zero_le _) (by omega) h1
  · have ha := List.mem_range.1 ha
    have hb := List.mem_range.1 hb
    have h1 : 0 < X.newId a v := by simpa using h1
    have h2 : 0 < X.newId b v := by simpa using h2
    rw [hA.node_new (by omega) v h1, hA.node_new (by omega) v h2]
    exact hlt b (a + 1) (by omega) (by omega) h2

theorem path_ssubset (hA : Agrees X H S) (v : Fin X.n) {j j' : ℕ} (h : j < j') (hj' : j' < (X.path v).length) :
    X.node ((X.path v).getD j 0) ⊂ X.node ((X.path v).getD j' 0) := by
  rw [getD_of_lt (hn := h.trans hj'), getD_of_lt (hn := hj')]
  exact List.pairwise_iff_getElem.1 (hA.path_chain v) j j' (h.trans hj') hj' h

theorem path_nodup (hA : Agrees X H S) (v : Fin X.n) : (X.path v).Nodup :=
  (hA.path_chain v).imp fun h => by rintro rfl; exact (ssub_irrefl h)

/-- Different numbers belong to different nodes. -/
theorem node_inj (hA : Agrees X H S) {x x' : ℕ} {v : Fin X.n} (hv : v ∈ X.node x) (h : X.node x = X.node x') :
    x = x' := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 (Raw.mem_node.1 hv)
  obtain ⟨j', hj', e'⟩ := List.mem_iff_getElem.1 (Raw.mem_node.1 (h ▸ hv))
  have h1 := List.pairwise_iff_getElem.1 (hA.path_chain v)
  rcases lt_trichotomy j j' with h2 | h2 | h2
  · have := h1 j j' hj hj' h2
    rw [e, e', h] at this
    exact (ssub_irrefl this).elim
  · subst h2; exact e.symm.trans e'
  · have := h1 j' j hj' hj h2
    rw [e, e', h] at this
    exact (ssub_irrefl this).elim

theorem path_length_pos (v : ℕ) : 0 < (X.path v).length := by unfold Raw.path; simp

theorem path_length_le (hA : Agrees X H S) (v : ℕ) : (X.path v).length ≤ X.κ := by
  unfold Raw.path
  rw [List.length_cons]
  have h1 := List.length_filter_le (fun x => decide (0 < x)) (tab (X.parts.length - 1) fun a => X.newId a v)
  rw [length_tab] at h1
  have h2 := hA.i_pos
  have h3 := hA.hS.i_range.2
  rw [← hA.parts_length, ← hA.κ_eq] at h3
  omega

/-! ### Parents and tops -/

theorem getD_mem_path {v j : ℕ} (hj : j < (X.path v).length) : (X.path v).getD j 0 ∈ X.path v := by
  rw [getD_of_lt (hn := hj)]; exact List.getElem_mem hj

/-- The next node on a path is the parent. -/
theorem isParent_path (hA : Agrees X H S) (v : Fin X.n) {j : ℕ} (hj : j + 1 < (X.path v).length) :
    S.IsParent (X.node ((X.path v).getD (j + 1) 0)) (X.node ((X.path v).getD j 0)) := by
  have hm : (X.path v).getD j 0 ∈ X.path v := getD_mem_path (by omega)
  refine ⟨hA.node_mem hm, hA.node_mem (getD_mem_path hj), hA.path_ssubset v (Nat.lt_succ_self j) hj,
    fun C hC hlt => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hA.exists_node hC (hlt.1 (Raw.mem_node.2 hm))
  obtain ⟨j', hj', e⟩ := List.mem_iff_getElem.1 hx
  rw [← getD_of_lt (d := 0) (hn := hj')] at e
  rw [← e] at hlt ⊢
  rcases lt_or_ge j j' with h | h
  · rcases (Nat.succ_le_of_lt h).eq_or_lt with h1 | h1
    · rw [← h1]
    · exact (hA.path_ssubset v h1 hj').1
  · rcases h.eq_or_lt with rfl | h1
    · exact (ssub_irrefl hlt).elim
    · exact (ssub_irrefl (hlt.trans (hA.path_ssubset v h1 (by omega)))).elim

theorem mem_parents {c c' : ℕ} : c' ∈ X.parents c ↔
    ∃ v < X.n, ∃ j, j + 1 < (X.path v).length ∧ (X.path v).getD j 0 = c ∧ (X.path v).getD (j + 1) 0 = c' := by
  unfold Raw.parents Raw.links
  simp only [List.mem_map, List.mem_filter, List.mem_flatten, mem_tab, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨⟨l, ⟨v, hv, rfl⟩, ha⟩, h2⟩, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_tab.1 ha
    exact ⟨v, hv, j, by omega, h2, rfl⟩
  · rintro ⟨v, hv, j, hj, rfl, rfl⟩
    exact ⟨_, ⟨⟨_, ⟨v, hv, rfl⟩, mem_tab.2 ⟨j, by omega, rfl⟩⟩, rfl⟩, rfl⟩

theorem par_mem {c : ℕ} (h : X.par c ≠ c) : X.par c ∈ X.parents c := by
  unfold Raw.par at *
  cases hl : X.parents c with
  | nil => rw [hl] at h; exact absurd rfl h
  | cons a l => exact List.mem_cons_self

/-- The number `par c` belongs to the parent of the node `c`. -/
theorem par_spec (hA : Agrees X H S) {c : ℕ} (h : X.par c ≠ c) : ∃ v : Fin X.n, c ∈ X.path v ∧ X.par c ∈ X.path v ∧
    S.IsParent (X.node (X.par c)) (X.node c) := by
  obtain ⟨v, hv, j, hj, h1, h2⟩ := mem_parents.1 (par_mem h)
  have h3 := hA.isParent_path ⟨v, hv⟩ hj
  dsimp only at h3
  rw [h1, h2] at h3
  exact ⟨⟨v, hv⟩, h1 ▸ getD_mem_path (Nat.lt_of_succ_lt hj), h2 ▸ getD_mem_path hj, h3⟩

/-- Every node with a parent has the number of its parent. -/
theorem par_ne (hA : Agrees X H S) {c : ℕ} {v : Fin X.n} (hv : c ∈ X.path v) {C : Finset (Fin X.n)}
    (h : S.IsParent C (X.node c)) : X.par c ≠ c ∧ X.node (X.par c) = C := by
  obtain ⟨x, hx, rfl⟩ := hA.exists_node h.2.1 (h.2.2.1.1 (Raw.mem_node.2 hv))
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hv
  rw [← getD_of_lt (d := 0) (hn := hj)] at e
  obtain ⟨j', hj', e'⟩ := List.mem_iff_getElem.1 hx
  rw [← getD_of_lt (d := 0) (hn := hj')] at e'
  have h1 : j < j' := by
    by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with rfl | h3
    · exact h.2.2.1.ne (by rw [← e, ← e'])
    · have := hA.path_ssubset v h3 hj
      rw [e, e'] at this
      exact ssub_irrefl (this.trans h.2.2.1)
  have h2 : (X.path v).getD (j + 1) 0 ∈ X.parents c := mem_parents.2 ⟨v, v.2, j, by omega, e, rfl⟩
  have h3 : X.par c ∈ X.parents c := by
    unfold Raw.par
    cases hl : X.parents c with
    | nil => rw [hl] at h2; exact absurd h2 List.not_mem_nil
    | cons a l => exact List.mem_cons_self
  obtain ⟨v', hv', i, hi, e1, e2⟩ := mem_parents.1 h3
  have h4 := hA.isParent_path ⟨v', hv'⟩ hi
  dsimp only at h4
  rw [e1, e2] at h4
  refine ⟨fun h5 => ?_, SplitData.parent_unique h4 h⟩
  rw [h5] at h4
  exact ssub_irrefl h4.2.2.1

theorem par_ne_iff (hA : Agrees X H S) {c : ℕ} {v : Fin X.n} (hv : c ∈ X.path v) :
    X.par c ≠ c ↔ ∃ C, S.IsParent C (X.node c) :=
  ⟨fun h => ⟨_, (hA.par_spec h).choose_spec.2.2⟩, fun ⟨_, h⟩ => (hA.par_ne hv h).1⟩

theorem par_lt (hA : Agrees X H S) {c : ℕ} (h : c < 2 * X.n) : X.par c < 2 * X.n := by
  by_cases h1 : X.par c = c
  · rwa [h1]
  · obtain ⟨v, -, h2, -⟩ := hA.par_spec h1
    exact hA.path_lt v.2 h2

theorem top_mem (v : ℕ) : X.top v ∈ X.path v := getD_mem_path (by have := path_length_pos (X := X) v; omega)

theorem node_top (hA : Agrees X H S) (v : Fin X.n) : X.node (X.top v) = S.cls S.i v := by
  have h0 := hA.hS.i_range.1
  obtain ⟨x, hx, h1⟩ := hA.exists_node (S.cls_mem_nodes h0 le_rfl v) (S.self_mem_cls S.i v)
  refine le_antisymm (SplitData.subset_top (hA.node_mem (top_mem v)) (Raw.mem_node.2 (top_mem v))) ?_
  rw [← h1]
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hx
  rw [← getD_of_lt (d := 0) (hn := hj)] at e
  rw [← e]
  unfold Raw.top
  rcases (Nat.le_sub_one_of_lt hj).eq_or_lt with h2 | h2
  · rw [← h2]
  · exact (hA.path_ssubset v h2 (by omega)).1

theorem top_eq_iff (hA : Agrees X H S) (v v' : Fin X.n) : X.top v = X.top v' ↔ v' ∈ S.cls S.i v := by
  constructor
  · intro h
    rw [← hA.node_top, h, hA.node_top]
    exact S.self_mem_cls _ _
  · intro h
    refine hA.node_inj (v := v) (Raw.mem_node.2 (top_mem v)) ?_
    rw [hA.node_top, hA.node_top, S.cls_eq_of_mem h]

/-- A top has no parent. -/
theorem par_top (hA : Agrees X H S) (v : Fin X.n) : X.par (X.top v) = X.top v := by
  by_contra h
  obtain ⟨w, h1, h2, h3⟩ := hA.par_spec h
  have h4 := SplitData.subset_top h3.2.1 (h3.2.2.1.1 (Raw.mem_node.2 (top_mem v)))
  rw [← hA.node_top] at h4
  exact h3.2.2.1.2 h4

/-- A node without a parent is the top of its vertices. -/
theorem eq_top (hA : Agrees X H S) {c : ℕ} {v : Fin X.n} (hv : c ∈ X.path v) (h : X.par c = c) : c = X.top v := by
  refine hA.node_inj (v := v) (Raw.mem_node.2 hv) ?_
  rw [hA.node_top]
  exact SplitData.eq_top_of_no_parent (hA.node_mem hv) (fun hp => (hA.par_ne_iff hv).2 hp h) (Raw.mem_node.2 hv)

end Agrees

end SplitProgram

end MinCostFlowRandomizedNearLinear
