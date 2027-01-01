module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Duplicate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import MinCostFlowRandomizedNearLinear.Statement.Problem

/-!
# Walks in the auxiliary graph (proof of Lemma 4.9)

The auxiliary graph of the proof has the vertices of a graph `G`. Each edge `e = p v` gives an arc
`(e, true)` from `p` to `v` of length `c e`. If `Q e` holds, it also gives an arc `(e, false)` from
`v` to `p` of length `-(c e)`. In the proof `c = η + y` and `Q e` says that `y_e > 0`.

If no simple cycle has negative length, then there are least walk lengths, and they are prices.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Lemma4_9

variable {W F : Type*} (G : DirectedMultigraph W F) (c : F → ℝ) (Q : F → Prop)

/-- The vertex where an auxiliary arc starts. -/
def tail (a : F × Bool) : W := if a.2 then G.src a.1 else G.tgt a.1

/-- The vertex where an auxiliary arc ends. -/
def head (a : F × Bool) : W := if a.2 then G.tgt a.1 else G.src a.1

/-- The length of an auxiliary arc. -/
def len (a : F × Bool) : ℝ := if a.2 then c a.1 else -c a.1

/-- The list `l` of auxiliary arcs is a walk from `u` to `v`. -/
def IsWalk : W → List (F × Bool) → W → Prop
  | u, [], v => u = v
  | u, a :: l, v => tail G a = u ∧ (a.2 = false → Q a.1) ∧ IsWalk (head G a) l v

variable {G c Q}

theorem isWalk_append {u v : W} {l₁ l₂ : List (F × Bool)} :
    IsWalk G Q u (l₁ ++ l₂) v ↔ ∃ x, IsWalk G Q u l₁ x ∧ IsWalk G Q x l₂ v := by
  induction l₁ generalizing u with
  | nil => simp [IsWalk]
  | cons a l ih => simp only [List.cons_append, IsWalk, ih]; grind

/-- A walk that visits a vertex twice contains a closed walk. -/
theorem exists_split {u v : W} {l : List (F × Bool)} (hl : IsWalk G Q u l v)
    (h : ¬ (l.map (tail G)).Nodup) :
    ∃ l₁ l₂ l₃ x, l = l₁ ++ (l₂ ++ l₃) ∧ l₂ ≠ [] ∧ l₃ ≠ [] ∧
      IsWalk G Q u l₁ x ∧ IsWalk G Q x l₂ x ∧ IsWalk G Q x l₃ v := by
  induction l generalizing u with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := hl
    by_cases hd : (l.map (tail G)).Nodup
    · have hm : tail G a ∈ l.map (tail G) := by
        by_contra hm
        exact h (by simpa using ⟨by simpa using hm, hd⟩)
      obtain ⟨b, hb, hab⟩ := List.mem_map.1 hm
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
      obtain ⟨x, h4, h5⟩ := isWalk_append.1 h3
      have hx : x = u := by rw [← h1, ← hab]; exact h5.1.symm
      subst hx
      exact ⟨[], a :: s, b :: t, x, by simp, by simp, by simp, rfl, ⟨h1, h2, h4⟩, h5⟩
    · obtain ⟨l₁, l₂, l₃, x, rfl, h4, h5, h6, h7, h8⟩ := ih h3 hd
      exact ⟨a :: l₁, l₂, l₃, x, by simp, h4, h5, ⟨h1, h2, h6⟩, h7, h8⟩

/-- Every closed walk splits into simple cycles. So if no simple cycle has negative length, then no
closed walk has negative length. -/
theorem closed_nonneg
    (hs : ∀ u l, IsWalk G Q u l u → (l.map (tail G)).Nodup → 0 ≤ (l.map (len c)).sum)
    (u : W) (l : List (F × Bool)) (hl : IsWalk G Q u l u) : 0 ≤ (l.map (len c)).sum := by
  induction hn : l.length using Nat.strong_induction_on generalizing u l with
  | _ n ih =>
    by_cases hd : (l.map (tail G)).Nodup
    · exact hs u l hl hd
    · obtain ⟨l₁, l₂, l₃, x, rfl, h2, h3, w1, w2, w3⟩ := exists_split hl hd
      have p2 := List.length_pos_iff.2 h2
      have p3 := List.length_pos_iff.2 h3
      simp only [List.length_append] at hn
      have e1 := ih _ (by omega) x l₂ w2 rfl
      have e2 := ih _ (by simp only [List.length_append]; omega) u (l₁ ++ l₃)
        (isWalk_append.2 ⟨x, w1, w3⟩) rfl
      simp only [List.map_append, List.sum_append] at e2 ⊢
      linarith

/-- Removing closed walks does not increase the length. So for every walk there is a walk between the
same vertices that is not longer and leaves every vertex at most once. -/
theorem exists_simple
    (hc : ∀ u l, IsWalk G Q u l u → 0 ≤ (l.map (len c)).sum)
    (u v : W) (l : List (F × Bool)) (hl : IsWalk G Q u l v) :
    ∃ l', IsWalk G Q u l' v ∧ (l'.map (tail G)).Nodup ∧
      (l'.map (len c)).sum ≤ (l.map (len c)).sum := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hd : (l.map (tail G)).Nodup
    · exact ⟨l, hl, hd, le_rfl⟩
    · obtain ⟨l₁, l₂, l₃, x, rfl, h2, h3, w1, w2, w3⟩ := exists_split hl hd
      have p2 := List.length_pos_iff.2 h2
      simp only [List.length_append] at hn
      obtain ⟨l', w, hd', hle⟩ := ih _ (by simp only [List.length_append]; omega) (l₁ ++ l₃)
        (isWalk_append.2 ⟨x, w1, w3⟩) rfl
      refine ⟨l', w, hd', ?_⟩
      have := hc x l₂ w2
      simp only [List.map_append, List.sum_append] at hle ⊢
      linarith

/-- If no closed walk has negative length, then for each vertex `v` there is a least length of a walk
that ends at `v` and starts at any vertex. It is attained since there are finitely many walks that
leave every vertex at most once. -/
theorem exists_least [Finite F]
    (hc : ∀ u l, IsWalk G Q u l u → 0 ≤ (l.map (len c)).sum) (v : W) :
    ∃ m : ℝ, (∃ u l, IsWalk G Q u l v ∧ (l.map (len c)).sum = m) ∧
      ∀ u l, IsWalk G Q u l v → m ≤ (l.map (len c)).sum := by
  classical
  have := Fintype.ofFinite F
  let S : Set (List (F × Bool)) := {l | (∃ u, IsWalk G Q u l v) ∧ (l.map (tail G)).Nodup}
  have hS : S.Finite := by
    have hfin : {l : List (F × Bool) | l.Nodup}.Finite :=
      Set.finite_coe_iff.1 (inferInstanceAs (Finite {l : List (F × Bool) // l.Nodup}))
    apply hfin.subset
    exact fun l hl => List.Nodup.of_map _ hl.2
  obtain ⟨l, hl, hmin⟩ := hS.exists_minimalFor (fun l => (l.map (len c)).sum) S
    ⟨[], ⟨v, rfl⟩, by simp⟩
  obtain ⟨⟨u, w⟩, hd⟩ := hl
  refine ⟨_, ⟨u, l, w, rfl⟩, fun u' l' w' => ?_⟩
  obtain ⟨l'', w'', hd'', hle⟩ := exists_simple hc u' v l' w'
  rcases le_total ((l.map (len c)).sum) ((l''.map (len c)).sum) with h | h
  · exact h.trans hle
  · exact (hmin ⟨⟨u', w''⟩, hd''⟩ h).trans hle

/-- The least walk lengths are prices `P` with `P v ≤ P p + c e` for every edge `e = p v`, and with
equality if `Q e` holds. -/
theorem exists_prices [Finite F]
    (hs : ∀ u l, IsWalk G Q u l u → (l.map (tail G)).Nodup → 0 ≤ (l.map (len c)).sum) :
    ∃ P : W → ℝ, (∀ e, P (G.tgt e) ≤ P (G.src e) + c e) ∧
      ∀ e, Q e → P (G.src e) ≤ P (G.tgt e) - c e := by
  choose P hP hmin using exists_least (closed_nonneg hs)
  have step : ∀ a : F × Bool, (a.2 = false → Q a.1) → P (head G a) ≤ P (tail G a) + len c a := by
    intro a ha
    obtain ⟨u, l, w, hl⟩ := hP (tail G a)
    have h := hmin (head G a) u (l ++ [a]) (isWalk_append.2 ⟨_, w, rfl, ha, rfl⟩)
    simpa [hl] using h
  refine ⟨P, fun e => ?_, fun e he => ?_⟩
  · simpa [head, tail, len] using step (e, true) (by simp)
  · simpa [head, tail, len, sub_eq_add_neg] using step (e, false) fun _ => he

/-- If a simple cycle uses both arcs of one edge, then it consists of these two arcs, so its length
is zero. -/
theorem length_eq_zero_of_both {u : W} {l : List (F × Bool)} (hl : IsWalk G Q u l u)
    (hd : (l.map (tail G)).Nodup) {e : F} (h1 : (e, true) ∈ l) (h2 : (e, false) ∈ l) :
    (l.map (len c)).sum = 0 := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h1
  -- Start the cycle with the arc `(e, true)`.
  obtain ⟨x, w1, hx, hq, w2⟩ := isWalk_append.1 hl
  have w : IsWalk G Q (G.tgt e) (t ++ s) (G.src e) := by
    have hx' : x = G.src e := by rw [← hx]; simp [tail]
    rw [← hx']
    exact isWalk_append.2 ⟨u, by simpa [head] using w2, w1⟩
  have hperm : (s ++ (e, true) :: t).Perm ((e, true) :: (t ++ s)) := by
    simpa using List.perm_append_comm (l₁ := s) (l₂ := (e, true) :: t)
  have hd' := (hperm.map (tail G)).nodup_iff.1 hd
  have h2' : (e, false) ∈ t ++ s := by
    have := hperm.mem_iff.1 h2
    simpa using this
  rw [(hperm.map (len c)).sum_eq]
  generalize t ++ s = r at w hd' h2'
  -- The next arc leaves the head of `e`, as `(e, false)` does. So it is `(e, false)`.
  rw [List.map_cons, List.nodup_cons] at hd'
  cases r with
  | nil => simp at h2'
  | cons b r =>
    obtain ⟨hb, -, w3⟩ := w
    have hbe : b = (e, false) := by
      apply List.inj_on_of_nodup_map hd'.2 List.mem_cons_self h2'
      rw [hb]
      simp [tail]
    subst hbe
    -- Now the walk is back at the tail of `e`, and no other arc leaves this vertex.
    cases r with
    | nil => simp [len]
    | cons a r =>
      exfalso
      apply hd'.1
      have ha : tail G a = tail G (e, true) := by
        rw [w3.1]
        simp [head, tail]
      simp [ha]

open Classical in
/-- The vector `ξ` on the edges that is `1` on edges used forward, `-1` on edges used backward, and
`0` elsewhere. -/
noncomputable def usage (l : List (F × Bool)) (e : F) : ℝ :=
  if (e, true) ∈ l then 1 else if (e, false) ∈ l then -1 else 0

theorem mem_of_usage_neg {l : List (F × Bool)} {e : F} (h : usage l e < 0) : (e, false) ∈ l := by
  unfold usage at h
  split_ifs at h with h1 h2
  · norm_num at h
  · exact h2
  · norm_num at h

/-- A walk uses an edge backward only if the auxiliary graph has this arc. -/
theorem IsWalk.of_mem_false {u v : W} {l : List (F × Bool)} (hl : IsWalk G Q u l v) {e : F}
    (h : (e, false) ∈ l) : Q e := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  obtain ⟨x, -, -, h2, -⟩ := isWalk_append.1 hl
  exact h2 rfl

/-- For a simple cycle that uses no edge in both directions, a sum over the arcs of the cycle is a
sum over the edges with the weights `ξ`. -/
theorem sum_usage [Fintype F] {l : List (F × Bool)} (hd : l.Nodup)
    (hb : ∀ e, ¬ ((e, true) ∈ l ∧ (e, false) ∈ l)) (φ : F → ℝ) :
    ∑ e, usage l e * φ e = (l.map (len φ)).sum := by
  classical
  have h1 : (l.map (len φ)).sum = ∑ a : F × Bool, if a ∈ l then len φ a else 0 := by
    rw [← List.sum_toFinset _ hd, ← Finset.sum_filter]
    congr 1
    ext a
    simp
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  have := hb e
  rw [Fintype.sum_bool]
  by_cases h2 : (e, true) ∈ l <;> by_cases h3 : (e, false) ∈ l <;> simp_all [usage, len]

/-- A closed walk enters each vertex as often as it leaves it. -/
theorem sum_head_sub_tail [DecidableEq W] (x : W) {u v : W} {l : List (F × Bool)}
    (hl : IsWalk G Q u l v) :
    (l.map fun a => (if x = head G a then (1 : ℝ) else 0) - if x = tail G a then 1 else 0).sum =
      (if x = v then 1 else 0) - if x = u then 1 else 0 := by
  induction l generalizing u with
  | nil => cases hl; simp
  | cons a l ih =>
    obtain ⟨h1, -, h3⟩ := hl
    rw [List.map_cons, List.sum_cons, ih h3, h1]
    ring

/-- `B ξ = 0` for a simple cycle that uses no edge in both directions. -/
theorem incidence_mulVec_usage [Fintype F] [DecidableEq W] {u : W} {l : List (F × Bool)}
    (hl : IsWalk G Q u l u) (hd : l.Nodup) (hb : ∀ e, ¬ ((e, true) ∈ l ∧ (e, false) ∈ l)) :
    Matrix.mulVec (incidence G) (usage l) = 0 := by
  funext x
  have h1 := sum_usage hd hb fun e => incidence G x e
  have h2 := sum_head_sub_tail x hl
  rw [sub_self] at h2
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h2]
  rw [Finset.sum_congr rfl fun e _ => mul_comm _ _, h1]
  congr 1
  apply List.map_congr_left
  rintro ⟨e, b⟩ -
  cases b <;> simp [len, head, tail, incidence]

end MinCostFlowRandomizedNearLinear.Lemma4_9
