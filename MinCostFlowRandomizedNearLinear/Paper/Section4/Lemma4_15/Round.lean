module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import MinCostFlowRandomizedNearLinear.Paper.Section4Defs

/-!
# One round of the Euler rounding (Lemma 4.15)

A set of arcs in which every vertex has even degree splits into closed walks that use every arc once
and ignore directions (`exists_circuits`). On each closed walk we add one unit to the arcs that are
traversed forward and subtract one from the arcs that are traversed backward, or do the opposite
(`exists_push`). One round (`round`) does this for the arcs whose amount is an odd multiple of
`2^-(j+1)`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma4_15

open Matrix

variable {W A : Type*} [DecidableEq W]

/-! ### Walks that ignore directions -/

/-- One if `x = v`, and zero otherwise. -/
def ind (x v : W) : ℕ := if x = v then 1 else 0

/-- Where a step starts. The step `(a, true)` traverses the arc `a` forward, and `(a, false)`
traverses it backward. -/
def start (G : DirectedMultigraph W A) (d : A × Bool) : W := if d.2 then G.src d.1 else G.tgt d.1

/-- Where a step ends. -/
def finish (G : DirectedMultigraph W A) (d : A × Bool) : W := if d.2 then G.tgt d.1 else G.src d.1

/-- The list of steps is a walk from `x` to `y`. -/
def IsWalk (G : DirectedMultigraph W A) : W → List (A × Bool) → W → Prop
  | x, [], y => x = y
  | x, d :: l, y => start G d = x ∧ IsWalk G (finish G d) l y

/-- The arcs of a walk. -/
def arcs (l : List (A × Bool)) : List A := l.map Prod.fst

/-- The degree of `v` in the arc set `U`, where a loop counts twice. -/
def deg (G : DirectedMultigraph W A) (U : Finset A) (v : W) : ℕ :=
  ∑ a ∈ U, (ind (G.src a) v + ind (G.tgt a) v)

/-- The degree in the arcs of a walk without repeated arcs is even, up to the two ends. -/
theorem even_deg_walk [DecidableEq A] (G : DirectedMultigraph W A) (v : W) :
    ∀ (l : List (A × Bool)) (x y : W), IsWalk G x l y → (arcs l).Nodup →
      Even (deg G (arcs l).toFinset v + ind x v + ind y v)
  | [], x, y, h, _ => by
    obtain rfl : x = y := h
    simp [arcs, deg]
  | d :: l, x, y, h, hnd => by
    obtain ⟨rfl, h2⟩ := h
    rw [arcs, List.map_cons, List.nodup_cons] at hnd
    have ih := even_deg_walk G v l _ _ h2 hnd.2
    have h3 : deg G (arcs (d :: l)).toFinset v =
        ind (G.src d.1) v + ind (G.tgt d.1) v + deg G (arcs l).toFinset v := by
      rw [arcs, List.map_cons, List.toFinset_cons, deg, Finset.sum_insert]
      · rfl
      · simpa using hnd.1
    have h4 : ind (G.src d.1) v + ind (G.tgt d.1) v =
        ind (start G d) v + ind (finish G d) v := by
      unfold start finish
      cases d.2
      · exact add_comm _ _
      · rfl
    rw [h3, h4]
    rw [Nat.even_iff] at ih ⊢
    omega

/-- Taking an arc out of `U` lowers the degrees of its two ends. -/
theorem deg_erase [DecidableEq A] (G : DirectedMultigraph W A) {U : Finset A} {a : A} (ha : a ∈ U)
    (v : W) : deg G U v = ind (G.src a) v + ind (G.tgt a) v + deg G (U.erase a) v :=
  (Finset.add_sum_erase U _ ha).symm

/-- Following unused arcs: if all degrees in `U` are even up to `x` and `y`, then a walk that starts
at `y` and always takes an unused arc of `U` can be continued until it reaches `x`. -/
theorem exists_trail [DecidableEq A] (G : DirectedMultigraph W A) (U : Finset A) :
    ∀ x y : W, (∀ v, Even (deg G U v + ind x v + ind y v)) →
      ∃ l, IsWalk G y l x ∧ (arcs l).Nodup ∧ ∀ a ∈ arcs l, a ∈ U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  intro x y hU
  by_cases hxy : y = x
  · exact ⟨[], hxy, by simp [arcs], by simp [arcs]⟩
  -- The degree of `y` is odd, so an unused arc touches `y`.
  obtain ⟨d, hd, hdy⟩ : ∃ d : A × Bool, d.1 ∈ U ∧ start G d = y := by
    by_contra hno
    push Not at hno
    have h0 : deg G U y = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have h1 := hno (a, true) ha
      have h2 := hno (a, false) ha
      simp only [start, ite_true, Bool.false_eq_true, ite_false] at h1 h2
      simp [ind, h1, h2]
    have h1 := hU y
    simp [h0, ind, Ne.symm hxy] at h1
  have hends : ∀ v, ind (G.src d.1) v + ind (G.tgt d.1) v = ind y v + ind (finish G d) v := by
    intro v
    rw [← hdy]
    unfold start finish
    cases d.2
    · exact add_comm _ _
    · rfl
  obtain ⟨l, hl, hnd, hlU⟩ := ih (U.erase d.1) (Finset.erase_ssubset hd) x (finish G d) fun v => by
    have h1 := hU v
    rw [deg_erase G hd, hends] at h1
    rw [Nat.even_iff] at h1 ⊢
    omega
  refine ⟨d :: l, ⟨hdy, hl⟩, ?_, ?_⟩
  · rw [arcs, List.map_cons, List.nodup_cons]
    exact ⟨fun h => Finset.notMem_erase _ _ (hlU _ h), hnd⟩
  · intro a ha
    rw [arcs, List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hd
    · exact Finset.mem_of_mem_erase (hlU a ha)

/-- `L` splits the arc set `U` into closed walks: every arc of `U` is used exactly once. -/
structure IsCircuits (G : DirectedMultigraph W A) (U : Finset A) (L : List (List (A × Bool))) :
    Prop where
  /-- Every walk is closed. -/
  closed : ∀ l ∈ L, ∃ x, IsWalk G x l x
  /-- No arc is used twice. -/
  nodup : (arcs L.flatten).Nodup
  /-- The arcs that are used are the arcs of `U`. -/
  mem_iff : ∀ a, a ∈ arcs L.flatten ↔ a ∈ U

/-- If every vertex has even degree in `U`, then `U` splits into closed walks. -/
theorem exists_circuits [DecidableEq A] (G : DirectedMultigraph W A) (U : Finset A)
    (hU : ∀ v, Even (deg G U v)) : ∃ L, IsCircuits G U L := by
  induction U using Finset.strongInduction with
  | H U ih =>
  obtain rfl | ⟨a, ha⟩ := U.eq_empty_or_nonempty
  · exact ⟨[], by simp, by simp [arcs], by simp [arcs]⟩
  -- Start with the arc `a` and follow unused arcs from its head back to its tail.
  obtain ⟨l, hl, hnd, hlU⟩ := exists_trail G (U.erase a) (G.src a) (G.tgt a) fun v => by
    have h1 := hU v
    rw [deg_erase G ha] at h1
    rw [Nat.even_iff] at h1 ⊢
    omega
  set c := (a, true) :: l with hc
  have hcw : IsWalk G (G.src a) c (G.src a) := ⟨rfl, hl⟩
  have hcarcs : arcs c = a :: arcs l := rfl
  have hcnd : (arcs c).Nodup := by
    rw [hcarcs, List.nodup_cons]
    exact ⟨fun h => Finset.notMem_erase _ _ (hlU _ h), hnd⟩
  have hcU : (arcs c).toFinset ⊆ U := by
    intro b hb
    rw [List.mem_toFinset, hcarcs, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ha
    · exact Finset.mem_of_mem_erase (hlU b hb)
  -- The remaining arcs still have even degrees.
  obtain ⟨L, hL⟩ := ih (U \ (arcs c).toFinset)
    (Finset.sdiff_ssubset hcU ⟨a, by simp [hcarcs]⟩) fun v => by
      have h1 : deg G (U \ (arcs c).toFinset) v + deg G (arcs c).toFinset v = deg G U v :=
        Finset.sum_sdiff hcU
      have h2 := even_deg_walk G v c _ _ hcw hcnd
      have h3 := hU v
      rw [Nat.even_iff] at h2 h3 ⊢
      omega
  have harcs : arcs (c :: L).flatten = arcs c ++ arcs L.flatten := by
    simp [arcs]
  refine ⟨c :: L, ?_, ?_, fun b => ?_⟩
  · intro l' hl'
    rcases List.mem_cons.1 hl' with rfl | h
    · exact ⟨_, hcw⟩
    · exact hL.closed l' h
  · rw [harcs, List.nodup_append']
    refine ⟨hcnd, hL.nodup, fun b hb hb' => ?_⟩
    have := (hL.mem_iff b).1 hb'
    rw [Finset.mem_sdiff, List.mem_toFinset] at this
    exact this.2 hb
  · rw [harcs, List.mem_append, hL.mem_iff, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro (h | h)
      · exact hcU (List.mem_toFinset.2 h)
      · exact h.1
    · intro h
      by_cases h' : b ∈ arcs c
      · exact .inl h'
      · exact .inr ⟨h, h'⟩

/-! ### Changing the amounts along closed walks -/

/-- The net inflow at `v` of integral amounts. -/
def net [Fintype A] (G : DirectedMultigraph W A) (m : A → ℤ) (v : W) : ℤ :=
  ∑ a, ((ind (G.tgt a) v : ℤ) - ind (G.src a) v) * m a

theorem net_add [Fintype A] (G : DirectedMultigraph W A) (m m' : A → ℤ) (v : W) :
    net G (fun a => m a + m' a) v = net G m v + net G m' v := by
  simp only [net, mul_add, Finset.sum_add_distrib]

theorem net_mul [Fintype A] (G : DirectedMultigraph W A) (σ : ℤ) (m : A → ℤ) (v : W) :
    net G (fun a => σ * m a) v = σ * net G m v := by
  simp only [net, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The change along a walk: `+1` on an arc that is traversed forward, `-1` on an arc that is
traversed backward. -/
def change [DecidableEq A] : List (A × Bool) → A → ℤ
  | [], _ => 0
  | d :: l, a => (if d.1 = a then (if d.2 then 1 else -1) else 0) + change l a

/-- Arcs that are not on the walk do not change. -/
theorem change_eq_zero [DecidableEq A] {a : A} :
    ∀ l : List (A × Bool), a ∉ arcs l → change l a = 0
  | [], _ => rfl
  | d :: l, h => by
    rw [arcs, List.map_cons, List.mem_cons, not_or] at h
    rw [change, ite_eq_right (Ne.symm h.1), change_eq_zero l h.2, add_zero]

/-- An arc that is used once changes by one unit. -/
theorem change_eq_or [DecidableEq A] {a : A} :
    ∀ l : List (A × Bool), (arcs l).Nodup → a ∈ arcs l → change l a = 1 ∨ change l a = -1
  | [], _, h => by simp [arcs] at h
  | d :: l, hnd, h => by
    rw [arcs, List.map_cons, List.nodup_cons] at hnd
    rw [arcs, List.map_cons, List.mem_cons] at h
    by_cases hd : d.1 = a
    · rw [change, ite_eq_left hd, change_eq_zero l (hd ▸ hnd.1), add_zero]
      cases d.2 <;> simp
    · rw [change, ite_eq_right hd, zero_add]
      exact change_eq_or l hnd.2 (h.resolve_left (Ne.symm hd))

/-- The change along a walk from `x` to `y` moves one unit from `x` to `y`. -/
theorem net_change [Fintype A] [DecidableEq A] (G : DirectedMultigraph W A) (v : W) :
    ∀ (l : List (A × Bool)) (x y : W), IsWalk G x l y →
      net G (change l) v = (ind y v : ℤ) - ind x v
  | [], x, y, h => by
    obtain rfl : x = y := h
    simp [net, change]
  | d :: l, x, y, h => by
    obtain ⟨rfl, h2⟩ := h
    have h3 : net G (fun a => if d.1 = a then (if d.2 then (1 : ℤ) else -1) else 0) v =
        (ind (finish G d) v : ℤ) - ind (start G d) v := by
      simp only [net, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      unfold start finish
      cases d.2 <;> simp
    have h4 := net_add G (fun a => if d.1 = a then (if d.2 then (1 : ℤ) else -1) else 0)
      (change l) v
    rw [h3, net_change G v l _ _ h2] at h4
    refine Eq.trans h4 ?_
    ring

/-- On each closed walk we choose the direction of the change that does not increase the total amount
on the arcs of `T`. All net inflows stay the same. -/
theorem exists_push [Fintype A] [DecidableEq A] (G : DirectedMultigraph W A) (T : Finset A) :
    ∀ L : List (List (A × Bool)), (∀ l ∈ L, ∃ x, IsWalk G x l x) → (arcs L.flatten).Nodup →
      ∃ δ : A → ℤ, (∀ a ∈ arcs L.flatten, δ a = 1 ∨ δ a = -1) ∧ (∀ a ∉ arcs L.flatten, δ a = 0) ∧
        (∀ v, net G δ v = 0) ∧ ∑ a ∈ T, δ a ≤ 0
  | [], _, _ => ⟨fun _ => 0, by simp [arcs], by simp, by simp [net], by simp⟩
  | l :: L, hcl, hnd => by
    have harcs : arcs (l :: L).flatten = arcs l ++ arcs L.flatten := by simp [arcs]
    rw [harcs, List.nodup_append'] at hnd
    obtain ⟨hnd1, hnd2, hdis⟩ := hnd
    obtain ⟨δ, h1, h2, h3, h4⟩ := exists_push G T L
      (fun l' h => hcl l' (List.mem_cons_of_mem _ h)) hnd2
    obtain ⟨x, hx⟩ := hcl l List.mem_cons_self
    -- The two changes of the total on `T` are negatives of each other.
    obtain ⟨σ, hσ, hσT⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * ∑ a ∈ T, change l a ≤ 0 := by
      rcases le_total (∑ a ∈ T, change l a) 0 with h | h
      · exact ⟨1, .inl rfl, by linarith⟩
      · exact ⟨-1, .inr rfl, by linarith⟩
    refine ⟨fun a => σ * change l a + δ a, fun a ha => ?_, fun a ha => ?_, fun v => ?_, ?_⟩
    · beta_reduce
      rw [harcs, List.mem_append] at ha
      rcases ha with ha | ha
      · rw [h2 a fun h => hdis ha h]
        rcases hσ with rfl | rfl <;> rcases change_eq_or l hnd1 ha with h | h <;> simp [h]
      · rw [change_eq_zero l fun h => hdis h ha]
        simpa using h1 a ha
    · beta_reduce
      rw [harcs, List.mem_append, not_or] at ha
      rw [change_eq_zero l ha.1, h2 a ha.2, mul_zero, add_zero]
    · rw [net_add, net_mul, net_change G v l x x hx, h3 v, sub_self, mul_zero, add_zero]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_nonpos hσT h4

/-! ### One round -/

/-- If all net inflows are even, then every vertex has even degree in the set of the arcs with an odd
amount: each arc of this set that is no loop changes the parity. -/
theorem even_deg_odd [Fintype A] (G : DirectedMultigraph W A) (m : A → ℤ) (v : W)
    (h : Even (net G m v)) : Even (deg G (Finset.univ.filter fun a => Odd (m a)) v) := by
  have h1 : Even ((deg G (Finset.univ.filter fun a => Odd (m a)) v : ℤ) - net G m v) := by
    rw [deg, net, Finset.sum_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun a _ => ?_
    rcases Int.even_or_odd (m a) with hm | hm
    · rw [ite_eq_right (Int.not_odd_iff_even.2 hm), Nat.cast_zero, zero_sub, even_neg]
      exact hm.mul_left _
    · rw [ite_eq_left hm]
      obtain ⟨t, ht⟩ := hm
      refine ⟨ind (G.src a) v * (t + 1) - ind (G.tgt a) v * t, ?_⟩
      rw [ht]
      push_cast
      ring
  have h2 := h1.add h
  rw [sub_add_cancel] at h2
  exact_mod_cast h2

/-- The net inflow of amounts that are given as multiples of `Δ`. -/
theorem incidence_mulVec_eq [Fintype A] (G : DirectedMultigraph W A) (m : A → ℤ) (Δ : ℝ) (v : W) :
    (incidence G *ᵥ fun a => (m a : ℝ) * Δ) v = net G m v * Δ := by
  simp only [mulVec, dotProduct, net]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [incidence, ind, eq_comm (a := v)]
  push_cast
  ring

/-- **One round of the Euler rounding.** All amounts are multiples of `2^-(j+1)` within the
capacities, and all net inflows are integers. The round changes only amounts that are odd multiples of
`2^-(j+1)`. After it all amounts are multiples of `2^-j` within the capacities, the net inflows are
the same, and the total amount on the arcs of `T` is not larger. -/
theorem round [Fintype A] [DecidableEq A] (G : DirectedMultigraph W A) (T : Finset A) (u : A → ℕ)
    (j : ℕ) (f : A → ℝ) (hf : ∀ a, OnGrid ((2 ^ (j + 1))⁻¹) (f a)) (h0 : ∀ a, 0 ≤ f a)
    (hu : ∀ a, f a ≤ u a) (hb : ∀ v, ∃ b : ℤ, (incidence G *ᵥ f) v = b) :
    ∃ f' : A → ℝ, (∀ a, OnGrid ((2 ^ j)⁻¹) (f' a)) ∧ (∀ a, 0 ≤ f' a) ∧ (∀ a, f' a ≤ u a) ∧
      incidence G *ᵥ f' = incidence G *ᵥ f ∧ ∑ a ∈ T, f' a ≤ ∑ a ∈ T, f a ∧
      ∀ a, OnGrid ((2 ^ j)⁻¹) (f a) → f' a = f a := by
  choose m hm using hf
  obtain rfl : f = fun a => (m a : ℝ) * (2 ^ (j + 1))⁻¹ := funext hm
  have hΔ : (0 : ℝ) < (2 ^ (j + 1))⁻¹ := by positivity
  have hhalf : ((2 : ℝ) ^ j)⁻¹ = 2 * (2 ^ (j + 1))⁻¹ := by
    rw [pow_succ]; field_simp
  -- A net inflow is an integer, so it is an even multiple of `2^-(j+1)`.
  have heven : ∀ v, Even (net G m v) := fun v => by
    obtain ⟨b, hb⟩ := hb v
    rw [incidence_mulVec_eq, ← div_eq_mul_inv, div_eq_iff (by positivity)] at hb
    have h1 : net G m v = b * 2 ^ (j + 1) := by exact_mod_cast hb
    rw [h1, pow_succ]
    exact (even_two.mul_left _).mul_left _
  obtain ⟨L, hL⟩ := exists_circuits G (Finset.univ.filter fun a => Odd (m a))
    fun v => even_deg_odd G m v (heven v)
  obtain ⟨δ, h1, h2, h3, h4⟩ := exists_push G T L hL.closed hL.nodup
  have hodd : ∀ a, Odd (m a) → δ a = 1 ∨ δ a = -1 := fun a ha =>
    h1 a ((hL.mem_iff a).2 (by simpa using ha))
  have hev : ∀ a, Even (m a) → δ a = 0 := fun a ha =>
    h2 a fun h => Int.not_odd_iff_even.2 ha (by simpa using (hL.mem_iff a).1 h)
  have hsum : ∀ a, Even (m a + δ a) := fun a => by
    rcases Int.even_or_odd (m a) with h | h
    · rwa [hev a h, add_zero]
    · rcases hodd a h with h' | h' <;> rw [h']
      · exact h.add_one
      · exact h.add_odd (by decide)
  refine ⟨fun a => ((m a + δ a : ℤ) : ℝ) * (2 ^ (j + 1))⁻¹, fun a => ?_, fun a => ?_, fun a => ?_,
    ?_, ?_, fun a ha => ?_⟩
  · obtain ⟨t, ht⟩ := hsum a
    refine ⟨t, ?_⟩
    beta_reduce
    rw [ht, hhalf]
    push_cast
    ring
  · -- Zero is an even multiple, so an amount that changes was at least one unit away from it.
    refine mul_nonneg ?_ hΔ.le
    have h5 : 0 ≤ m a := by exact_mod_cast nonneg_of_mul_nonneg_left (h0 a) hΔ
    have h6 : 0 ≤ m a + δ a := by
      rcases Int.even_or_odd (m a) with h | h
      · rw [hev a h]; omega
      · obtain ⟨t, ht⟩ := h
        rcases hodd a ⟨t, ht⟩ with h' | h' <;> omega
    exact_mod_cast h6
  · -- The capacity is an even multiple as well.
    have h5 := hu a
    simp only [← div_eq_mul_inv] at h5 ⊢
    rw [div_le_iff₀ (by positivity)] at h5 ⊢
    have h6 : m a ≤ 2 * (u a * 2 ^ j) := by
      have h7 : m a ≤ u a * 2 ^ (j + 1) := by exact_mod_cast h5
      rw [pow_succ] at h7
      linarith
    have h8 : m a + δ a ≤ 2 * (u a * 2 ^ j) := by
      rcases Int.even_or_odd (m a) with h | h
      · rw [hev a h]; omega
      · obtain ⟨t, ht⟩ := h
        rcases hodd a ⟨t, ht⟩ with h' | h' <;> omega
    have h9 : ((m a + δ a : ℤ) : ℝ) ≤ 2 * (u a * 2 ^ j) := by exact_mod_cast h8
    refine h9.trans_eq ?_
    rw [pow_succ]
    ring
  · funext v
    rw [incidence_mulVec_eq, incidence_mulVec_eq, net_add, h3 v, add_zero]
  · rw [← Finset.sum_mul, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    have h5 : ∑ a ∈ T, (m a + δ a) ≤ ∑ a ∈ T, m a := by
      rw [Finset.sum_add_distrib]
      linarith
    exact_mod_cast h5
  · obtain ⟨t, ht⟩ := ha
    have h5 : m a = 2 * t := by
      have h6 : (m a : ℝ) * (2 ^ (j + 1))⁻¹ = (2 * t) * (2 ^ (j + 1))⁻¹ := by
        refine Eq.trans ht ?_
        rw [hhalf]
        ring
      exact_mod_cast mul_right_cancel₀ hΔ.ne' h6
    simp only [hev a ⟨t, by omega⟩, add_zero]

end Lemma4_15

end MinCostFlowRandomizedNearLinear
