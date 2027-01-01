module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Code
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Store

/-!
# One closed walk

"The closed walks of one round are found in `O(n+k)` time by following unused arcs from adjacency lists."
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

open Lemma4_15

/-- The numbers of a run: the graph `e` with its links `nx`, and words with `h` bits. -/
structure Stat (x : Inst) (h : ℕ) (e nx : List ℕ) : Prop where
  /-- The indices fit. -/
  fits : 8 * (x.m + x.n) + 8 ≤ 2 ^ h
  /-- Two ends for each arc. -/
  e_length : e.length = 2 * (x.m + x.n)
  /-- One link for each step. -/
  nx_length : nx.length = 2 * (x.m + x.n)
  /-- The ends are vertices. -/
  e_le : ∀ i < 2 * (x.m + x.n), e.getD i 0 ≤ x.n

/-- The parts of the state that a closed walk does not change. -/
structure Same (s s' : ST) : Prop where
  r0 : s'.1 0 = s.1 0
  r1 : s'.1 1 = s.1 1
  a0 : s'.2 0 = s.2 0
  a1 : s'.2 1 = s.2 1
  a2 : s'.2 2 = s.2 2

theorem Same.rfl' (s : ST) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {s s' s'' : ST} (h : Same s s') (h' : Same s' s'') : Same s s'' :=
  ⟨h'.r0.trans h.r0, h'.r1.trans h.r1, h'.a0.trans h.a0, h'.a1.trans h.a1, h'.a2.trans h.a2⟩

variable {x : Inst} {h : ℕ} {e nx : List ℕ}

/-- The state after the walk `w` from `u` to `y`. -/
structure Walking (x : Inst) (e nx : List ℕ) (U : Finset (Fin (x.m + x.n))) (s₀ : ST) (u : ℕ)
    (w : List (Fin (x.m + x.n) × Bool)) (y : ℕ) (rem : ℕ → List ℕ) (s : ST) : Prop where
  same : Same s₀ s
  amt : s.2 4 = s₀.2 4
  first : s.1 3 = u
  last : s.1 4 = y
  len : s.1 5 = w.length
  walk : IsWalk (gr _ e) u w y
  nodup : (arcs w).Nodup
  sub : ∀ a ∈ arcs w, a ∈ U
  y_le : y ≤ x.n
  marks : Marks (s.2 5) (U \ (arcs w).toFinset)
  steps : Steps (s.2 6) w
  pool : Pool x.n e nx (s.2 3) (U \ (arcs w).toFinset) rem

/-- Look up a register or an array after some changes. -/
scoped macro "upd" : tactic => `(tactic| simp only [Function.update_apply, Fin.isValue, Fin.reduceEq, ite_true,
  ite_false])

theorem fin_le (hS : Stat x h e nx) (d : Fin (x.m + x.n) × Bool) :
    finish (gr _ e) d ≤ x.n := by
  rw [finish_gr]
  have := d.1.isLt
  have := code_lt d
  refine hS.e_le _ ?_
  unfold code
  split <;> omega

/-- One pass of the loop. -/
theorem step_ok (hS : Stat x h e nx) {U : Finset (Fin (x.m + x.n))}
    (hU : ∀ v, Even (deg (gr _ e) U v)) {s₀ s : ST} {u y : ℕ} {w : List (Fin (x.m + x.n) × Bool)}
    {rem : ℕ → List ℕ} (h0 : s₀.2 0 = e) (h1 : s₀.2 1 = nx) (hI : Walking x e nx U s₀ u w y rem s)
    (hy : y ≠ u) :
    Ok h x.env stepC s fun s' t => t = 0 ∧ ∃ w' y' rem', Walking x e nx U s₀ u w' y' rem' s' ∧
      (∀ b ∈ arcs w, b ∈ arcs w') ∧ left x.n rem' + 1 = left x.n rem ∧
      w'.length + left x.n rem' ≤ w.length + left x.n rem := by
  -- An unused arc touches `y`, so the list of `y` is not empty.
  obtain ⟨d₀, hd₀, hs₀⟩ := exists_unused (gr _ e) hy
    (even_deg_sdiff (gr _ e) hU hI.walk hI.nodup hI.sub)
  rw [start_gr] at hs₀
  have hmem := hI.pool.cover d₀ hd₀ (hs₀ ▸ hI.y_le)
  rw [hs₀] at hmem
  obtain ⟨c, L, hr⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  obtain ⟨d, rfl⟩ := exists_code (hI.pool.lt y hI.y_le c (hr ▸ List.mem_cons_self))
  have hch := hI.pool.chain y hI.y_le
  rw [hr] at hch
  have hd := hch.1
  have hyd := hI.pool.start y hI.y_le _ (hr ▸ List.mem_cons_self)
  have hlt := code_lt d
  have hhalf := code_half d
  have hdlt := d.1.isLt
  have hfits := hS.fits
  have hptl := hI.pool.length
  have hyn := hI.y_le
  have e0 : s.2 0 = e := hI.same.a0.trans h0
  have e1 : s.2 1 = nx := hI.same.a1.trans h1
  have hus := hI.marks.entry d.1
  have husl := hI.marks.length
  have hwkl := hI.steps.length
  have hleft := left_update hI.y_le hr
  have hdst : ∀ {a : ST}, Same s a → Same s₀ a := fun h => hI.same.trans h
  by_cases hdU : d.1 ∈ U \ (arcs w).toFinset
  · rw [ite_eq_left hdU] at hus
    exec [stepC, hI.last, hd, hI.len, e0, e1, Nat.add_sub_cancel, hhalf, hptl, husl, hwkl, hus]
    have hdU' := hdU
    rw [Finset.mem_sdiff, List.mem_toFinset] at hdU'
    have hnd : (arcs (w ++ [d])).Nodup := by
      rw [arcs_append, List.nodup_append']
      exact ⟨hI.nodup, List.nodup_singleton _, by simpa using hdU'.2⟩
    have hwK := length_le_of_nodup hnd
    rw [List.length_append, List.length_singleton] at hwK
    have hfin := fin_le hS d
    rw [finish_gr] at hfin
    have h4 : (d.1 : ℕ) + d.1 + (d.1 + d.1) + 1 = 4 * (d.1 : ℕ) + 1 := by ring
    rw [h4]
    have h5 : 4 * (d.1 : ℕ) + 1 - code d < 2 * (x.m + x.n) := by
      unfold code
      split <;> omega
    refine ⟨by omega, by rw [hS.nx_length]; exact hlt, by omega, by omega, fun _ => ⟨by omega, by omega,
      by omega, ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, by rw [hS.e_length]; exact h5⟩,
      w ++ [d], e.getD (4 * (d.1 : ℕ) + 1 - code d) 0,
      Function.update rem y L, ?_, fun b hb => by
        rw [arcs_append]
        exact List.mem_append_left _ hb, hleft, by simp; omega⟩,
      fun hn => absurd trivial hn⟩
    constructor
    · exact hdst ⟨by upd, by upd, by upd, by upd, by upd⟩
    · upd
      exact hI.amt
    · upd
      exact hI.first
    · upd
    · upd
      simp
    · have h6 : start (gr _ e) d = y := by
        rw [start_gr]
        exact hyd
      have h7 := isWalk_append (gr _ e) hI.walk h6
      rwa [finish_gr] at h7
    · exact hnd
    · intro a ha
      rw [arcs_append, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hI.sub a ha
      · exact hdU'.1
    · exact hfin
    · upd
      rw [sdiff_arcs_append]
      exact hI.marks.erase d.1
    · upd
      exact hI.steps.append d (by omega)
    · upd
      rw [sdiff_arcs_append]
      exact (hI.pool.mono (Finset.erase_subset _ _)).pop hI.y_le hr (Finset.notMem_erase _ _)
  · rw [ite_eq_right hdU] at hus
    exec [stepC, hI.last, hd, hI.len, e0, e1, Nat.add_sub_cancel, hhalf, hptl, husl, hwkl, hus]
    refine ⟨by omega, by rw [hS.nx_length]; exact hlt, by omega, by omega,
      fun hn => absurd hn (lt_irrefl _), fun _ => ⟨w, y, Function.update rem y L, ?_, fun _ hb => hb, hleft,
        by omega⟩⟩
    have hp := hI.pool.pop hI.y_le hr hdU
    exact ⟨hdst ⟨by upd, by upd, by upd, by upd, by upd⟩, by upd; exact hI.amt, by upd; exact hI.first,
      by upd; exact hI.last, by upd; exact hI.len, hI.walk, hI.nodup, hI.sub, hI.y_le,
      by upd; exact hI.marks, by upd; exact hI.steps, by upd; exact hp⟩

/-- The loop: it ends when the walk is back at `u`. The time is paid by the entries that leave the lists. -/
theorem walk_loop (hS : Stat x h e nx) {U : Finset (Fin (x.m + x.n))}
    (hU : ∀ v, Even (deg (gr _ e) U v)) {s₀ s : ST} {u y : ℕ} {w : List (Fin (x.m + x.n) × Bool)}
    {rem : ℕ → List ℕ} (h0 : s₀.2 0 = e) (h1 : s₀.2 1 = nx) (hu : u ≤ x.n)
    (hI : Walking x e nx U s₀ u w y rem s) {a : Fin (x.m + x.n)} (hw : a ∈ arcs w) {Q : ST → ℕ → Prop}
    (hQ : ∀ s' t w' rem', Walking x e nx U s₀ u w' u rem' s' → a ∈ arcs w' →
      t + left x.n rem' = left x.n rem + 1 →
      w'.length + left x.n rem' ≤ w.length + left x.n rem → Q s' t) :
    Ok h x.env (.while (.num 0) (.add (.sub (.reg 3) (.reg 4)) (.sub (.reg 4) (.reg 3))) stepC) s Q := by
  have hf := hS.fits
  have hcond : ∀ {w' y' rem' s'}, Walking x e nx U s₀ u w' y' rem' s' →
      (Ex.add (.sub (.reg 3) (.reg 4)) (.sub (.reg 4) (.reg 3)) : EX).eval x.env s' =
        (u - y') + (y' - u) := fun hI' => by
    simp only [Ex.eval, hI'.first, hI'.last]
  refine ok_while (fun τ s' => ∃ w' y' rem', Walking x e nx U s₀ u w' y' rem' s' ∧ a ∈ arcs w' ∧
    τ + left x.n rem' = left x.n rem ∧ w'.length + left x.n rem' ≤ w.length + left x.n rem)
    (left x.n rem) ?_ ?_ ?_ ⟨w, y, rem, hI, hw, by omega, le_rfl⟩ ?_
  · rintro τ s' ⟨w', y', rem', -, -, h2, -⟩
    omega
  · rintro τ s' ⟨w', y', rem', h2, -⟩
    have := h2.y_le
    refine ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
    simp only [Ex.eval, h2.first, h2.last]
    omega
  · rintro τ s' ⟨w', y', rem', h2, h3, h4, h5⟩ hc
    rw [hcond h2] at hc
    have hne : y' ≠ u := by
      rintro rfl
      simp [Ex.eval] at hc
    refine (step_ok hS hU h0 h1 h2 hne).mono ?_
    rintro s'' t ⟨rfl, w'', y'', rem'', h6, h7, h8, h9⟩
    exact ⟨w'', y'', rem'', h6, h7 _ h3, by omega, by omega⟩
  · rintro τ s' ⟨w', y', rem', h2, h3, h4, h5⟩ hc
    rw [hcond h2] at hc
    have hne : y' = u := by
      simp only [Ex.eval] at hc
      omega
    subst hne
    exact hQ _ _ w' rem' h2 h3 (by omega) h5

/-- The walk that starts with the unused arc `a`. -/
theorem walk_ok (hS : Stat x h e nx) {U : Finset (Fin (x.m + x.n))}
    (hU : ∀ v, Even (deg (gr _ e) U v)) {s : ST} {rem : ℕ → List ℕ} (h0 : s.2 0 = e) (h1 : s.2 1 = nx)
    {a : Fin (x.m + x.n)} (ha : a ∈ U) (hs : s.1 1 = a) (hus : Marks (s.2 5) U)
    (hwk : (s.2 6).length = x.m + x.n) (hP : Pool x.n e nx (s.2 3) U rem) {Q : ST → ℕ → Prop}
    (hQ : ∀ s' t w u rem', Walking x e nx U s u w u rem' s' → a ∈ arcs w → t + left x.n rem' = left x.n rem + 1 →
      w.length + left x.n rem' ≤ 1 + left x.n rem → Q s' t) : Ok h x.env walkC s Q := by
  have halt := a.isLt
  have hf := hS.fits
  have hcode : code (a, true) = (a : ℕ) + a := by simp [code]; omega
  have h2 : (2 : ℕ) * a = a + a := by ring
  have h3 := hS.e_length
  have h4 : (gr _ e).src a = e.getD ((a : ℕ) + a) 0 := congrArg (e.getD · 0) h2
  have h5 : (gr _ e).tgt a = e.getD ((a : ℕ) + a + 1) 0 := congrArg (fun i => e.getD (i + 1) 0) h2
  have harcs : (arcs [(a, true)]).toFinset = {a} := by simp [arcs]
  exec [walkC, hs, hus.length, hwk, h0]
  refine ⟨halt, by omega, by omega, by omega, by omega, ?_⟩
  refine walk_loop hS hU (s₀ := s) (u := (gr _ e).src a) (y := (gr _ e).tgt a) (w := [(a, true)])
    (rem := rem) h0 h1 (hS.e_le _ (by omega)) ?_ (a := a) (by simp [arcs]) fun s' t w' rem' h6 h7 h8 h9 =>
      hQ _ _ w' _ rem' h6 h7 h8 (by simpa using h9)
  constructor
  · exact ⟨by upd, by upd, by upd, by upd, by upd⟩
  · upd
  · upd
    exact h4.symm
  · upd
    exact h5.symm
  · upd
    simp
  · exact ⟨rfl, rfl⟩
  · simp [arcs]
  · simpa [arcs] using ha
  · exact hS.e_le _ (by omega)
  · upd
    rw [harcs, Finset.sdiff_singleton_eq_erase]
    exact hus.erase a
  · upd
    have := Steps.append (w := []) (wk := s.2 6) ⟨hwk, by simp⟩ (a, true) (by simp; omega)
    rw [hcode] at this
    exact this
  · upd
    exact hP.mono Finset.sdiff_subset

end EulerProgram

end MinCostFlowRandomizedNearLinear
