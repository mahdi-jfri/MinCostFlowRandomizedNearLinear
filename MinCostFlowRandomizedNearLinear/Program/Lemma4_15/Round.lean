module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Push

/-!
# One round
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

open Lemma4_15

variable {x : Inst} {h : ℕ} {e nx : List ℕ}

/-- The state during a round that starts with the amounts `M`: the arcs of `U` are unused, and `δ` is the
change of the amounts so far. -/
structure Mid (x : Inst) (h : ℕ) (e nx : List ℕ) (M : Fin (x.m + x.n) → ℕ)
    (U : Finset (Fin (x.m + x.n))) (δ : Fin (x.m + x.n) → ℤ) (rem : ℕ → List ℕ) (s : ST) : Prop where
  part : Part (gr _ e) (temps x.m x.n) M U δ
  a0 : s.2 0 = e
  a1 : s.2 1 = nx
  marks : Marks (s.2 5) U
  steps : (s.2 6).length = x.m + x.n
  pool : Pool x.n e nx (s.2 3) U rem
  length : (s.2 4).length = x.m + x.n
  amt : ∀ a : Fin (x.m + x.n), ((s.2 4).getD a 0 : ℤ) = M a + δ a

/-- An amount that changes was odd, so it stays below `2 ^ B`. -/
theorem Mid.lt {M : Fin (x.m + x.n) → ℕ} {U : Finset (Fin (x.m + x.n))} {δ : Fin (x.m + x.n) → ℤ}
    {rem : ℕ → List ℕ} {s : ST} (hI : Mid x h e nx M U δ rem s) {B : ℕ} (hM : ∀ a, M a < 2 ^ B)
    (hB : B + 2 ≤ h) (a : Fin (x.m + x.n)) : (s.2 4).getD a 0 + 1 < 2 ^ h := by
  have h1 := hI.amt a
  have h2 := hM a
  have h3 : δ a ≤ 1 := by
    by_cases ho : Odd (M a)
    · by_cases hU : a ∈ U
      · rw [hI.part.unused a hU]
        omega
      · rcases hI.part.used a ho hU with h | h <;> omega
    · rw [hI.part.fixed a ho]
      omega
  have h4 : 2 ^ (B + 2) ≤ 2 ^ h := Nat.pow_le_pow_right two_pos hB
  have h5 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  rw [pow_add] at h4
  omega

/-- The closed walk that starts with the arc `k`. -/
theorem closed_ok (hS : Stat x h e nx) {M : Fin (x.m + x.n) → ℕ} {B : ℕ} (hM : ∀ a, M a < 2 ^ B)
    (hB : B + 2 ≤ h) {U : Finset (Fin (x.m + x.n))} {δ : Fin (x.m + x.n) → ℤ} {rem : ℕ → List ℕ}
    {s : ST} (hI : Mid x h e nx M U δ rem s) (k : Fin (x.m + x.n)) (hk : s.1 1 = k) :
    Ok h x.env closedC s fun s' t => ∃ U' δ' rem', Mid x h e nx M U' δ' rem' s' ∧ Same s s' ∧ U' ⊆ U ∧
      k ∉ U' ∧ t + 3 * left x.n rem' ≤ 3 * left x.n rem + 5 := by
  have hkl := k.isLt
  have hmk := hI.marks.entry k
  unfold closedC
  rw [ok_ite]
  refine ⟨trivial, ⟨trivial, ?_⟩, fun hc => ?_, fun hc => ?_⟩
  · simp only [Ex.eval, hk, hI.marks.length]
    exact hkl
  · have hkU : k ∈ U := by
      by_contra hn
      rw [ite_eq_right hn] at hmk
      simp only [Ex.eval, hk, hmk] at hc
      exact lt_irrefl _ hc
    rw [ok_seq]
    refine walk_ok hS hI.part.even hI.a0 hI.a1 hkU hk hI.marks hI.steps hI.pool ?_
    intro s₁ t₁ w u rem₁ hw hka ht₁ hl₁
    -- The arc `k` is on the walk.
    have hkw : k ∉ U \ (arcs w).toFinset := fun hn =>
      (Finset.mem_sdiff.1 hn).2 (List.mem_toFinset.2 hka)
    rw [ok_seq]
    refine count_ok hS hw.len hw.steps (length_le_of_nodup hw.nodup) ?_
    intro s₂ h2 h24 hsum
    have hamt : s₂.2 4 = s.2 4 := h24.trans hw.amt
    rw [ok_ite]
    have fin : ∀ {c c' : CM} {σ : ℤ},
        (c = incC ∧ c' = decC ∧ σ = 1) ∨ (c = decC ∧ c' = incC ∧ σ = -1) →
        σ * ∑ a ∈ temps x.m x.n, change w a ≤ 0 → Ok h x.env (pushC c c') s₂ fun s' t =>
          ∃ U' δ' rem', Mid x h e nx M U' δ' rem' s' ∧ Same s s' ∧ U' ⊆ U ∧
      k ∉ U' ∧ t₁ + (w.length + 1 + t) + 3 * left x.n rem' ≤ 3 * left x.n rem + 5 := by
      intro c c' σ hc hσ
      refine push_ok hS (h2.r5.trans hw.len) (h2.a6 ▸ hw.steps) hw.nodup (by rw [hamt]; exact hI.length)
        (fun a ha => ?_) (fun a => by rw [hamt]; exact hI.lt hM hB a) hc fun s₃ h3 h34 h35 => ?_
      · rw [hamt]
        have g1 := hI.amt a
        have g2 := hI.part.unused a (hw.sub a ha)
        have g3 := (hI.part.odd a (hw.sub a ha)).pos
        omega
      · have hs : After s₁ s₃ := h2.trans h3
        refine ⟨U \ (arcs w).toFinset, fun a => δ a + σ * change w a, rem₁, ⟨hI.part.push hw.walk hw.nodup
          hw.sub (by rcases hc with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> simp [h]) hσ,
          (hw.same.trans hs.same).a0.trans hI.a0, (hw.same.trans hs.same).a1.trans hI.a1,
          hs.a5 ▸ hw.marks, by rw [hs.a6]; exact hw.steps.length, hs.a3 ▸ hw.pool, h34, fun a => ?_⟩,
          hw.same.trans hs.same, Finset.sdiff_subset, hkw, by omega⟩
        rw [h35 a, hamt, hI.amt a]
        ring
    refine ⟨trivial, trivial, fun hlt => fin (.inr ⟨rfl, rfl, rfl⟩) ?_, fun hlt =>
      fin (.inl ⟨rfl, rfl, rfl⟩) ?_⟩ <;> (simp only [Ex.eval] at hlt; rw [← hsum]; omega)
  · rw [ok_skip]
    refine ⟨U, δ, rem, hI, .rfl' s, subset_rfl, fun hn => ?_, by omega⟩
    rw [ite_eq_left hn] at hmk
    simp only [Ex.eval, hk, hmk] at hc
    exact hc one_pos

/-- The adjacency lists at the beginning of a round. -/
structure Adj (x : Inst) (e nx hd : List ℕ) (adj : ℕ → List ℕ) : Prop where
  pool : Pool x.n e nx hd (Finset.univ : Finset (Fin (x.m + x.n))) adj
  left : left x.n adj = 2 * (x.m + x.n)

/-- The state between two rounds. -/
structure Between (x : Inst) (e nx hd : List ℕ) (M : Fin (x.m + x.n) → ℕ) (s : ST) : Prop where
  a0 : s.2 0 = e
  a1 : s.2 1 = nx
  a2 : s.2 2 = hd
  l3 : (s.2 3).length = x.n + 1
  l5 : (s.2 5).length = x.m + x.n
  l6 : (s.2 6).length = x.m + x.n
  l4 : (s.2 4).length = x.m + x.n
  amt : ∀ a : Fin (x.m + x.n), (s.2 4).getD a 0 = M a

/-- `Between` is about the arrays only. -/
theorem Between.congr {hd : List ℕ} {M : Fin (x.m + x.n) → ℕ} {s s' : ST} (h : Between x e nx hd M s)
    (h' : s'.2 = s.2) : Between x e nx hd M s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  constructor <;> rwa [h']

theorem Between.put3 {hd : List ℕ} {M : Fin (x.m + x.n) → ℕ} {s : ST} (h : Between x e nx hd M s)
    (j v : ℕ) : Between x e nx hd M (setArr s 3 j v) := by
  simp only [setArr]
  exact ⟨by upd; exact h.a0, by upd; exact h.a1, by upd; exact h.a2,
    by upd; rw [List.length_set]; exact h.l3, by upd; exact h.l5, by upd; exact h.l6,
    by upd; exact h.l4, by upd; exact h.amt⟩

theorem Between.put5 {hd : List ℕ} {M : Fin (x.m + x.n) → ℕ} {s : ST} (h : Between x e nx hd M s)
    (j v : ℕ) : Between x e nx hd M (setArr s 5 j v) := by
  simp only [setArr]
  exact ⟨by upd; exact h.a0, by upd; exact h.a1, by upd; exact h.a2, by upd; exact h.l3,
    by upd; rw [List.length_set]; exact h.l5, by upd; exact h.l6, by upd; exact h.l4,
    by upd; exact h.amt⟩

/-- One round takes `O(n+k)` steps. -/
theorem round_ok (hS : Stat x h e nx) {hd : List ℕ} {adj : ℕ → List ℕ} (hA : Adj x e nx hd adj)
    {M : Fin (x.m + x.n) → ℕ} {B : ℕ} (hM : ∀ a, M a < 2 ^ B) (hB : B + 2 ≤ h)
    (hev : ∀ v, Even (net (gr _ e) (fun a => (M a : ℤ)) v)) {s : ST} (hs : Between x e nx hd M s) :
    Ok h x.env roundC s fun s' t => s'.1 0 = s.1 0 ∧ t ≤ 15 * (x.m + x.n) + 5 ∧
      ∃ M', Between x e nx hd M' s' ∧ Rounded (gr _ e) (temps x.m x.n) M M' := by
  have hf := hS.fits
  have hdl := hA.pool.length
  unfold roundC
  -- Copy the first entries of the adjacency lists.
  rw [ok_seq]
  refine ok_for (x.n + 1) (fun k τ s' => s'.1 2 = k ∧ τ = k ∧ s'.1 0 = s.1 0 ∧ Between x e nx hd M s' ∧
    ∀ i < k, (s'.2 3).getD i 0 = hd.getD i 0) (by omega) ?_ ?_ ?_ ?_
  · rintro k τ s' ⟨h1, -⟩
    exact ⟨h1, nE1_ok (by omega) s'⟩
  · rintro k τ s' hk ⟨h1, rfl, h2, h3, h4⟩
    refine Ok.of (setArr s' 3 τ (hd.getD τ 0)) (fun Q' hQ' => ?_) ⟨h1, setReg_self _ _ _, rfl, ?_,
      (h3.put3 _ _).congr rfl, fun i hi => ?_⟩
    · simp only [setArr] at hQ'
      exec [h1, h3.a2, h3.l3, hdl]
      exact ⟨hk, hk, hQ'⟩
    · simp only [setReg, setArr]
      upd
      exact h2
    · simp only [setReg, setArr]
      upd
      rw [getD_set (by rw [h3.l3]; exact hk)]
      split_ifs with h5
      · rw [h5]
      · exact h4 i (by omega)
  · exact ⟨setReg_self _ _ _, rfl, by simp only [setReg]; upd, hs.congr rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rintro τ s₁ ⟨-, rfl, g0, g1, g2⟩
  have g3 : s₁.2 3 = hd := ext_getD (g1.l3.trans hdl.symm) fun i hi => g2 i (by rw [← g1.l3]; exact hi)
  -- Mark the arcs with odd amounts.
  rw [ok_seq]
  refine ok_for (x.m + x.n) (fun k τ s' => s'.1 2 = k ∧ τ = k ∧ s'.1 0 = s.1 0 ∧
    Between x e nx hd M s' ∧ s'.2 3 = hd ∧
    ∀ i : Fin (x.m + x.n), (i : ℕ) < k → (s'.2 5).getD i 0 = M i - (M i / 2 + M i / 2)) (by omega)
    ?_ ?_ ?_ ?_
  · rintro k τ s' ⟨h1, -⟩
    exact ⟨h1, kE_ok (by omega) s'⟩
  · rintro k τ s' hk ⟨h1, rfl, h2, h3, h3', h4⟩
    have h5 := h3.amt ⟨τ, hk⟩
    have h6 := hM ⟨τ, hk⟩
    have h7 : 2 ^ B ≤ 2 ^ h := Nat.pow_le_pow_right two_pos (by omega)
    dsimp only at h5
    refine Ok.of (setArr s' 5 τ (M ⟨τ, hk⟩ - (M ⟨τ, hk⟩ / 2 + M ⟨τ, hk⟩ / 2))) (fun Q' hQ' => ?_)
      ⟨h1, setReg_self _ _ _, rfl, ?_, (h3.put5 _ _).congr rfl, ?_, fun i hi => ?_⟩
    · simp only [setArr] at hQ'
      exec [h1, h3.l4, h3.l5, h5]
      exact ⟨⟨hk, hk, hk, by omega⟩, hk, hQ'⟩
    · simp only [setReg, setArr]
      upd
      exact h2
    · simp only [setReg, setArr]
      upd
      exact h3'
    · simp only [setReg, setArr]
      upd
      rw [getD_set (by rw [h3.l5]; exact hk)]
      split_ifs with h8
      · have : i = ⟨τ, hk⟩ := Fin.ext h8
        rw [this]
      · exact h4 i (by omega)
  · exact ⟨setReg_self _ _ _, rfl, by simp only [setReg]; upd; exact g0, g1.congr rfl, g3, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rintro τ s₂ ⟨-, rfl, k0, k1, k3, k2⟩
  -- The closed walks.
  rw [ok_seq]
  refine ok_for (x.m + x.n) (fun k τ s' => s'.1 1 = k ∧ s'.1 0 = s.1 0 ∧ s'.2 2 = hd ∧ ∃ U δ rem,
    Mid x h e nx M U δ rem s' ∧ (∀ a ∈ U, k ≤ (a : ℕ)) ∧
    τ + 3 * left x.n rem ≤ 6 * (x.m + x.n) + 6 * k) (by omega) ?_ ?_ ?_ ?_
  · rintro k τ s' ⟨h1, -⟩
    exact ⟨h1, kE_ok (by omega) s'⟩
  · rintro k τ s' hk ⟨h1, h2, h2', U, δ, rem, h3, h4, h5⟩
    refine (closed_ok hS hM hB h3 ⟨k, hk⟩ h1).mono ?_
    rintro s'' t ⟨U', δ', rem', h6, h7, h8, h9, h10⟩
    refine ⟨h7.r1.trans h1, setReg_self _ _ _, ?_, h7.a2.trans h2', U', δ', rem',
      ⟨h6.part, h6.a0, h6.a1, h6.marks, h6.steps, h6.pool, h6.length, h6.amt⟩, fun a ha => ?_, by omega⟩
    · simp only [setReg]
      upd
      exact h7.r0.trans h2
    · have h11 := h4 a (h8 ha)
      have h12 : (a : ℕ) ≠ k := fun h => h9 (by rwa [show a = ⟨k, hk⟩ from Fin.ext h] at ha)
      omega
  · refine ⟨setReg_self _ _ _, by simp only [setReg]; upd; exact k0, k1.a2,
      Finset.univ.filter fun a => Odd (M a), fun _ => 0, adj, ⟨.init _ _ M hev, k1.a0, k1.a1,
      ⟨k1.l5, fun a => ?_⟩, k1.l6, ?_, k1.l4, fun a => ?_⟩, fun a _ => Nat.zero_le _, ?_⟩
    · refine (k2 a a.isLt).trans ?_
      by_cases ho : Odd (M a)
      · rw [ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ a, ho⟩)]
        obtain ⟨c, hc⟩ := ho
        omega
      · rw [ite_eq_right (by simpa using ho)]
        rw [Nat.not_odd_iff] at ho
        omega
    · change Pool x.n e nx (s₂.2 3) _ adj
      rw [k3]
      exact hA.pool.mono (Finset.subset_univ _)
    · refine (congrArg _ (k1.amt a)).trans (add_zero _).symm
    · rw [hA.left]
      omega
  rintro τ s₃ ⟨-, l0, l1, U, δ, rem, l2, l3, l4⟩
  obtain rfl : U = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
    have := l3 a ha
    have := a.isLt
    omega
  -- Divide all amounts by two.
  let M' : Fin (x.m + x.n) → ℕ := fun a => (s₃.2 4).getD a 0 / 2
  refine ok_for (x.m + x.n) (fun k τ s' => s'.1 2 = k ∧ τ = k ∧ s'.1 0 = s.1 0 ∧ s'.2 0 = e ∧
    s'.2 1 = nx ∧ s'.2 2 = hd ∧ (s'.2 3).length = x.n + 1 ∧ (s'.2 5).length = x.m + x.n ∧
    (s'.2 6).length = x.m + x.n ∧ (s'.2 4).length = x.m + x.n ∧
    ∀ i : Fin (x.m + x.n), (s'.2 4).getD i 0 = if (i : ℕ) < k then M' i else (s₃.2 4).getD i 0)
    (by omega) ?_ ?_ ?_ ?_
  · rintro k τ s' ⟨h1, -⟩
    exact ⟨h1, kE_ok (by omega) s'⟩
  · rintro k τ s' hk ⟨h1, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have h11 := h10 ⟨τ, hk⟩
    dsimp only at h11
    rw [ite_eq_right (lt_irrefl _)] at h11
    refine Ok.of (setArr s' 4 τ ((s₃.2 4).getD τ 0 / 2)) (fun Q' hQ' => ?_) ⟨h1, setReg_self _ _ _, rfl, ?_⟩
    · simp only [setArr] at hQ'
      exec [h1, h9, h11]
      exact ⟨hk, hk, hQ'⟩
    simp only [setReg, setArr]
    upd
    refine ⟨h2, h3, h4, h5, h6, h7, h8, by rw [List.length_set, h9], fun i => ?_⟩
    rw [getD_set (by rw [h9]; exact hk)]
    by_cases h12 : (i : ℕ) = τ
    · rw [ite_eq_left h12, ite_eq_left (by omega)]
      change _ = (s₃.2 4).getD (i : ℕ) 0 / 2
      rw [h12]
    · rw [ite_eq_right h12, h10 i]
      exact if_congr (by omega) rfl rfl
  · refine ⟨setReg_self _ _ _, rfl, by simp only [setReg]; upd; exact l0, l2.a0, l2.a1, l1, l2.pool.length,
      l2.marks.length, l2.steps, l2.length, fun i => ?_⟩
    rw [ite_eq_right (Nat.not_lt_zero _)]
    rfl
  rintro τ s₄ ⟨-, rfl, m0, m1, m2, m3, m4, m5, m6, m7, m8⟩
  refine ⟨m0, by omega, M', ⟨m1, m2, m3, m4, m5, m6, m7, fun a => ?_⟩, l2.part.rounded fun a => ?_⟩
  · rw [m8 a, ite_eq_left a.isLt]
  · change (((s₃.2 4).getD (a : ℕ) 0 / 2 : ℕ) : ℤ) = _
    rw [Int.natCast_div, l2.amt a]
    rfl

end EulerProgram

end MinCostFlowRandomizedNearLinear
