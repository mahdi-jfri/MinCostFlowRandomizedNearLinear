module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeStores
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeRoundParts

/-!
# Helpers for Lemma 8.29: the program for the output

"The tree `ℱ_i` has at most `κ₀ |V_H|` nodes", so there is time for sorting them and for a pass over all levels
for each node.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-- The stored form of a partition: one label for every vertex. -/
def IsLab (c : Ctx) (l : List ℕ) : Prop := l.length = c.n ∧ ∀ k ∈ l, k < c.n

theorem IsLab.getD_lt {c : Ctx} {l : List ℕ} (h : IsLab c l) {v : ℕ} (hv : v < c.n) : l.getD v 0 < c.n := by
  have hv' : v < l.length := h.1.symm ▸ hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv']
  exact h.2 _ (List.getElem_mem hv')

/-- The numbers of groups: the last `κ` bits are a vertex. -/
def IsKey (c : Ctx) (k : ℕ) : Prop := k < 2 ^ (2 * c.κ) ∧ k - k / 2 ^ c.κ * 2 ^ c.κ < c.n

theorem isLab_canon {c : Ctx} (f : ℕ → ℕ) : IsLab c (canon ((List.range c.n).map f)) := by
  refine ⟨by simp [canon], fun k hk => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
  simpa using List.idxOf_lt_length_iff.mpr ha

section Facts

variable {c : Ctx} (hc : c.Ok)

include hc

theorem isKey_of {a b : ℕ} (ha : a ≤ c.n) (hb : b < c.n) : IsKey c (a * 2 ^ c.κ + b) := by
  have h1 := n_lt c hc
  have h2 : b < 2 ^ c.κ := hb.trans h1
  have h3 := Nat.mul_le_mul_right (2 ^ c.κ) (Nat.succ_le_of_lt (ha.trans_lt h1))
  rw [Nat.succ_mul, ← pow_add, ← Nat.two_mul] at h3
  refine ⟨by omega, ?_⟩
  have h4 : (a * 2 ^ c.κ + b) / 2 ^ c.κ = a := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, Nat.add_zero]
  rw [h4]
  omega

omit hc in
theorem counts_le {l : List ℕ} (hl : IsLab c l) {a : ℕ} (ha : a < c.n) :
    (counts c.n l).getD a 0 ≤ c.n := by
  rw [counts, getD_range_map _ _ ha, weightAt_ones, ← hl.1]
  exact List.count_le_length

theorem groupKeys_spec {l : List ℕ} (hl : IsLab c l) :
    (groupKeys c (counts c.n l) l).length = c.n ∧ ∀ k ∈ groupKeys c (counts c.n l) l, IsKey c k := by
  refine ⟨by simp [groupKeys], fun k hk => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
  have h1 := hl.getD_lt (List.mem_range.mp hv)
  exact isKey_of hc (counts_le hl h1) h1

/-- The lists after `t` levels. -/
theorem levels_spec (pl : List (List ℕ)) (t : ℕ) : IsLab c (levels c pl t).1 ∧
    (levels c pl t).2.length = t ∧ ∀ l ∈ (levels c pl t).2, l.length = c.n ∧ ∀ k ∈ l, IsKey c k := by
  induction t with
  | zero =>
    have h0 := hc.two_le
    refine ⟨⟨by simp [levels], fun k hk => ?_⟩, rfl, fun l hl => absurd hl (by simp [levels])⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hk
    omega
  | succ t ih =>
    have hs : levels c pl (t + 1) = levelStep c pl (levels c pl t) t := by
      unfold levels
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hs]
    have h1 : IsLab c (refine c (pl.getD (pl.length - 1 - t) []) (levels c pl t).1) := isLab_canon _
    refine ⟨h1, ?_, fun l hl => ?_⟩
    · change ((levels c pl t).2 ++ [_]).length = _
      rw [List.length_append, ih.2.1]
      rfl
    · rcases List.mem_append.mp hl with h | h
      · exact ih.2.2 l h
      · rw [List.mem_singleton.mp h]
        exact groupKeys_spec hc h1

omit hc in
/-- Work for each of the at most `κ |V_H|` nodes. -/
theorem node_time {L b : ℕ} (j : ℕ) (hL : L ≤ c.κ * c.n) (hb : b ≤ j * c.κ) :
    L * b ≤ j * (c.κ * c.base + 1) := by
  have h1 : c.n * c.κ ≤ c.base := Nat.mul_le_mul (Nat.le_add_right _ _) Ctx.κ_le_cube
  calc L * b ≤ c.κ * c.n * (j * c.κ) := Nat.mul_le_mul hL hb
    _ = j * (c.κ * (c.n * c.κ)) := by ring
    _ ≤ j * (c.κ * c.base + 1) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ h1).trans (Nat.le_succ _))

theorem node_bits {L : ℕ} (hL : L ≤ c.κ * c.n) : Nat.size L ≤ 2 * c.κ := by
  refine Nat.size_le.2 (hL.trans_lt ?_)
  rw [Nat.two_mul, pow_add]
  exact Nat.mul_lt_mul'' Nat.lt_two_pow_self (n_lt c hc)

theorem n_time : c.n * (Nat.size c.n + 1) ≤ 2 * (c.base + 1) := by
  have h1 : Nat.size c.n ≤ c.κ := hc.size_bits (by omega)
  have h2 := hc.κ_ge
  have h3 := Ctx.κ_le_cube (c := c)
  exact Ctx.le_base 1 2 (by omega) (by omega)

end Facts

/-! ## One level -/

theorem computes_refine : Computes (Ctx.layout.prod (Layout.nat.list.prod Layout.nat.list)) Layout.nat.list
    (fun x : Ctx × List ℕ × List ℕ => refine x.1 x.2.1 x.2.2)
    (fun x => x.1.Ok ∧ IsLab x.1 x.2.1 ∧ IsLab x.1 x.2.2) (fun x => x.1.κ) fun x => x.1.base := by
  let dom : (Ctx × List ℕ × List ℕ) × ℕ → Prop := fun p =>
    (p.1.1.Ok ∧ IsLab p.1.1 p.1.2.1 ∧ IsLab p.1.1 p.1.2.2) ∧ p.2 ∈ List.range p.1.1.n
  have h1 : Computes ((Ctx.layout.prod (Layout.nat.list.prod Layout.nat.list)).prod .nat) .nat
      (fun p : (Ctx × List ℕ × List ℕ) × ℕ => p.1.2.1.getD p.2 0) dom (fun p => p.1.1.κ) fun _ => 0 :=
    get 0 (fst (snd (fst self))) (snd self) fun p hp => by
      rw [hp.1.2.1.1]; exact List.mem_range.mp hp.2
  have h2 : Computes ((Ctx.layout.prod (Layout.nat.list.prod Layout.nat.list)).prod .nat) .nat
      (fun p : (Ctx × List ℕ × List ℕ) × ℕ => p.1.2.2.getD p.2 0) dom (fun p => p.1.1.κ) fun _ => 0 :=
    get 0 (snd (snd (fst self))) (snd self) fun p hp => by
      rw [hp.1.2.2.1]; exact List.mem_range.mp hp.2
  have s1 : ∀ p, dom p → p.1.2.1.getD p.2 0 < p.1.1.n := fun p hp =>
    hp.1.2.1.getD_lt (List.mem_range.mp hp.2)
  have s2 : ∀ p, dom p → p.1.2.2.getD p.2 0 < p.1.1.n := fun p hp =>
    hp.1.2.2.getD_lt (List.mem_range.mp hp.2)
  have h3 : Computes ((Ctx.layout.prod (Layout.nat.list.prod Layout.nat.list)).prod .nat) .nat
      (fun p : (Ctx × List ℕ × List ℕ) × ℕ => p.1.2.1.getD p.2 0 * 2 ^ p.1.1.κ + p.1.2.2.getD p.2 0) dom
      (fun p => p.1.1.κ) fun _ => 0 :=
    add 2 (shl 1 h1 (ctx_κ (fst (fst self))) (fun p hp => small_of_lt 1 1 le_rfl (by
        rw [Nat.one_mul]; exact (s1 p hp).trans (n_lt _ hp.1.1))) fun p _ => by omega) h2
      (fun p hp => small_of_lt 2 2 le_rfl
        ((Nat.le_add_right _ _).trans_lt (isKey_of hp.1.1 (s1 p hp).le (s2 p hp)).1))
      fun p hp => small_of_lt 1 2 (by norm_num) (by
        rw [Nat.one_mul]; exact (s2 p hp).trans (n_lt _ hp.1.1))
  have hr : Computes (Ctx.layout.prod (Layout.nat.list.prod Layout.nat.list)) Layout.nat.list
      (fun x : Ctx × List ℕ × List ℕ => List.range x.1.n)
      (fun x => x.1.Ok ∧ IsLab x.1 x.2.1 ∧ IsLab x.1 x.2.2) (fun x => x.1.κ) fun x => x.1.base :=
    range 1 (ctx_n (fst self)) fun x hx => by have := hx.1.n_le_base; omega
  refine computes_canon 2 (map' (u := fun _ => 0) 1 hr h3 fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  · have := hx.1.n_le_base
    rw [List.length_range]
    omega
  · rw [List.length_map, List.length_range]
    have : Nat.size x.1.n ≤ x.1.κ := hx.1.size_bits (by omega)
    omega
  · rw [List.length_map, List.length_range]
    exact n_time hx.1

theorem computes_groupKeys : Computes (Ctx.layout.prod Layout.nat.list) Layout.nat.list
    (fun x : Ctx × List ℕ => groupKeys x.1 (counts x.1.n x.2) x.2) (fun x => x.1.Ok ∧ IsLab x.1 x.2)
    (fun x => x.1.κ) fun x => x.1.base := by
  have hones : Computes (Ctx.layout.prod Layout.nat.list) (Layout.nat.prod .nat).list
      (fun x : Ctx × List ℕ => x.2.map fun k => (k, 1)) (fun x => x.1.Ok ∧ IsLab x.1 x.2) (fun x => x.1.κ)
      fun x => x.1.base :=
    map' (f := fun p : (Ctx × List ℕ) × ℕ => (p.2, 1)) (u := fun _ => 0) 1 (snd self)
      (pair (snd self) (natConst 1)) fun x hx => by
        have := hx.1.n_le_base
        rw [hx.2.1]
        omega
  have hcnt : Computes (Ctx.layout.prod Layout.nat.list) Layout.nat.list
      (fun x : Ctx × List ℕ => counts x.1.n x.2) (fun x => x.1.Ok ∧ IsLab x.1 x.2) (fun x => x.1.κ)
      fun x => x.1.base := by
    refine app (F := fun x : Ctx × List ℕ => (x.2.map fun k => (k, 1), x.1.n)) 4 computes_sums
      (pair hones (ctx_n (fst self))) (fun _ _ => trivial) (fun x hx => ?_) fun x hx => ?_
    · have h1 : Nat.size x.1.n ≤ x.1.κ := hx.1.size_bits (by omega)
      have h2 : ((x.2.map fun k => (k, 1)).map Prod.snd).sum = x.1.n := by
        rw [List.map_map, ← hx.2.1]
        simp [Function.comp_def]
      dsimp only
      rw [h2, List.length_map, hx.2.1]
      omega
    · have := n_time hx.1
      dsimp only
      rw [List.length_map, hx.2.1, Nat.add_mul]
      omega
  -- The counts are computed once, before the pass over the vertices.
  let dom' : ((Ctx × List ℕ) × List ℕ) × ℕ → Prop := fun q =>
    ((q.1.1.1.Ok ∧ IsLab q.1.1.1 q.1.1.2) ∧ q.1.2 = counts q.1.1.1.n q.1.1.2) ∧ q.2 ∈ List.range q.1.1.1.n
  have h1' : Computes (((Ctx.layout.prod Layout.nat.list).prod Layout.nat.list).prod .nat) .nat
      (fun q : ((Ctx × List ℕ) × List ℕ) × ℕ => q.1.1.2.getD q.2 0) dom' (fun q => q.1.1.1.κ) fun _ => 0 :=
    get 0 (snd (fst (fst self))) (snd self) fun q hq => by
      rw [hq.1.1.2.1]; exact List.mem_range.mp hq.2
  have s1' : ∀ q, dom' q → q.1.1.2.getD q.2 0 < q.1.1.1.n := fun q hq =>
    hq.1.1.2.getD_lt (List.mem_range.mp hq.2)
  have h2' : Computes (((Ctx.layout.prod Layout.nat.list).prod Layout.nat.list).prod .nat) .nat
      (fun q : ((Ctx × List ℕ) × List ℕ) × ℕ => q.1.2.getD (q.1.1.2.getD q.2 0) 0) dom'
      (fun q => q.1.1.1.κ) fun _ => 0 :=
    get 0 (snd (fst self)) h1' fun q hq => by
      rw [hq.1.2, counts, List.length_map, List.length_range]
      exact s1' q hq
  have s2' : ∀ q, dom' q → q.1.2.getD (q.1.1.2.getD q.2 0) 0 ≤ q.1.1.1.n := fun q hq => by
    rw [hq.1.2]
    exact counts_le hq.1.1.2 (s1' q hq)
  have h3 : Computes (((Ctx.layout.prod Layout.nat.list).prod Layout.nat.list).prod .nat) .nat
      (fun q : ((Ctx × List ℕ) × List ℕ) × ℕ => q.1.2.getD (q.1.1.2.getD q.2 0) 0 * 2 ^ q.1.1.1.κ +
        q.1.1.2.getD q.2 0) dom' (fun q => q.1.1.1.κ) fun _ => 0 :=
    add 2 (shl 1 h2' (ctx_κ (fst (fst (fst self)))) (fun q hq => small_of_lt 1 1 le_rfl (by
        rw [Nat.one_mul]; exact (s2' q hq).trans_lt (n_lt _ hq.1.1.1))) fun q _ => by omega) h1'
      (fun q hq => small_of_lt 2 2 le_rfl
        ((Nat.le_add_right _ _).trans_lt (isKey_of hq.1.1.1 (s2' q hq) (s1' q hq)).1))
      fun q hq => small_of_lt 1 2 (by norm_num) (by
        rw [Nat.one_mul]; exact (s1' q hq).trans (n_lt _ hq.1.1.1))
  have hr : Computes ((Ctx.layout.prod Layout.nat.list).prod Layout.nat.list) Layout.nat.list
      (fun q : (Ctx × List ℕ) × List ℕ => List.range q.1.1.n)
      (fun q => (q.1.1.Ok ∧ IsLab q.1.1 q.1.2) ∧ q.2 = counts q.1.1.n q.1.2) (fun q => q.1.1.κ)
      fun q => q.1.1.base :=
    range 1 (ctx_n (fst (fst self))) fun q hq => by have := hq.1.1.n_le_base; omega
  exact bind hcnt (map' (u := fun _ => 0) 1 hr h3 fun q hq => by
    have := hq.1.1.n_le_base
    rw [List.length_range]
    omega)

/-! ## All levels -/

/-- The input of the output program: the stored partitions. -/
abbrev OutIn : Type := Ctx × List (List ℕ)

/-- How the input is stored. -/
def outInLayout : Layout OutIn := Ctx.layout.prod Layout.nat.list.list

/-- The inputs on which the program works. -/
def OutDom (x : OutIn) : Prop := x.1.Ok ∧ x.2.length ≤ x.1.κ ∧ ∀ l ∈ x.2, IsLab x.1 l

theorem computes_levelStep : Computes (outInLayout.prod ((Layout.nat.list.prod Layout.nat.list.list).prod .nat))
    (Layout.nat.list.prod Layout.nat.list.list)
    (fun p : OutIn × (List ℕ × List (List ℕ)) × ℕ => levelStep p.1.1 p.1.2 p.2.1 p.2.2)
    (fun p => OutDom p.1 ∧ p.2.2 < p.1.2.length ∧ IsLab p.1.1 p.2.1.1 ∧ p.2.1.2.length ≤ p.1.1.κ)
    (fun p => p.1.1.κ) fun p => p.1.1.base := by
  have hlen : ∀ p : OutIn × (List ℕ × List (List ℕ)) × ℕ,
      OutDom p.1 ∧ p.2.2 < p.1.2.length ∧ IsLab p.1.1 p.2.1.1 ∧ p.2.1.2.length ≤ p.1.1.κ →
      p.1.2.length < 2 ^ (1 * (p.1.1.κ + 1)) ∧ p.2.2 < 2 ^ (1 * (p.1.1.κ + 1)) := fun p hp => by
    have := hp.1.2.1
    have := hp.2.1
    exact ⟨Nat.size_le.1 ((Arith.size_le_self _).trans (by omega)),
      Nat.size_le.1 ((Arith.size_le_self _).trans (by omega))⟩
  have hidx := sub (T := fun p : OutIn × (List ℕ × List (List ℕ)) × ℕ => p.1.1.base) 1
    (sub 1 (length (B := Layout.nat.list) (snd (fst
      (self (A := outInLayout.prod ((Layout.nat.list.prod Layout.nat.list.list).prod .nat))))))
      (natConst 1) (fun p hp => (hlen p hp).1) fun p _ => Nat.one_lt_two_pow (by omega)) (snd (snd self))
    (fun p hp => (Nat.sub_le _ _).trans_lt (hlen p hp).1) fun p hp => (hlen p hp).2
  have hlab := get [] (snd (fst self)) hidx fun p hp => by have := hp.2.1; omega
  have hmem : ∀ p : OutIn × (List ℕ × List (List ℕ)) × ℕ,
      OutDom p.1 ∧ p.2.2 < p.1.2.length ∧ IsLab p.1.1 p.2.1.1 ∧ p.2.1.2.length ≤ p.1.1.κ →
      IsLab p.1.1 (p.1.2.getD (p.1.2.length - 1 - p.2.2) []) := fun p hp => by
    have h1 : p.1.2.length - 1 - p.2.2 < p.1.2.length := by have := hp.2.1; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    exact hp.1.2.2 _ (List.getElem_mem h1)
  have href := app (F := fun p : OutIn × (List ℕ × List (List ℕ)) × ℕ =>
      (p.1.1, p.1.2.getD (p.1.2.length - 1 - p.2.2) [], p.2.1.1)) 1 computes_refine
    (pair (fst (fst self)) (pair hlab (fst (fst (snd self))))) (fun p hp => ⟨hp.1.1, hmem p hp, hp.2.2.1⟩)
    (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl
  have hkeys := app (F := fun p : OutIn × (List ℕ × List (List ℕ)) × ℕ =>
      (p.1.1, refine p.1.1 (p.1.2.getD (p.1.2.length - 1 - p.2.2) []) p.2.1.1)) 1 computes_groupKeys
    (pair (fst (fst self)) href) (fun p hp => ⟨hp.1.1, isLab_canon _⟩)
    (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl
  exact pair href (append 2 (snd (fst (snd self))) (single hkeys) fun p hp => by
    have h1 := hp.2.2.2
    have h2 := hp.1.1.κ_le_base
    simp only [List.length_cons, List.length_nil]
    omega)

theorem computes_levels : Computes outInLayout (Layout.nat.list.prod Layout.nat.list.list)
    (fun x : OutIn => levels x.1 x.2 x.2.length) OutDom (fun x => x.1.κ) fun x => x.1.κ * x.1.base := by
  have hb : ∀ x : OutIn, OutDom x → x.1.base ≤ x.1.κ * x.1.base := fun x hx =>
    Nat.le_mul_of_pos_left _ (by have := hx.1.κ_ge; omega)
  have hr : Computes outInLayout Layout.nat.list (fun x : OutIn => List.range x.2.length) OutDom
      (fun x => x.1.κ) fun x => x.1.κ * x.1.base :=
    range 1 (length (B := Layout.nat.list) (snd self)) fun x hx => by
      have h1 := hx.2.1
      have h2 := hx.1.κ_le_base
      have h3 := hb x hx
      omega
  have hn : Computes outInLayout Layout.nat.list (fun x : OutIn => List.range x.1.n) OutDom
      (fun x => x.1.κ) fun x => x.1.κ * x.1.base :=
    range 1 (ctx_n (fst self)) fun x hx => by
      have h2 := hx.1.n_le_base
      have h3 := hb x hx
      omega
  have hz : Computes outInLayout Layout.nat.list (fun x : OutIn => (List.range x.1.n).map fun _ => 0) OutDom
      (fun x => x.1.κ) fun x => x.1.κ * x.1.base :=
    map' (f := fun _ : OutIn × ℕ => 0) (u := fun _ => 0) 1 hn (natConst 0) fun x hx => by
      have h2 := hx.1.n_le_base
      have h3 := hb x hx
      rw [List.length_range]
      omega
  have hnil : Computes outInLayout Layout.nat.list.list (fun _ : OutIn => ([] : List (List ℕ))) OutDom
      (fun x => x.1.κ) fun x => x.1.κ * x.1.base :=
    congr (take (single hz) (natConst 0) fun _ _ => Nat.zero_le _) (fun _ h => h) fun _ _ => rfl
  refine fold (f := fun p : OutIn × (List ℕ × List (List ℕ)) × ℕ => levelStep p.1.1 p.1.2 p.2.1 p.2.2)
    (u := fun x => x.1.base) 2 hr (pair hz hnil) computes_levelStep ?_ fun x hx => ?_
  · intro x hx l₁ y l₂ hl
    obtain ⟨rfl, hy⟩ := range_split hl
    have h := levels_spec hx.1 x.2 y
    refine ⟨hx, hy, h.1, ?_⟩
    have h1 : (levels x.1 x.2 y).2.length ≤ x.1.κ := by have := h.2.1; have := hx.2.1; omega
    exact h1
  · have h1 := Nat.mul_le_mul_right (x.1.base + 1) hx.2.1
    have h2 := hx.1.κ_le_base
    have h3 := hb x hx
    rw [Nat.mul_add x.1.κ] at h1
    rw [List.length_range]
    omega

/-! ## The parents and the tree -/

/-- The levels, the sorted numbers, and the numbers of the parents. -/
abbrev TreeIn : Type := Ctx × List (List ℕ) × List ℕ

/-- How they are stored. -/
def treeInLayout : Layout TreeIn := Ctx.layout.prod (Layout.nat.list.list.prod Layout.nat.list)

/-- The inputs on which the program for the parents works. -/
structure TreeInDom (x : TreeIn) : Prop where
  ok : x.1.Ok
  levels_le : x.2.1.length ≤ x.1.κ
  levels_length : ∀ l ∈ x.2.1, l.length = x.1.n
  keys : ∀ k ∈ x.2.2, IsKey x.1 k
  keys_le : x.2.2.length ≤ x.1.κ * x.1.n

theorem computes_above : Computes (treeInLayout.prod .nat) .nat
    (fun p : TreeIn × ℕ => above p.1.2.1 p.2 (p.2 - p.2 / 2 ^ p.1.1.κ * 2 ^ p.1.1.κ))
    (fun p => TreeInDom p.1 ∧ p.2 ∈ p.1.2.2) (fun p => p.1.1.κ) fun p => p.1.1.κ := by
  have sk : ∀ p : TreeIn × ℕ, TreeInDom p.1 ∧ p.2 ∈ p.1.2.2 → ∀ a ≤ p.2, a < 2 ^ (2 * (p.1.1.κ + 1)) :=
    fun p hp a ha => small_of_lt 2 2 le_rfl (ha.trans_lt (hp.1.keys _ hp.2).1)
  have sκ : ∀ p : TreeIn × ℕ, p.1.1.κ < 2 ^ (2 * (p.1.1.κ + 1)) := fun p =>
    Nat.size_le.1 ((Arith.size_le_self _).trans (by omega))
  have hle : ∀ p : TreeIn × ℕ, p.2 / 2 ^ p.1.1.κ * 2 ^ p.1.1.κ ≤ p.2 := fun p => Nat.div_mul_le_self _ _
  have hvert : Computes (treeInLayout.prod .nat) .nat
      (fun p : TreeIn × ℕ => p.2 - p.2 / 2 ^ p.1.1.κ * 2 ^ p.1.1.κ)
      (fun p => TreeInDom p.1 ∧ p.2 ∈ p.1.2.2) (fun p => p.1.1.κ) fun p => p.1.1.κ :=
    sub 2 (snd self) (shl 2 (shr 2 (snd self) (ctx_κ (fst (fst self))) (fun p hp => sk p hp _ le_rfl)
      fun p _ => sκ p) (ctx_κ (fst (fst self))) (fun p hp => sk p hp _ (Nat.div_le_self _ _))
      fun p _ => by omega) (fun p hp => sk p hp _ le_rfl) fun p hp => sk p hp _ (hle p)
  let dom : ((TreeIn × ℕ) × ℕ) × ℕ × List ℕ → Prop := fun q => q.1.2 < q.2.2.length
  have hget : Computes (((treeInLayout.prod .nat).prod .nat).prod (Layout.nat.prod Layout.nat.list)) .nat
      (fun q : ((TreeIn × ℕ) × ℕ) × ℕ × List ℕ => q.2.2.getD q.1.2 0) dom (fun q => q.1.1.1.1.κ) fun _ => 0 :=
    get 0 (snd (snd self)) (snd (fst self)) fun _ h => h
  have hstep : Computes (((treeInLayout.prod .nat).prod .nat).prod (Layout.nat.prod Layout.nat.list)) .nat
      (fun q : ((TreeIn × ℕ) × ℕ) × ℕ × List ℕ =>
        if decide (q.1.1.2 < q.2.2.getD q.1.2 0) then q.2.2.getD q.1.2 0 else q.2.1) dom
      (fun q => q.1.1.1.1.κ) fun _ => 0 :=
    ite' (lt (snd (fst (fst self))) hget) hget (fst (snd self))
  refine bind (G := fun q : (TreeIn × ℕ) × ℕ => above q.1.1.2.1 q.1.2 q.2) hvert ?_
  refine fold (l := fun q : (TreeIn × ℕ) × ℕ => q.1.1.2.1) (i := fun _ => 0) (d := dom)
    (f := fun q : ((TreeIn × ℕ) × ℕ) × ℕ × List ℕ =>
      if decide (q.1.1.2 < q.2.2.getD q.1.2 0) then q.2.2.getD q.1.2 0 else q.2.1)
    (u := fun _ => 0) 1 (fst (snd (fst (fst self)))) (natConst 0) hstep ?_ fun q hq => ?_
  · intro q hq l₁ y l₂ hl
    have h1 := hq.1.1.levels_length y (by rw [hl]; simp)
    change q.2 < y.length
    rw [h1, hq.2]
    exact (hq.1.1.keys _ hq.1.2).2
  · have := hq.1.1.levels_le
    omega

theorem computes_parents : Computes treeInLayout Layout.nat.list
    (fun x : TreeIn => parents x.1 x.2.1 x.2.2) TreeInDom (fun x => x.1.κ) fun x => x.1.κ * x.1.base :=
  map' (B := .nat) (l := fun x : TreeIn => x.2.2)
    (f := fun p : TreeIn × ℕ => above p.1.2.1 p.2 (p.2 - p.2 / 2 ^ p.1.1.κ * 2 ^ p.1.1.κ))
    (u := fun x : TreeIn => x.1.κ) 2 (snd (snd self)) computes_above fun x hx =>
    node_time 2 hx.keys_le (by have := hx.ok.κ_ge; omega)

theorem computes_treeOf : Computes (Ctx.layout.prod (Layout.nat.list.prod Layout.nat.list))
    Layout.nat.option.list (fun x : Ctx × List ℕ × List ℕ => treeOf x.2.1 x.2.2)
    (fun x => x.1.Ok ∧ x.2.1.length ≤ x.1.κ * x.1.n ∧ x.2.2.length = x.2.1.length) (fun x => x.1.κ)
    fun x => x.1.κ * x.1.base := by
  have hlook := app (F := fun x : Ctx × List ℕ × List ℕ => x.2)
    (dom := fun x => x.1.Ok ∧ x.2.1.length ≤ x.1.κ * x.1.n ∧ x.2.2.length = x.2.1.length)
    (size := fun x => x.1.κ) (T := fun x => x.1.κ * x.1.base) 6 computes_lookup
    (snd (self (A := Ctx.layout.prod (Layout.nat.list.prod Layout.nat.list)))) (fun _ _ => trivial)
    (fun x hx => by have := node_bits hx.1 hx.2.1; omega) fun x hx => by
      have h1 := node_bits hx.1 hx.2.1
      have h2 := hx.1.κ_ge
      have h3 := node_time (b := Nat.size x.2.1.length + 1) 3 hx.2.1 (by omega)
      rw [hx.2.2, Nat.add_mul]
      omega
  have hr : Computes (Ctx.layout.prod (Layout.nat.list.prod Layout.nat.list)) Layout.nat.list
      (fun x : Ctx × List ℕ × List ℕ => List.range x.2.1.length)
      (fun x => x.1.Ok ∧ x.2.1.length ≤ x.1.κ * x.1.n ∧ x.2.2.length = x.2.1.length) (fun x => x.1.κ)
      fun x => x.1.κ * x.1.base :=
    range 1 (length (fst (snd self))) fun x hx => by
      have := node_time (b := 1) 1 hx.2.1 (by have := hx.1.κ_ge; omega)
      omega
  refine bind (G := fun q : (Ctx × List ℕ × List ℕ) × List ℕ => (List.range q.1.2.1.length).map fun t =>
    if decide (q.1.2.2.getD t 0 = 0) then none else some (q.2.getD t 0)) hlook ?_
  have hp : Computes (((Ctx.layout.prod (Layout.nat.list.prod Layout.nat.list)).prod Layout.nat.list).prod .nat)
      Layout.nat.option (fun q : ((Ctx × List ℕ × List ℕ) × List ℕ) × ℕ =>
        if decide (q.1.1.2.2.getD q.2 0 = 0) then none else some (q.1.2.getD q.2 0))
      (fun q => ((q.1.1.1.Ok ∧ q.1.1.2.1.length ≤ q.1.1.1.κ * q.1.1.1.n ∧
        q.1.1.2.2.length = q.1.1.2.1.length) ∧ q.1.2 = q.1.1.2.2.map fun k => q.1.1.2.1.idxOf k) ∧
        q.2 ∈ List.range q.1.1.2.1.length) (fun q => q.1.1.1.κ) fun _ => 0 :=
    ite' (eq (get 0 (snd (snd (fst (fst self)))) (snd self) fun q hq => by
        rw [hq.1.1.2.2]; exact List.mem_range.mp hq.2) (natConst 0)) noneOf
      (someOf (get 0 (snd (fst self)) (snd self) fun q hq => by
        rw [hq.1.2, List.length_map, hq.1.1.2.2]; exact List.mem_range.mp hq.2))
  exact map' (l := fun q : (Ctx × List ℕ × List ℕ) × List ℕ => List.range q.1.2.1.length)
    (u := fun _ => 0) 1 (congr (lift hr fun p (h : (p.1.1.Ok ∧ p.1.2.1.length ≤ p.1.1.κ * p.1.1.n ∧
      p.1.2.2.length = p.1.2.1.length) ∧ p.2 = p.1.2.2.map fun k => p.1.2.1.idxOf k) => h.1)
      (fun _ h => h) fun _ _ => rfl) hp fun q hq => by
      have := node_time (b := 1) 1 hq.1.2.1 (by have := hq.1.1.κ_ge; omega)
      rw [List.length_range]
      omega

/-! ## The output -/

/-- Facts about the levels and the sorted numbers. -/
theorem outDom_facts {x : OutIn} (hx : OutDom x) :
    TreeInDom (x.1, (levels x.1 x.2 x.2.length).2, sorted (levels x.1 x.2 x.2.length).2.flatten) ∧
      (levels x.1 x.2 x.2.length).2.flatten.length ≤ x.1.κ * x.1.n := by
  obtain ⟨-, h2, h3⟩ := levels_spec hx.1 x.2 x.2.length
  have h4 : (levels x.1 x.2 x.2.length).2.flatten.length ≤ x.1.κ * x.1.n := by
    have h5 : (levels x.1 x.2 x.2.length).2.flatten.length = x.2.length * x.1.n := by
      rw [List.length_flatten, List.map_congr_left (g := fun _ => x.1.n) fun l hl => (h3 l hl).1,
        List.map_const', List.sum_replicate, h2]
      rfl
    rw [h5]
    exact Nat.mul_le_mul_right _ hx.2.1
  refine ⟨⟨hx.1, h2.trans_le hx.2.1, fun l hl => (h3 l hl).1, fun k hk => ?_,
    (length_sorted_le _).trans h4⟩, h4⟩
  obtain ⟨l, hl, hkl⟩ := List.mem_flatten.mp (mem_sorted.mp hk)
  exact (h3 l hl).2 k hkl

theorem computes_output : Computes outInLayout Layout.nat.option.list (fun x : OutIn => outputL x.1 x.2)
    OutDom (fun x => x.1.κ) fun x => x.1.κ * x.1.base := by
  have hlev : Computes outInLayout Layout.nat.list.list (fun x : OutIn => (levels x.1 x.2 x.2.length).2)
      OutDom (fun x => x.1.κ) fun x => x.1.κ * x.1.base := snd computes_levels
  have hflat := flatten 2 hlev fun x hx => by
    have h1 := (outDom_facts hx).2
    have h2 := (levels_spec hx.1 x.2 x.2.length).2.1
    have h3 := hx.2.1
    have h4 := node_time (b := 1) 1 h1 (by have := hx.1.κ_ge; omega)
    have h5 : x.1.κ ≤ x.1.κ * x.1.base :=
      Nat.le_mul_of_pos_right _ (by have := hx.1.κ_le_base; have := hx.1.κ_ge; omega)
    omega
  have hsort := app 3 computes_sorted hflat (fun _ _ => trivial)
    (fun x hx => by have := node_bits hx.1 (outDom_facts hx).2; omega)
    fun x hx => node_time 3 (outDom_facts hx).2 (by
      have h1 := node_bits hx.1 (outDom_facts hx).2
      have h2 := hx.1.κ_ge
      omega)
  have hpar := app (F := fun x : OutIn => (x.1, (levels x.1 x.2 x.2.length).2,
      sorted (levels x.1 x.2 x.2.length).2.flatten)) 1 computes_parents
    (pair (fst self) (pair hlev hsort)) (fun x hx => (outDom_facts hx).1)
    (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl
  exact app (F := fun x : OutIn => (x.1, sorted (levels x.1 x.2 x.2.length).2.flatten,
      parents x.1 (levels x.1 x.2 x.2.length).2 (sorted (levels x.1 x.2 x.2.length).2.flatten))) 1
    computes_treeOf (pair (fst self) (pair hsort hpar))
    (fun x hx => ⟨hx.1, (outDom_facts hx).1.keys_le, by simp [parents]⟩)
    (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl

end TreeProgram

end MinCostFlowRandomizedNearLinear
