module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeRound

/-!
# Helpers for Lemma 8.29: programs for the parts of a round

Each part of a round other than the split and the pairing takes `O(σ κ³)` word operations.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## Bounds -/

theorem small_of_lt {κ a : ℕ} (j K : ℕ) (hj : j ≤ K) (h : a < 2 ^ (j * κ)) : a < 2 ^ (K * (κ + 1)) :=
  h.trans_le (Nat.pow_le_pow_right (by norm_num)
    ((Nat.mul_le_mul_right _ hj).trans (Nat.mul_le_mul_left _ (Nat.le_succ κ))))

theorem getD_lt {l : List ℕ} {b : ℕ} (hb : 0 < b) (h : ∀ k ∈ l, k < b) (v : ℕ) : l.getD v 0 < b := by
  rw [List.getD_eq_getElem?_getD]
  rcases h' : l[v]? with _ | a
  · exact hb
  · exact h a (List.mem_of_getElem? h')

variable {c : Ctx}

theorem Ctx.Ok.scale_lt (hc : c.Ok) : scale c < 2 ^ (128 * c.κ) := by
  obtain ⟨ρ, h, hρ⟩ := Lemma8_17.R_eq hc.valid
  have hκ := hc.κ_ge
  change ρ + 1 ≤ 63 * c.κ at hρ
  rw [scale, h, ← pow_succ', ← pow_add]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem scale_formula (c : Ctx) :
    scale c = c.κ * c.κ * c.κ * c.rounds * 2 ^ (c.κ * 2 ^ 6 + 34) := by
  have h : c.graph.R = 2 * (1024 * c.κ ^ 2 * (128 * (64 * c.κ * (512 * c.rounds)))) := rfl
  rw [scale, h, pow_add, Nat.mul_comm c.κ (2 ^ 6)]
  ring

theorem Ctx.Ok.n_mul (hc : c.Ok) (j : ℕ) {b : ℕ} (hb : b ≤ j * c.κ) : c.n * (b + 1) ≤ (j + 1) * (c.base + 1) := by
  have h1 := Ctx.κ_le_cube (c := c)
  have h2 := hc.κ_ge
  have := Ctx.le_base (c := c) 1 (j + 1) (a := c.n) (b := b + 1) (by omega) (by
    refine le_trans ?_ (Nat.mul_le_mul_left _ h1)
    rw [Nat.add_mul]
    omega)
  simpa using this

theorem Ctx.Ok.κ_le_base (hc : c.Ok) : c.κ ≤ c.base := (Ctx.κ_le_cube).trans hc.cube_le_base

/-! ## Programs -/

theorem computes_shift {T : Ctx → ℕ} : Computes Ctx.layout .nat (fun c : Ctx => c.κ * 2 ^ 6 + 34) Ctx.Ok
    (fun c => c.κ) T := by
  have hs : ∀ c : Ctx, ∀ a, a ≤ 128 * c.κ + 128 → a < 2 ^ (128 * (c.κ + 1)) := fun c a ha =>
    Nat.size_le.1 ((Arith.size_le_self _).trans (by omega))
  have h1 : Computes Ctx.layout .nat (fun c : Ctx => c.κ * 2 ^ 6) Ctx.Ok (fun c => c.κ) T :=
    shl 128 (ctx_κ self) (natConst 6) (fun c _ => hs c _ (by omega)) fun c _ => by omega
  exact add 128 h1 (natConst 34) (fun c _ => hs c _ (by omega)) fun c _ => hs c _ (by omega)

theorem computes_factors {T : Ctx → ℕ} (hT : ∀ c : Ctx, c.Ok → c.κ ≤ 128 * (T c + 1))
    (hle : ∀ c : Ctx, c.Ok → c.κ * c.κ * c.κ * c.rounds < 2 ^ (128 * (c.κ + 1))) :
    Computes Ctx.layout .nat (fun c : Ctx => c.κ * c.κ * c.κ * c.rounds) Ctx.Ok (fun c => c.κ) T := by
  have hκ : Computes Ctx.layout .nat (fun c : Ctx => c.κ) Ctx.Ok (fun c => c.κ) T := ctx_κ self
  -- All factors are positive, so each partial product is at most the whole product.
  have hb : ∀ c : Ctx, c.Ok → 0 < c.κ ∧ 0 < c.rounds := fun c hc =>
    ⟨by have := hc.κ_ge; omega, Lemma8_17.m_pos hc.valid⟩
  have h3 : ∀ c : Ctx, c.Ok → c.κ * c.κ * c.κ < 2 ^ (128 * (c.κ + 1)) := fun c hc =>
    (Nat.le_mul_of_pos_right _ (hb c hc).2).trans_lt (hle c hc)
  have h2 : ∀ c : Ctx, c.Ok → c.κ * c.κ < 2 ^ (128 * (c.κ + 1)) := fun c hc =>
    (Nat.le_mul_of_pos_right _ (hb c hc).1).trans_lt (h3 c hc)
  have h1 : ∀ c : Ctx, c.Ok → c.κ < 2 ^ (128 * (c.κ + 1)) := fun c hc =>
    (Nat.le_mul_of_pos_right _ (hb c hc).1).trans_lt (h2 c hc)
  have h4 : ∀ c : Ctx, c.Ok → c.rounds < 2 ^ (128 * (c.κ + 1)) := fun c hc =>
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (hb c hc).1 (hb c hc).1) (hb c hc).1)).trans_lt
      (hle c hc)
  have p2 : Computes Ctx.layout .nat (fun c : Ctx => c.κ * c.κ) Ctx.Ok (fun c => c.κ) T :=
    mul 128 hκ hκ h1 h1 hT
  have p3 : Computes Ctx.layout .nat (fun c : Ctx => c.κ * c.κ * c.κ) Ctx.Ok (fun c => c.κ) T :=
    mul 128 p2 hκ h2 h1 hT
  exact mul 128 p3 (ctx_rounds self) h3 h4 hT

theorem computes_scale {T : Ctx → ℕ} (hT : ∀ c : Ctx, c.Ok → c.κ ≤ 128 * (T c + 1)) :
    Computes Ctx.layout .nat scale Ctx.Ok (fun c => c.κ) T := by
  have hle : ∀ c : Ctx, c.Ok → c.κ * c.κ * c.κ * c.rounds < 2 ^ (128 * (c.κ + 1)) := fun c hc => by
    refine small_of_lt 128 128 le_rfl (lt_of_le_of_lt ?_ hc.scale_lt)
    rw [scale_formula]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  exact congr (shl 128 (computes_factors hT hle) computes_shift hle fun c _ => by omega) (fun _ h => h)
    fun c _ => scale_formula c

theorem computes_side : Computes (Ctx.layout.prod (Layout.nat.list.prod .nat)) Layout.bool.list
    (fun x : Ctx × List ℕ × ℕ => sideList x.2.1 x.2.2)
    (fun x => x.1.Ok ∧ x.2.1.length = x.1.n ∧ (∀ k ∈ x.2.1, k < 2 ^ x.1.κ) ∧ x.2.2 < x.1.κ)
    (fun x => x.1.κ) fun x => x.1.base := by
  let dom : (Ctx × List ℕ × ℕ) × ℕ → Prop := fun p =>
    (p.1.1.Ok ∧ p.1.2.1.length = p.1.1.n ∧ (∀ k ∈ p.1.2.1, k < 2 ^ p.1.1.κ) ∧ p.1.2.2 < p.1.1.κ) ∧ p.2 ∈ p.1.2.1
  have hk : Computes ((Ctx.layout.prod (Layout.nat.list.prod .nat)).prod .nat) .nat
    (fun p : (Ctx × List ℕ × ℕ) × ℕ => p.2) dom (fun p => p.1.1.κ) fun _ => 0 := snd self
  have hb : Computes ((Ctx.layout.prod (Layout.nat.list.prod .nat)).prod .nat) .nat
    (fun p : (Ctx × List ℕ × ℕ) × ℕ => p.1.2.2) dom (fun p => p.1.1.κ) fun _ => 0 := snd (snd (fst self))
  have hsk : ∀ p, dom p → ∀ a, a ≤ p.2 → a < 2 ^ (1 * (p.1.1.κ + 1)) := fun p hp a ha =>
    small_of_lt 1 1 le_rfl (by rw [Nat.one_mul]; exact ha.trans_lt (hp.1.2.2.1 _ hp.2))
  have hsb : ∀ p, dom p → p.1.2.2 < 2 ^ (1 * (p.1.1.κ + 1)) := fun p hp =>
    Nat.size_le.1 ((Arith.size_le_self _).trans (by have := hp.1.2.2.2; omega))
  have hone : ∀ p, dom p → 1 < 2 ^ (1 * (p.1.1.κ + 1)) := fun p hp =>
    Nat.one_lt_two_pow (by omega)
  have hq := shr 1 hk hb (hsk · · _ le_rfl) hsb
  have hsq : ∀ p, dom p → ∀ a, a ≤ p.2 / 2 ^ p.1.2.2 → a < 2 ^ (1 * (p.1.1.κ + 1)) := fun p hp a ha =>
    hsk p hp a (ha.trans (Nat.div_le_self _ _))
  have hh := shl 1 (shr 1 hq (natConst 1) (hsq · · _ le_rfl) hone) (natConst 1)
    (hsq · · _ (Nat.div_le_self _ _)) fun p hp => by omega
  have hr := sub 1 hq hh (hsq · · _ le_rfl) (hsq · · _ (by
    simpa using Nat.div_mul_le_self _ 2))
  refine map' (f := fun p : (Ctx × List ℕ × ℕ) × ℕ => !p.2.testBit p.1.2.2) (u := fun _ => 0) 1
    (fst (snd self)) (congr (not (eq hr (natConst 1))) (fun _ h => h) fun p _ => ?_) fun x hx => ?_
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.div_add_mod' (p.2 / 2 ^ p.1.2.2) 2
    congr 1
    simp only [pow_one, decide_eq_decide]
    omega
  · have := hx.1.n_le_base
    rw [hx.2.1]
    omega

theorem computes_half (b : Bool) : Computes (Ctx.layout.prod (Layout.nat.list.prod Layout.bool.list))
    Layout.nat.list (fun x : Ctx × List ℕ × List Bool => halfWeights x.1.n x.2.1 x.2.2 b)
    (fun x => x.1.Ok ∧ x.2.1.length = x.1.n ∧ x.2.2.length = x.1.n) (fun x => x.1.κ)
    fun x => x.1.base := by
  refine map' (f := fun p : (Ctx × List ℕ × List Bool) × ℕ =>
      if p.1.2.2.getD p.2 false == b then p.1.2.1.getD p.2 0 else 0) (u := fun _ => 0) 1
    (range 1 (ctx_n (fst self)) fun x hx => by have := hx.1.n_le_base; omega)
    (ite' (beq (get false (snd (snd (fst self))) (snd self) fun p hp => ?_) (boolConst b))
      (get 0 (fst (snd (fst self))) (snd self) fun p hp => ?_) (natConst 0)) fun x hx => ?_
  · rw [hp.1.2.2]
    exact List.mem_range.mp hp.2
  · rw [hp.1.2.1]
    exact List.mem_range.mp hp.2
  · have := hx.1.n_le_base
    rw [List.length_range]
    omega

theorem computes_newCand : Computes (Ctx.layout.prod (Layout.nat.list.prod Layout.bool.list))
    Layout.nat.list (fun x : Ctx × List ℕ × List Bool => newCand x.1.n x.2.1 x.2.2)
    (fun x => x.1.Ok ∧ x.2.1.length = x.1.n ∧ (∀ k ∈ x.2.1, k < x.1.n) ∧ x.1.n ≤ x.2.2.length)
    (fun x => x.1.κ) fun x => x.1.base := by
  have hs : ∀ x : Ctx × List ℕ × List Bool, x.1.Ok → Nat.size x.1.n ≤ x.1.κ := fun x hx =>
    hx.size_bits (by omega)
  refine computes_canon 2 ?_ (fun x hx => ?_) fun x hx => ?_
  · let dom : (Ctx × List ℕ × List Bool) × ℕ → Prop := fun p =>
      (p.1.1.Ok ∧ p.1.2.1.length = p.1.1.n ∧ (∀ k ∈ p.1.2.1, k < p.1.1.n) ∧ p.1.1.n ≤ p.1.2.2.length) ∧
        p.2 ∈ List.range p.1.1.n
    have hc : Computes ((Ctx.layout.prod (Layout.nat.list.prod Layout.bool.list)).prod .nat) .nat
        (fun p : (Ctx × List ℕ × List Bool) × ℕ => p.1.2.1.getD p.2 0) dom (fun p => p.1.1.κ) fun _ => 0 :=
      get 0 (fst (snd (fst self))) (snd self) fun p hp => by
        rw [hp.1.2.1]
        exact List.mem_range.mp hp.2
    have hl : Computes ((Ctx.layout.prod (Layout.nat.list.prod Layout.bool.list)).prod .nat) .nat
        (fun p : (Ctx × List ℕ × List Bool) × ℕ => (p.1.2.2.getD p.2 false).toNat) dom (fun p => p.1.1.κ)
        fun _ => 0 :=
      toNat (get false (snd (snd (fst self))) (snd self) fun p hp =>
        (List.mem_range.mp hp.2).trans_le hp.1.2.2.2)
    have hb : ∀ p, dom p → ∀ a, a ≤ p.1.2.1.getD p.2 0 + p.1.2.1.getD p.2 0 + 1 →
        a < 2 ^ (1 * (p.1.1.κ + 1)) := fun p hp a ha => by
      have h1 : p.1.2.1.getD p.2 0 < p.1.1.n :=
        getD_lt (by have := hp.1.1.two_le; omega) hp.1.2.2.1 _
      exact small_of_lt 1 1 le_rfl (by rw [Nat.one_mul]; exact hp.1.1.lt_pow (by omega))
    refine map' (f := fun p : (Ctx × List ℕ × List Bool) × ℕ =>
        p.1.2.1.getD p.2 0 + p.1.2.1.getD p.2 0 + (p.1.2.2.getD p.2 false).toNat) (u := fun _ => 0) 1
      (range 1 (ctx_n (fst self)) fun x hx => by have := hx.1.n_le_base; omega)
      (add 1 (add 1 hc hc (fun p hp => hb p hp _ (by omega)) fun p hp => hb p hp _ (by omega)) hl
        (fun p hp => hb p hp _ (by omega)) fun p hp => hb p hp _ ?_) fun x hx => ?_
    · have := Bool.toNat_le (p.1.2.2.getD p.2 false)
      omega
    · have := hx.1.n_le_base
      rw [List.length_range]
      omega
  · have := hs x hx.1
    simp only [List.length_map, List.length_range]
    omega
  · have := hs x hx.1
    simp only [List.length_map, List.length_range]
    exact hx.1.n_mul 1 (by omega)

theorem computes_newBit : Computes (Ctx.layout.prod (Layout.nat.prod .nat)) .nat
    (fun x : Ctx × ℕ × ℕ => newBit x.1 x.2.1 x.2.2)
    (fun x => x.1.Ok ∧ x.2.1 < 2 ^ (128 * x.1.κ) ∧ x.2.2 < x.1.κ) (fun x => x.1.κ) fun x => x.1.base := by
  let dom : Ctx × ℕ × ℕ → Prop := fun x => x.1.Ok ∧ x.2.1 < 2 ^ (128 * x.1.κ) ∧ x.2.2 < x.1.κ
  have hκ : Computes (Ctx.layout.prod (Layout.nat.prod .nat)) .nat (fun x : Ctx × ℕ × ℕ => x.1.κ) dom
    (fun x => x.1.κ) fun x => x.1.base := ctx_κ (fst self)
  have hbit : Computes (Ctx.layout.prod (Layout.nat.prod .nat)) .nat (fun x : Ctx × ℕ × ℕ => x.2.2) dom
    (fun x => x.1.κ) fun x => x.1.base := snd (snd self)
  have hs : ∀ x : Ctx × ℕ × ℕ, ∀ a, a ≤ 128 * x.1.κ + 128 → a < 2 ^ (128 * (x.1.κ + 1)) := fun x a ha =>
    Nat.size_le.1 ((Arith.size_le_self _).trans (by omega))
  have h1 : Computes (Ctx.layout.prod (Layout.nat.prod .nat)) .nat (fun x : Ctx × ℕ × ℕ => x.2.2 + 1) dom
    (fun x => x.1.κ) fun x => x.1.base :=
    add 128 hbit (natConst 1) (fun x hx => hs x _ (by have := hx.2.2; omega)) fun x _ => hs x _ (by omega)
  have h2 : Computes (Ctx.layout.prod (Layout.nat.prod .nat)) .nat
      (fun x : Ctx × ℕ × ℕ => 2 ^ (128 * x.1.κ)) dom (fun x => x.1.κ) fun x => x.1.base :=
    congr (shl 128 (natConst 1) (shl 128 hκ (natConst 7) (fun x _ => hs x _ (by omega)) fun x _ => by omega)
      (fun x _ => hs x _ (by omega)) fun x _ => by omega) (fun _ h => h) fun x _ => by
        rw [Nat.one_mul, Nat.mul_comm 128]
        rfl
  exact ite' (and (lt (shl 128 (fst (snd self)) (natConst 3) (fun x hx => small_of_lt 128 128 le_rfl hx.2.1)
    fun x _ => by omega) h2) (lt h1 hκ)) h1 hbit

end TreeProgram

end MinCostFlowRandomizedNearLinear
