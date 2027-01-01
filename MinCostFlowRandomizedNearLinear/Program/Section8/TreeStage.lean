module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_17.Stage
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeRoundProgram

/-!
# Helpers for Lemma 8.29: the stages of a transition

A stage makes `K = 64 κ` rounds, and a transition makes `m / K` stages. Round `r` of the transition from `𝒫_i`
uses the `128 κ` bits from position `(i m + r) 128 κ` on.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## The stages on lists -/

/-- The random number of round `r` of the transition from `𝒫_i`. -/
def numAt (c : Ctx) (β : List Bool) (i r : ℕ) : ℕ :=
  number ((β.drop ((i * c.rounds + r) * (128 * c.κ))).take (128 * c.κ))

theorem numAt_lt (c : Ctx) (β : List Bool) (i r : ℕ) : numAt c β i r < 2 ^ (128 * c.κ) :=
  (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le _ _))

variable {Out : Type} (B : Subroutines Out)

/-- The state after the first `k` rounds of stage `t`. -/
def stageStateL (c : Ctx) (β : List Bool) (pl : List (List ℕ)) (t : ℕ) (cand : List ℕ) (k : ℕ) :
    List ℕ × List ℕ × ℕ :=
  (List.range k).foldl (fun st r => roundL B c pl (numAt c β pl.length (t * (64 * c.κ) + r)) st)
    (cand, List.range c.n, 0)

/-- The candidates after the first `t` stages. -/
def stagesL (c : Ctx) (β : List Bool) (pl : List (List ℕ)) (t : ℕ) : List ℕ :=
  (List.range t).foldl (fun cand t => (stageStateL B c β pl t cand (64 * c.κ)).1)
    ((List.range c.n).map fun _ => 0)

section Semantics

variable (c : Ctx) (hc : c.Ok) (h0 : 0 < c.n) (β : List Bool) {P : ℕ → Setoid (Fin c.n)} {i : ℕ}
  (hP : IsSequence c.graph P i)

theorem bit_lt (cand : Setoid (Fin c.n)) (ω : ℕ → ℝ) (hκ : 0 < c.κ) (k : ℕ) :
    ((rules B c h0).stageState P i cand ω k).bit < c.κ := by
  induction k with
  | zero => exact hκ
  | succ k ih =>
    change (if _ ∧ _ then _ else _) < c.κ
    split_ifs with h
    · exact h.2
    · exact ih

include hc in
/-- The states of a stage have the form that the program for a round needs. -/
theorem isState (cand : Setoid (Fin c.n)) (ω : ℕ → ℝ) (k : ℕ) :
    IsState c (stCode ((rules B c h0).stageState P i cand ω k)) ((rules B c h0).stageState P i cand ω k) := by
  refine ⟨rfl, fun v => ?_, bit_lt B c h0 cand ω (by have := hc.κ_ge; omega) k⟩
  rw [Lemma8_17.name_eq]
  exact Fin.is_lt _

include hc hP in
theorem stageStateL_eq (t : ℕ) (cand : Setoid (Fin c.n)) {ω : ℕ → ℝ} (k : ℕ)
    (hω : ∀ r < k, ω (t * (64 * c.κ) + r) = (numAt c β i (t * (64 * c.κ) + r) : ℝ) / 2 ^ (128 * c.κ)) :
    stageStateL B c β ((seq P i).map labels) t (labels cand) k =
      stCode ((rules B c h0).stageState P i cand (fun r => ω (t * (64 * c.κ) + r)) k) := by
  induction k with
  | zero =>
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change List.range c.n = List.ofFn fun v : Fin c.n => (v : ℕ)
    rw [ofFn_eq_range_map _ (fun v => v) fun _ => rfl]
    simp
  | succ k ih =>
    have h1 : stageStateL B c β ((seq P i).map labels) t (labels cand) (k + 1) =
        roundL B c ((seq P i).map labels) (numAt c β ((seq P i).map labels).length (t * (64 * c.κ) + k))
          (stageStateL B c β ((seq P i).map labels) t (labels cand) k) := by
      unfold stageStateL
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [h1, ih fun r hr => hω r (by omega), roundL_eq B c hc h0 hP, List.length_map, length_seq,
      ← hω k (by omega)]
    rfl

include hc hP in
theorem stagesL_eq {ω : ℕ → ℝ} (t : ℕ) (hω : ∀ r < t * (64 * c.κ),
    ω r = (numAt c β i r : ℝ) / 2 ^ (128 * c.κ)) :
    stagesL B c β ((seq P i).map labels) t = labels ((rules B c h0).stages P i ω t) := by
  induction t with
  | zero => exact labels_top.symm
  | succ t ih =>
    have h1 : stagesL B c β ((seq P i).map labels) (t + 1) =
        (stageStateL B c β ((seq P i).map labels) t (stagesL B c β ((seq P i).map labels) t) (64 * c.κ)).1 := by
      unfold stagesL
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [Nat.add_mul, Nat.one_mul] at hω
    rw [h1, ih fun r hr => hω r (by omega),
      stageStateL_eq B c hc h0 β hP t _ (64 * c.κ) fun r hr => hω _ (by omega)]
    rfl

end Semantics

/-! ## The programs -/

/-- The input of a transition: the graph, the random bits, and the partitions `𝒫_1, …, 𝒫_i`. -/
abbrev TransIn : Type := Ctx × List Bool × List (List ℕ)

/-- How the input of a transition is stored. -/
def transLayout : Layout TransIn := Ctx.layout.prod (Layout.bool.list.prod Layout.nat.list.list)

/-- The inputs on which the program for a transition works. The bits suffice for this transition. -/
def TransDom (x : TransIn) : Prop :=
  x.1.Ok ∧ x.2.1.length = 128 * x.1.rounds * x.1.κ ^ 2 ∧ ∃ (P : ℕ → Setoid (Fin x.1.n)) (i : ℕ),
    IsSequence x.1.graph P i ∧ i < x.1.κ ∧ x.2.2 = (seq P i).map labels

theorem rounds_facts {c : Ctx} (hc : c.Ok) : 0 < c.rounds ∧ c.rounds / (64 * c.κ) * (64 * c.κ) = c.rounds ∧
    c.rounds < 2 ^ (128 * c.κ) ∧ 128 * c.rounds * c.κ ^ 2 < 2 ^ (128 * c.κ) := by
  have hκ := hc.κ_ge
  have hm := Lemma8_17.m_pos hc.valid
  change 0 < c.rounds at hm
  have h1 : 128 * c.rounds * c.κ ^ 2 < 2 ^ (128 * c.κ) := by
    refine lt_of_le_of_lt ?_ hc.scale_lt
    rw [scale_formula]
    have h2 : 2 ^ 34 ≤ 2 ^ (c.κ * 2 ^ 6 + 34) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 128 * c.rounds * c.κ ^ 2 = c.κ * c.κ * 1 * c.rounds * 128 := by ring
      _ ≤ c.κ * c.κ * c.κ * c.rounds * 2 ^ (c.κ * 2 ^ 6 + 34) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
          (le_trans (by norm_num) h2)
  refine ⟨hm, Nat.div_mul_cancel ?_, lt_of_le_of_lt ?_ h1, h1⟩
  · rcases hc.valid.m_eq with h | h
    · change c.rounds = 64 * c.κ at h
      rw [h]
    · change c.rounds = (64 * c.κ) ^ 2 at h
      rw [h, pow_two]
      exact Nat.dvd_mul_left _ _
  · calc c.rounds = 1 * c.rounds * 1 := by ring
      _ ≤ 128 * c.rounds * c.κ ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num))
        (Nat.one_le_pow _ _ (by omega))

/-- The bits of a round lie in the list. -/
theorem bits_le_length {c : Ctx} {i r : ℕ} (hi : i < c.κ) (hr : r < c.rounds) :
    (i * c.rounds + r) * (128 * c.κ) + 128 * c.κ ≤ 128 * c.rounds * c.κ ^ 2 := by
  have h1 : i * c.rounds + r + 1 ≤ c.κ * c.rounds := by
    have := Nat.mul_le_mul_right c.rounds (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    omega
  calc (i * c.rounds + r) * (128 * c.κ) + 128 * c.κ = (i * c.rounds + r + 1) * (128 * c.κ) := by ring
    _ ≤ c.κ * c.rounds * (128 * c.κ) := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

theorem computes_numAt : Computes (transLayout.prod .nat) .nat
    (fun p : TransIn × ℕ => numAt p.1.1 p.1.2.1 p.1.2.2.length p.2)
    (fun p => TransDom p.1 ∧ p.2 < p.1.1.rounds) (fun p => p.1.1.κ) fun p => p.1.1.κ := by
  let dom : TransIn × ℕ → Prop := fun p => TransDom p.1 ∧ p.2 < p.1.1.rounds
  have hsub : ∀ p, dom p → ∀ a, a ≤ 128 * p.1.1.rounds * p.1.1.κ ^ 2 → a < 2 ^ (128 * (p.1.1.κ + 1)) :=
    fun p hp a ha => small_of_lt 128 128 le_rfl (ha.trans_lt (rounds_facts hp.1.1).2.2.2)
  have hi : ∀ p, dom p → p.1.2.2.length < p.1.1.κ := fun p hp => by
    obtain ⟨-, -, P, i, -, h1, h2⟩ := hp.1
    rw [h2, List.length_map, length_seq]
    exact h1
  have hall := fun p (hp : dom p) => bits_le_length (hi p hp) hp.2
  have hκ1 : ∀ p, dom p → 1 ≤ 128 * p.1.1.κ := fun p hp => by have := hp.1.1.κ_ge; omega
  have hidx : ∀ p, dom p → p.1.2.2.length * p.1.1.rounds + p.2 ≤ 128 * p.1.1.rounds * p.1.1.κ ^ 2 :=
    fun p hp => (Nat.le_mul_of_pos_right _ (hκ1 p hp)).trans ((Nat.le_add_right _ _).trans (hall p hp))
  have h1 : Computes (transLayout.prod .nat) .nat (fun p : TransIn × ℕ => p.1.2.2.length * p.1.1.rounds) dom
      (fun p => p.1.1.κ) fun p => p.1.1.κ :=
    mul 128 (length (snd (snd (fst self)))) (ctx_rounds (fst (fst self)))
      (fun p hp => Nat.size_le.1 ((Arith.size_le_self _).trans (by have := hi p hp; omega)))
      (fun p hp => small_of_lt 128 128 le_rfl (rounds_facts hp.1.1).2.2.1) fun p _ => by omega
  have h2 := add 128 h1 (snd self) (fun p hp => hsub p hp _ ((Nat.le_add_right _ _).trans (hidx p hp)))
    fun p hp => hsub p hp _ ((Nat.le_add_left _ _).trans (hidx p hp))
  have h128 : Computes (transLayout.prod .nat) .nat (fun p : TransIn × ℕ => 128 * p.1.1.κ) dom
      (fun p => p.1.1.κ) fun p => p.1.1.κ :=
    congr (F := fun p : TransIn × ℕ => p.1.1.κ * 2 ^ 7)
      (shl 128 (ctx_κ (fst (fst self))) (natConst 7)
        (fun p _ => Nat.size_le.1 ((Arith.size_le_self _).trans (by omega))) fun p _ => by omega)
      (fun _ h => h) fun p _ => Nat.mul_comm _ _
  have h3 := mul 128 h2 h128 (fun p hp => hsub p hp _ (hidx p hp))
    (fun p hp => hsub p hp _ ((Nat.le_add_left _ _).trans (hall p hp))) fun p _ => by omega
  have h4 := take (drop (fst (snd (fst self))) h3 fun p hp => by
    rw [hp.1.2.1]; exact (Nat.le_add_right _ _).trans (hall p hp)) h128 fun p hp => by
      rw [List.length_drop, hp.1.2.1]
      have := hall p hp
      omega
  exact app 128 computes_number h4 (fun _ _ => trivial)
    (fun p _ => (List.length_take_le _ _).trans (by omega))
    fun p _ => (List.length_take_le _ _).trans (by omega)

/-- What the program knows about the candidates at the start of a stage. -/
def StageDom (p : TransIn × List ℕ × ℕ) : Prop :=
  TransDom p.1 ∧ p.2.2 < p.1.1.rounds / (64 * p.1.1.κ) ∧ ∃ cand : Setoid (Fin p.1.1.n), p.2.1 = labels cand

end TreeProgram

end MinCostFlowRandomizedNearLinear
