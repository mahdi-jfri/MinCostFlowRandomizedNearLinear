module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeStage

/-!
# Helpers for Lemma 8.29: the program for the stages of a transition
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

variable {Out : Type} (B : Subroutines Out)

theorem budget_pos {c : Ctx} (hc : c.Ok) : 0 < budget c := by
  have := base_le_budget hc
  have := hc.κ_le_base
  have := hc.κ_ge
  omega

theorem index_lt {c : Ctx} (hc : c.Ok) {t r : ℕ} (ht : t < c.rounds / (64 * c.κ)) (hr : r < 64 * c.κ) :
    t * (64 * c.κ) + r < c.rounds := by
  have h1 := (rounds_facts hc).2.1
  have h2 := Nat.mul_le_mul_right (64 * c.κ) (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at h2
  omega

/-- The input of a round inside a stage. -/
def roundIn (q : (TransIn × List ℕ × ℕ) × (List ℕ × List ℕ × ℕ) × ℕ) : RoundIn :=
  (q.1.1.1, q.1.1.2.2, numAt q.1.1.1 q.1.1.2.1 q.1.1.2.2.length (q.1.2.2 * (64 * q.1.1.1.κ) + q.2.2), q.2.1)

/-- The inputs of the rounds of a stage. -/
def PassDom (q : (TransIn × List ℕ × ℕ) × (List ℕ × List ℕ × ℕ) × ℕ) : Prop :=
  StageDom q.1 ∧ q.2.2 < 64 * q.1.1.1.κ ∧ RoundDom (roundIn q)

theorem small_mul {κ : ℕ} (a : ℕ) (h : a ≤ 128 * κ + 128) : a < 2 ^ (128 * (κ + 1)) :=
  Nat.size_le.1 ((Arith.size_le_self _).trans (by omega))

/-- The number `K = 64 κ`. -/
theorem computes_K {X : Type*} {A : Layout X} {dom : X → Prop} {size T : X → ℕ} {c : X → Ctx}
    (h : Computes A Ctx.layout c dom size T) (hs : ∀ x, (c x).κ ≤ size x) :
    Computes A .nat (fun x => 64 * (c x).κ) dom size T := by
  refine congr (F := fun x => (c x).κ * 2 ^ 6) (shl 128 (ctx_κ h) (natConst 6) (fun x _ => ?_)
    fun x _ => by omega) (fun _ h => h) fun x _ => Nat.mul_comm _ _
  have := hs x
  exact small_mul _ (by omega)

theorem computes_pass : Computes ((transLayout.prod (Layout.nat.list.prod .nat)).prod (stLayout.prod .nat))
    stLayout (fun q => roundL B (roundIn q).1 (roundIn q).2.1 (roundIn q).2.2.1 (roundIn q).2.2.2) PassDom
    (fun q => q.1.1.1.κ) fun q => budget q.1.1.1 := by
  have hK : Computes ((transLayout.prod (Layout.nat.list.prod .nat)).prod (stLayout.prod .nat)) .nat
      (fun q => 64 * q.1.1.1.κ) PassDom (fun q => q.1.1.1.κ) fun q => budget q.1.1.1 :=
    computes_K (fst (fst (fst self))) fun _ => le_rfl
  have hκT : ∀ q, PassDom q → q.1.1.1.κ ≤ budget q.1.1.1 := fun q hq =>
    hq.1.1.1.κ_le_base.trans (base_le_budget hq.1.1.1)
  have hlt : ∀ q, PassDom q → q.1.2.2 * (64 * q.1.1.1.κ) + q.2.2 < q.1.1.1.rounds := fun q hq =>
    index_lt hq.1.1.1 hq.1.2.1 hq.2.1
  have hs : ∀ q, PassDom q → ∀ a, a ≤ q.1.1.1.rounds → a < 2 ^ (128 * (q.1.1.1.κ + 1)) := fun q hq a ha =>
    small_of_lt 128 128 le_rfl (ha.trans_lt (rounds_facts hq.1.1.1).2.2.1)
  have ht : ∀ q, PassDom q → q.1.2.2 ≤ q.1.1.1.rounds := fun q hq =>
    hq.1.2.1.le.trans (Nat.div_le_self _ _)
  have h1 : Computes ((transLayout.prod (Layout.nat.list.prod .nat)).prod (stLayout.prod .nat)) .nat
      (fun q => q.1.2.2 * (64 * q.1.1.1.κ)) PassDom (fun q => q.1.1.1.κ)
      fun q => budget q.1.1.1 :=
    mul 128 (snd (snd (fst self))) hK (fun q hq => hs q hq _ (ht q hq)) (fun q _ => small_mul _ (by omega))
      fun q hq => by have := hκT q hq; omega
  have h2 := add 128 h1 (snd (snd self)) (fun q hq => hs q hq _ (by have := hlt q hq; omega))
    fun q hq => hs q hq _ (by have := hlt q hq; omega)
  have h3 := app (A := ((transLayout.prod (Layout.nat.list.prod .nat)).prod (stLayout.prod .nat)))
     (F := fun q => (q.1.1, q.1.2.2 * (64 * q.1.1.1.κ) + q.2.2)) 1 computes_numAt
    (pair (fst (fst self)) h2) (fun q hq => ⟨hq.1.1, hlt q hq⟩) (fun _ _ => le_mul_succ _ le_rfl)
    fun q hq => by have := hκT q hq; dsimp only; omega
  exact app (A := ((transLayout.prod (Layout.nat.list.prod .nat)).prod (stLayout.prod .nat)))
     (F := roundIn) 1 (computes_round B)
    (pair (fst (fst (fst self))) (pair (snd (snd (fst (fst self)))) (pair h3 (fst (snd self)))))
    (fun q hq => hq.2.2) (fun _ _ => le_mul_succ _ le_rfl) fun _ _ => le_mul_succ _ le_rfl

theorem computes_stage : Computes (transLayout.prod (Layout.nat.list.prod .nat)) Layout.nat.list
    (fun p : TransIn × List ℕ × ℕ =>
      (stageStateL B p.1.1 p.1.2.1 p.1.2.2 p.2.2 p.2.1 (64 * p.1.1.κ)).1) StageDom (fun p => p.1.1.κ)
    fun p => p.1.1.κ * budget p.1.1 := by
  have hb : ∀ p, StageDom p → 32 ≤ p.1.1.κ ∧ 0 < budget p.1.1 ∧ budget p.1.1 ≤ p.1.1.κ * budget p.1.1 ∧
      p.1.1.κ ≤ p.1.1.κ * budget p.1.1 := fun p hp =>
    have h1 := hp.1.1.κ_ge
    have h2 := budget_pos hp.1.1
    ⟨h1, h2, Nat.le_mul_of_pos_left _ (by omega), Nat.le_mul_of_pos_right _ h2⟩
  have hK : Computes (transLayout.prod (Layout.nat.list.prod .nat)) .nat (fun p => 64 * p.1.1.κ) StageDom
      (fun p => p.1.1.κ) fun p => p.1.1.κ * budget p.1.1 := computes_K (fst (fst self)) fun _ => le_rfl
  have hinit : Computes (transLayout.prod (Layout.nat.list.prod .nat)) stLayout
      (fun p => (p.2.1, List.range p.1.1.n, 0)) StageDom (fun p => p.1.1.κ)
      fun p => p.1.1.κ * budget p.1.1 :=
    pair (fst (snd self)) (pair (range 1 (ctx_n (fst (fst self))) fun p hp => by
      have h1 := hp.1.1.n_le_base
      have h2 := base_le_budget hp.1.1
      have h3 := (hb p hp).2.2.1
      omega) (natConst 0))
  refine fst (fold (A := transLayout.prod (Layout.nat.list.prod .nat)) (S := stLayout) (B := .nat) (l := fun p => List.range (64 * p.1.1.κ))
    (i := fun p => (p.2.1, List.range p.1.1.n, 0))
    (f := fun q => roundL B (roundIn q).1 (roundIn q).2.1 (roundIn q).2.2.1 (roundIn q).2.2.2)
    (d := PassDom) (u := fun p => budget p.1.1) 128
    (range 64 hK fun p hp => by have := (hb p hp).2.2.2; omega) hinit (computes_pass B) ?_ fun p hp => ?_)
  · intro p hp l₁ y l₂ hl
    obtain ⟨rfl, hy⟩ := range_split hl
    refine ⟨hp, hy, hp.1.1, numAt_lt _ _ _ _, ?_⟩
    obtain ⟨⟨hc, -, P, i, hP, -, hpl⟩, ht, cand, hcand⟩ := hp
    have h0 : 0 < p.1.1.n := by have := hc.two_le; omega
    let ω : ℕ → ℝ := fun r => (numAt p.1.1 p.1.2.1 i r : ℝ) / 2 ^ (128 * p.1.1.κ)
    refine ⟨P, i, (rules B p.1.1 h0).stageState P i cand (fun r => ω (p.2.2 * (64 * p.1.1.κ) + r)) y, hP,
      hpl, ?_⟩
    have h1 := stageStateL_eq B p.1.1 hc h0 p.1.2.1 hP p.2.2 cand (ω := ω) y fun _ _ => rfl
    rw [← hpl, ← hcand] at h1
    have h2 := isState B p.1.1 hc h0 (P := P) (i := i) cand (fun r => ω (p.2.2 * (64 * p.1.1.κ) + r)) y
    rw [← h1] at h2
    exact ⟨h1, h2.2⟩
  · have h1 := hb p hp
    rw [List.length_range, Nat.mul_add, Nat.mul_assoc]
    omega

/-- The candidates before the last split. -/
def candL (x : TransIn) : List ℕ := stagesL B x.1 x.2.1 x.2.2 (x.1.rounds / (64 * x.1.κ))

theorem computes_candL : Computes transLayout Layout.nat.list (candL B) TransDom (fun x => x.1.κ)
    fun x => x.1.rounds * budget x.1 := by
  have hb : ∀ x : TransIn, x.1.Ok → x.1.base ≤ x.1.rounds * budget x.1 := fun x hx =>
    (base_le_budget hx).trans (Nat.le_mul_of_pos_left _ (rounds_facts hx).1)
  have hK : Computes transLayout .nat (fun x : TransIn => 64 * x.1.κ) TransDom (fun x => x.1.κ)
      fun x => x.1.rounds * budget x.1 := computes_K (fst self) fun _ => le_rfl
  have hr : ∀ x : TransIn, TransDom x → Nat.size x.1.rounds ≤ 128 * x.1.κ := fun x hx =>
    Nat.size_le.2 (rounds_facts hx.1).2.2.1
  have hdiv := fst (app (A := transLayout) (F := fun x : TransIn => (x.1.rounds, 64 * x.1.κ)) 256
    computes_divMod (pair (ctx_rounds (fst self)) hK) (fun x hx => by have := hx.1.κ_ge; dsimp only; omega)
    (fun x hx => by
      have h1 := hr x hx
      have h2 := Arith.size_le_self (64 * x.1.κ)
      unfold bits₂
      dsimp only
      omega) fun x hx => by
        have h1 := hr x hx
        have h2 := hx.1.κ_le_base
        have h3 := hb x hx.1
        dsimp only
        omega)
  have hn : ∀ x : TransIn, TransDom x → x.1.n ≤ 1 * (x.1.rounds * budget x.1 + 1) := fun x hx => by
    have h1 := hx.1.n_le_base
    have h2 := hb x hx.1
    omega
  have hinit : Computes transLayout Layout.nat.list (fun x : TransIn => (List.range x.1.n).map fun _ => 0)
      TransDom (fun x => x.1.κ) fun x => x.1.rounds * budget x.1 :=
    map' (f := fun _ : TransIn × ℕ => 0) (u := fun _ => 0) 1 (range 1 (ctx_n (fst self)) hn) (natConst 0)
      fun x hx => by simpa using hn x hx
  have hq : ∀ x : TransIn, x.1.Ok → x.1.rounds / (64 * x.1.κ) * (x.1.κ * budget x.1 + 1) ≤
      1 * (x.1.rounds * budget x.1 + 1) := fun x hx => by
    have h1 := hx.κ_ge
    have h2 := budget_pos hx
    have h3 : x.1.κ * budget x.1 + 1 ≤ 64 * x.1.κ * budget x.1 := by
      have : 0 < x.1.κ * budget x.1 := Nat.mul_pos (by omega) h2
      rw [Nat.mul_assoc]
      omega
    refine (Nat.mul_le_mul_left _ h3).trans ?_
    rw [← Nat.mul_assoc, (rounds_facts hx).2.1]
    omega
  refine fold (A := transLayout) (S := Layout.nat.list) (B := .nat)
    (l := fun x : TransIn => List.range (x.1.rounds / (64 * x.1.κ)))
    (i := fun x => (List.range x.1.n).map fun _ => 0)
    (f := fun p => (stageStateL B p.1.1 p.1.2.1 p.1.2.2 p.2.2 p.2.1 (64 * p.1.1.κ)).1) (d := StageDom)
    (u := fun x => x.1.κ * budget x.1) 1
    (range 1 hdiv fun x hx => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hq x hx.1)) hinit
    (computes_stage B) ?_ fun x hx => by rw [List.length_range]; exact hq x hx.1
  intro x hx l₁ y l₂ hl
  obtain ⟨rfl, hy⟩ := range_split hl
  refine ⟨hx, hy, ?_⟩
  obtain ⟨hc, -, P, i, hP, -, hpl⟩ := hx
  have h0 : 0 < x.1.n := by have := hc.two_le; omega
  have h1 := stagesL_eq B x.1 hc h0 x.2.1 hP
    (ω := fun r => (numAt x.1 x.2.1 i r : ℝ) / 2 ^ (128 * x.1.κ)) y fun _ _ => rfl
  rw [← hpl] at h1
  exact ⟨_, h1⟩

end TreeProgram

end MinCostFlowRandomizedNearLinear
