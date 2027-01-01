module

public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import MinCostFlowRandomizedNearLinear.Statement.Machine

/-!
# The expected charge of a run

The outermost loop needs four facts about its runs: no fault, only single bits, only correct answers, and
bounds on the expected numbers of steps and of bits. This file puts all of them into one number.

Every configuration has a charge. A bad configuration (a fault, a draw that is not a single bit, or a
wrong answer) has the charge `∞`. A good step costs `a`, and `b` if it draws a bit. If the expected sum of
the charges is finite, then no bad configuration is ever reached. With `a = b = 1` the sum bounds the
expected time, and with `a = 0`, `b = 1` it bounds the expected number of bits.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear.Attempts

open Cslib Cslib.WordRAM

open scoped ENNReal

variable {B : Basis} {r : ℕ}

open scoped Classical in
/-- The charge of one configuration. -/
noncomputable def charge (P : Program B r) (Ok : ℕ → Data r → Prop) (a b : ℝ≥0∞) : RandCfg r → ℝ≥0∞
  | .running s =>
    if ∃ n, Draws P s n ∧ n ≠ 1 then ⊤ else if ∃ n, Draws P s n then b else a
  | .halted v d => if Ok v d then 0 else ⊤
  | .faulted => ⊤

/-- The expected charge of the first `N` configurations of a run. -/
noncomputable def total (w : ℕ) (P : Program B r) (Ok : ℕ → Data r → Prop) (a b : ℝ≥0∞) (N : ℕ)
    (cfg : RandCfg r) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range N, ProbComp.expect (runRand w P t cfg) (charge P Ok a b)

variable {w : ℕ} {P : Program B r} {Ok : ℕ → Data r → Prop} {a b : ℝ≥0∞}

theorem total_mono (cfg : RandCfg r) : Monotone fun N => total w P Ok a b N cfg :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

@[simp] theorem total_zero (cfg : RandCfg r) : total w P Ok a b 0 cfg = 0 := by simp [total]

/-- The charge of the first configuration, and then the expected charge of the rest. -/
theorem total_succ (N : ℕ) (cfg : RandCfg r) :
    total w P Ok a b (N + 1) cfg =
      charge P Ok a b cfg + ProbComp.expect (stepRand w P cfg) (total w P Ok a b N) := by
  rw [total, Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · simp_rw [runRand_succ, ProbComp.expect_bind]
    simp only [ProbComp.expect, total, Finset.mul_sum]
    exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm

theorem total_halted {v : ℕ} {d : Data r} (h : Ok v d) (N : ℕ) :
    total w P Ok a b N (.halted v d) = 0 := by
  simp [total, charge, h]

/-- A step without a random draw costs `a`. -/
theorem charge_of_next {s t : State r} (h : step w P s = .next t) :
    charge P Ok a b (.running s) = a := by
  have hn : ∀ n, ¬Draws P s n := by
    rintro n ⟨dst, src, hp, -⟩
    rw [step_rand hp] at h
    cases h
  simp [charge, hn]

theorem total_next {s t : State r} (h : step w P s = .next t) (N : ℕ) :
    total w P Ok a b (N + 1) (.running s) = a + total w P Ok a b N (.running t) := by
  rw [total_succ, charge_of_next h, stepRand_of_step_eq_next h, ProbComp.expect_pure]

theorem total_next_le {s t : State r} (h : step w P s = .next t) (N : ℕ) :
    total w P Ok a b N (.running s) ≤ a + total w P Ok a b N (.running t) := by
  exact (total_mono _ N.le_succ).trans (total_next h N).le

/-- Halting with an allowed answer costs `a`. -/
theorem total_halt {s : State r} {i : Fin r} (hp : P[s.pc]? = some (.halt i))
    (h : Ok (s.data.regs i) s.data) (N : ℕ) : total w P Ok a b N (.running s) ≤ a := by
  have hn : ∀ n, ¬Draws P s n := by
    rintro n ⟨dst, src, hp', -⟩
    rw [hp] at hp'
    cases hp'
  refine le_trans (b := total w P Ok a b (N + 1) (.running s)) (total_mono _ N.le_succ) ?_
  rw [total_succ, stepRand_halt hp, ProbComp.expect_pure, total_halted h, add_zero]
  simp [charge, hn]

/-- A run without random draws costs `a` for each step. -/
theorem total_runs {s t : State r} {m : ℕ} (h : Runs w P s t m) (N : ℕ) :
    total w P Ok a b N (.running s) ≤ a * m + total w P Ok a b N (.running t) := by
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl => simp
  | @hhead s u m' hsc _ ih =>
    refine (total_next_le hsc N).trans ((add_le_add le_rfl ih).trans_eq ?_)
    push_cast
    ring

/-- A deterministic piece of code in the program costs `a` for each step. -/
theorem total_exec {c : Code B r} {x y : Data r} {T pc : ℕ} (h : ExecWithin w c x y T)
    (hp : P.Contains pc (c.assemble pc)) (N : ℕ) :
    total w P Ok a b N (.running ⟨pc, x⟩) ≤
      a * T + total w P Ok a b N (.running ⟨pc + c.size, y⟩) := by
  obtain ⟨n, hn, he⟩ := h
  refine (total_runs (he.runs hp) N).trans (add_le_add ?_ le_rfl)
  gcongr

/-- The draw of a bit costs `b`. The run goes on with `0` or `1`, each with probability `1/2`. -/
theorem total_rand {dst src : Fin r} {x : Data r} {pc : ℕ} (hp : P[pc]? = some (.rand dst src))
    (hx : x.regs src = 1) (hw : Fits w 1) (N : ℕ) :
    total w P Ok a b N (.running ⟨pc, x⟩) ≤
      b + (total w P Ok a b N (.running ⟨pc + 1, x.set dst 0⟩) +
        total w P Ok a b N (.running ⟨pc + 1, x.set dst 1⟩)) / 2 := by
  refine le_trans (b := total w P Ok a b (N + 1) (.running ⟨pc, x⟩)) (total_mono _ N.le_succ) ?_
  have hd : ∀ n, Draws P ⟨pc, x⟩ n ↔ n = 1 := by
    intro n
    constructor
    · rintro ⟨d', s', h', rfl⟩
      rw [hp] at h'
      cases h'
      exact hx
    · rintro rfl
      exact ⟨dst, src, hp, hx⟩
  have hc : charge P Ok a b (.running ⟨pc, x⟩) = b := by simp [charge, hd]
  have hstep : stepRand w P (.running ⟨pc, x⟩) = (do
      let k ← ProbComp.unifFin 1
      pure (.running ⟨pc + 1, x.set dst k.val⟩)) := by
    rw [stepRand_rand_of_fits (s := ⟨pc, x⟩) hp (by simpa [hx] using hw)]
    simp only
    rw [hx]
  rw [total_succ, hc, hstep, ProbComp.expect_bind]
  simp only [ProbComp.expect_pure]
  rw [ProbComp.expect_unifFin]
  refine le_of_eq (congrArg (b + ·) ?_)
  rw [ENNReal.div_eq_inv_mul]
  simp [Fin.sum_univ_two, ENNReal.div_eq_inv_mul, one_add_one_eq_two]

/-! ## What a finite charge gives -/

theorem expect_le_of_total {s : State r} {K : ℝ≥0∞}
    (h : ∀ N, total w P Ok a b N (.running s) ≤ K) :
    ∑' t, ProbComp.expect (runRand w P t (.running s)) (charge P Ok a b) ≤ K :=
  ENNReal.tsum_le_of_sum_range_le h

theorem charge_ne_top {s : State r} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ N, total w P Ok a b N (.running s) ≤ K) {t : ℕ} {cfg : RandCfg r}
    (hcfg : cfg ∈ (evalRand w P t s).support) : charge P Ok a b cfg ≠ ⊤ := by
  intro htop
  rw [support_evalRand] at hcfg
  have h1 := ProbComp.expect_eq_top_of_mem_support hcfg htop
  have h2 : ProbComp.expect (runRand w P t (.running s)) (charge P Ok a b) ≤ K :=
    (le_tsum (f := fun t => ProbComp.expect (runRand w P t (.running s)) (charge P Ok a b)) t).trans
      (expect_le_of_total h)
  exact hK (top_le_iff.1 (h1 ▸ h2))

theorem faultFree_of_total {s : State r} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ N, total w P Ok a b N (.running s) ≤ K) : RandFaultFree w P s := fun t ht =>
  charge_ne_top hK h (support_evalRand w P t s ▸ ht) rfl

theorem ok_of_total {s : State r} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ N, total w P Ok a b N (.running s) ≤ K) {t v : ℕ} {d : Data r}
    (ht : .halted v d ∈ (evalRand w P t s).support) : Ok v d := by
  by_contra hn
  exact charge_ne_top hK h ht (by simp [charge, hn])

theorem prob_le_expect {s : State r} {S : Set (RandCfg r)} {t : ℕ}
    (hS : ∀ cfg ∈ S, 1 ≤ charge P Ok a b cfg) :
    (evalRand w P t s).toOuterMeasure S ≤
      ProbComp.expect (runRand w P t (.running s)) (charge P Ok a b) := by
  rw [PMF.toOuterMeasure_apply, ProbComp.expect]
  refine tsum_le_tsum fun cfg => ?_
  by_cases h : cfg ∈ S
  · rw [Set.indicator_of_mem h]
    exact le_mul_of_one_le_right zero_le (hS cfg h)
  · simp [Set.indicator_of_notMem h]

theorem expectedTime_le_of_total {s : State r} {K : ℝ≥0∞}
    (h : ∀ N, total w P Ok 1 1 N (.running s) ≤ K) : expectedTime w P s ≤ K := by
  refine (tsum_le_tsum fun t => prob_le_expect ?_).trans (expect_le_of_total h)
  rintro _ ⟨u, rfl⟩
  simp only [charge]
  split_ifs <;> simp

end MinCostFlowRandomizedNearLinear.Attempts

namespace MinCostFlowRandomizedNearLinear.Attempts

open Cslib Cslib.WordRAM

open scoped ENNReal

variable {r w : ℕ} {P : Program wordOps r} {Ok : ℕ → Data r → Prop} {a b : ℝ≥0∞}

theorem drawsOnlyBits_of_total {s : State r} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ N, total w P Ok a b N (.running s) ≤ K) : DrawsOnlyBits w P s := by
  intro t s' n ht hd
  by_contra hn
  exact charge_ne_top hK h ht (by
    simp only [charge]
    rw [ite_eq_left ⟨n, hd, hn⟩])

theorem expectedBits_le_of_total {s : State r} {K : ℝ≥0∞}
    (h : ∀ N, total w P Ok 0 1 N (.running s) ≤ K) : expectedBits w P s ≤ K := by
  refine (tsum_le_tsum fun t => prob_le_expect ?_).trans (expect_le_of_total h)
  rintro _ ⟨u, n, rfl, hd⟩
  simp only [charge]
  split_ifs with h1 h2
  · simp
  · simp
  · exact absurd ⟨n, hd⟩ h2

end MinCostFlowRandomizedNearLinear.Attempts
