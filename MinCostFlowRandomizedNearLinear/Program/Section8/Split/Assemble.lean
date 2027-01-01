module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.RepairProgram

/-!
# The whole program for one split (for Lemma 8.7)

The tables are made one after the other, and each is stored next to the input. Every table except the
solution of the box problem takes `O(σ κ^c)` operations for a small `c`. Since `Q₀ ≥ 2^32 κ³`, this is
below the time `O(σ κ³ Q₀)` of the box problem.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

variable {A : Layout Raw} {Y : Type} {B : Layout Y} {F : BoxInput → List ℤ}

/-- Find a stored table. -/
syntax "find_has" : tactic

macro_rules
  | `(tactic| find_has) => `(tactic| first
      | with_reducible assumption
      | with_reducible exact Has.here
      | (with_reducible refine Has.right ?_; with_reducible exact Has.here)
      | (with_reducible refine Has.left ?_; find_has))

/-- The time of the program. -/
def Raw.T (X : Raw) : ℕ := (X.sz + 1) * (X.κ + 1) ^ 4 + X.D * X.κ ^ 2 * 2 ^ X.box.q

theorem Lin.flat {G : Raw → Y} {k : ℕ} (h : Lin A B G Raw.IsValid Raw.κ Raw.sz k) (hk : k ≤ 4) :
    Lin A B G Raw.IsValid Raw.κ Raw.T 0 := by
  refine h.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun X _ => ?_
  have h1 : (X.sz + 1) * (X.κ + 1) ^ k ≤ (X.sz + 1) * (X.κ + 1) ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hk)
  rw [pow_zero, mul_one, one_mul]
  unfold Raw.T; omega

/-- The call of the program of Lemma 7.1. -/
theorem lin_call (hF : Computes BoxInput.layout Layout.int.list F BoxInput.IsValid (fun X => X.ell)
      (fun X => X.rows.length * X.ell ^ 2 * 2 ^ X.q))
    (hB : Lin A BoxInput.layout Raw.box Raw.IsValid Raw.κ Raw.T 0) :
    Lin A Layout.int.list (fun X => F X.box) Raw.IsValid Raw.κ Raw.T 0 := by
  have h1 : Lin BoxInput.layout Layout.int.list F BoxInput.IsValid (fun X => X.ell)
      (fun X => X.rows.length * X.ell ^ 2 * 2 ^ X.q) 0 :=
    hF.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun X _ => by
      simp only [pow_zero]; omega
  refine h1.comp hB (fun X h => ?_) 1 (fun X _ => ?_) fun X _ => ?_
  · obtain ⟨H, S, hA⟩ := h.agrees
    exact hA.box_isValid
  · change X.κ ≤ 1 * (X.κ + 1); omega
  · change X.box.rows.length * X.κ ^ 2 * 2 ^ X.box.q ≤ 1 * (X.T + 1)
    rw [Agrees.box_rows_length]; unfold Raw.T; omega

/-- **The program**, with all tables. -/
theorem lin_program (hS : Solves F)
    (hF : Computes BoxInput.layout Layout.int.list F BoxInput.IsValid (fun X => X.ell)
      (fun X => X.rows.length * X.ell ^ 2 * 2 ^ X.q))
    (hκ : Has A .nat Raw.κ) (hq : Has A .nat Raw.rounds) (hn : Has A .nat Raw.n)
    (hE : Has A (Layout.nat.prod .nat).list Raw.edges) (hw : Has A Layout.nat.list Raw.w)
    (hp : Has A Layout.nat.list.list Raw.parts) (hc : Has A Layout.nat.list Raw.cand) (hτ : Has A .nat Raw.τ)
    (hL : Has A Layout.nat.list Raw.νL) (hR : Has A Layout.nat.list Raw.νR) :
    Lin A outLayout (fun X => X.output F) Raw.IsValid Raw.κ Raw.T 0 := by
  refine Lin.bring ((lin_leads hn hκ hp hc).flat (by omega)) ?_
  refine Lin.bring ((lin_newIds (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_path (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_top (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_parents (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_par (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_rows (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_cw (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_val (by find_has) (by find_has) (by find_has) (by find_has) (by find_has)
    (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_L (by find_has) (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_Q (k := 0) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_u (by find_has) (by find_has) (by find_has) (by find_has) (by find_has) (by find_has)
    (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_lga (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_aa (by find_has) (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_lgV (by find_has) (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring (lin_call hF ((lin_box (by find_has) (by find_has) (by find_has) (by find_has) (by find_has)
    (by find_has) (by find_has) (by find_has) (by find_has)).flat (by omega))) ?_
  refine Lin.bring ((lin_G hS (by find_has) (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_ex hS (by find_has) (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_adj hS (by find_has) (by find_has) (by find_has) (by find_has) (by find_has)
    (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_starts hS (by find_has) (by find_has) (by find_has) (by find_has)
    (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_low (F := F) (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_dT (by find_has) (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_t hS (by find_has) (by find_has) (by find_has) (by find_has) (by find_has) (by find_has)
    (by find_has) (by find_has)).flat (by omega)) ?_
  refine Lin.bring ((lin_ts (F := F) (by find_has) (by find_has) (by find_has)).flat (by omega)) ?_
  exact (lin_output hS (by find_has) (by find_has) (by find_has) (by find_has) (by find_has) (by find_has)
    (by find_has) (by find_has) (by find_has) (by find_has)).flat (by omega)

/-- The program of Lemma 8.7 on the stored input. -/
theorem computes_raw : ∃ F : BoxInput → List ℤ, Solves F ∧
    Computes Raw.layout outLayout (fun X => X.output F) Raw.IsValid Raw.κ Raw.T := by
  obtain ⟨F, hS, hF⟩ := lemma_7_1_program
  have h0 := Has.here (F := fun X : Raw =>
    ((X.κ, X.rounds, (X.n, X.edges), X.w), X.parts, X.cand, X.τ, X.νL, X.νR))
    (C := (Layout.nat.prod (Layout.nat.prod ((Layout.nat.prod (Layout.nat.prod .nat).list).prod Layout.nat.list))).prod
      (Layout.nat.list.list.prod (Layout.nat.list.prod (Layout.nat.prod (Layout.nat.list.prod Layout.nat.list)))))
  have h1 : Lin Raw.layout outLayout (fun X => X.output F) Raw.IsValid Raw.κ Raw.T 0 :=
    lin_program hS hF h0.fst.fst h0.fst.snd.fst h0.fst.snd.snd.fst.fst h0.fst.snd.snd.fst.snd h0.fst.snd.snd.snd
      h0.snd.fst h0.snd.snd.fst h0.snd.snd.snd.fst h0.snd.snd.snd.snd.fst h0.snd.snd.snd.snd.snd
  exact ⟨F, hS, h1.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun X _ => by
    simp only [pow_zero]; omega⟩

/-- **The time.** The box problem takes `O(D κ² / θ) = O(σ κ³ Q₀)` operations, and everything else takes
fewer, since `Q₀ ≥ κ`. -/
theorem T_le {X : Raw} (h : X.IsValid) : X.T ≤ 2 ^ 62 * (X.sz * X.κ ^ 3 * X.Q) := by
  obtain ⟨H, S, hA⟩ := h.agrees
  have hn := hA.n_pos
  have hκ := hA.κ_ge
  have hm : 1 ≤ X.rounds := by rw [hA.rounds_eq]; exact CutGraph.m_pos hA.hH
  have hQ : X.κ ≤ X.Q := by
    have h1 : 1 ≤ 2 ^ 32 * (X.κ * X.κ) * X.rounds :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by omega) (by omega))) hm
    calc X.κ = X.κ * 1 := (mul_one _).symm
      _ ≤ X.κ * (2 ^ 32 * (X.κ * X.κ) * X.rounds) := Nat.mul_le_mul_left _ h1
      _ = X.Q := by unfold Raw.Q; ring
  have h2 : (X.sz + 1) * (X.κ + 1) ^ 4 ≤ 2 ^ 5 * (X.sz * X.κ ^ 3 * X.Q) :=
    calc (X.sz + 1) * (X.κ + 1) ^ 4 ≤ (2 * X.sz) * (2 * X.κ) ^ 4 :=
          Nat.mul_le_mul (by unfold Raw.sz; omega) (Nat.pow_le_pow_left (by omega) 4)
      _ = 2 ^ 5 * (X.sz * X.κ ^ 3 * X.κ) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ)
  have h3 : X.D * X.κ ^ 2 * 2 ^ X.box.q ≤ 2 ^ 61 * (X.sz * X.κ ^ 3 * X.Q) := by
    rw [hA.q_spec.2]
    calc X.D * X.κ ^ 2 * (2 ^ 59 * X.κ * X.Q) ≤ (4 * X.sz) * X.κ ^ 2 * (2 ^ 59 * X.κ * X.Q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold Raw.D Raw.sz; omega))
      _ = _ := by ring
  unfold Raw.T
  have h4 : 2 ^ 5 * (X.sz * X.κ ^ 3 * X.Q) ≤ 2 ^ 61 * (X.sz * X.κ ^ 3 * X.Q) :=
    Nat.mul_le_mul_right _ (by norm_num)
  have h5 : 2 ^ 62 * (X.sz * X.κ ^ 3 * X.Q) = 2 ^ 61 * (X.sz * X.κ ^ 3 * X.Q) + 2 ^ 61 * (X.sz * X.κ ^ 3 * X.Q) := by ring
  rw [h5]
  exact Nat.add_le_add (h2.trans h4) h3

end SplitProgram

end MinCostFlowRandomizedNearLinear
