module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Setup

/-!
# All rounds, and the flow that the program returns
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

open Lemma4_15

variable {x : Inst} {h : ℕ} {e nx : List ℕ}

/-- What the first `k` rounds do to the amounts `M`. -/
structure Reached {W A : Type*} [DecidableEq W] [Fintype A] (G : DirectedMultigraph W A) (T : Finset A)
    (B k : ℕ) (M M' : A → ℕ) : Prop where
  lt : ∀ a, M' a < 2 ^ B
  /-- An amount that is an integer after `k` halvings never changes. -/
  keep : ∀ a c, M a = 2 ^ k * c → M' a = c
  /-- An amount never crosses such an integer. -/
  le : ∀ a c, M a ≤ 2 ^ k * c → M' a ≤ c
  net : ∀ v, 2 ^ k * Lemma4_15.net G (fun a => (M' a : ℤ)) v = Lemma4_15.net G (fun a => (M a : ℤ)) v
  temp : 2 ^ k * ∑ a ∈ T, M' a ≤ ∑ a ∈ T, M a

theorem Reached.succ {W A : Type*} [DecidableEq W] [Fintype A] {G : DirectedMultigraph W A}
    {T : Finset A} {B k : ℕ} {M M' M'' : A → ℕ} (hR : Reached G T B k M M') (h : Rounded G T M' M'') :
    Reached G T B (k + 1) M M'' where
  lt a := by
    have h1 := hR.lt a
    have h2 := h.near a
    omega
  keep a c hc := by
    have h1 := hR.keep a (2 * c) (by rw [hc, pow_succ, Nat.mul_assoc])
    have h2 := h.near a
    omega
  le a c hc := by
    have h1 := hR.le a (2 * c) (by rwa [pow_succ, Nat.mul_assoc] at hc)
    have h2 := h.near a
    omega
  net v := by rw [pow_succ, mul_assoc, h.net v, hR.net v]
  temp := by
    rw [pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h.temp).trans hR.temp

/-- All rounds. -/
theorem rounds_ok (hS : Stat x h e nx) {hd : List ℕ} {adj : ℕ → List ℕ} (hA : Adj x e nx hd adj)
    {M : Fin (x.m + x.n) → ℕ} {B : ℕ} (hM : ∀ a, M a < 2 ^ B) (hB : B + 2 ≤ h) (hl : x.l ≤ h)
    (hdiv : ∀ v, (2 : ℤ) ^ x.l ∣ net (gr _ e) (fun a => (M a : ℤ)) v) {s : ST}
    (hs : Between x e nx hd M s) :
    Ok h x.env (forC 0 lE roundC) s fun s' t => t ≤ x.l * (15 * (x.m + x.n) + 6) + 1 ∧
      ∃ M', Between x e nx hd M' s' ∧ Reached (gr _ e) (temps x.m x.n) B x.l M M' := by
  refine ok_for x.l (fun k τ s' => s'.1 0 = k ∧ τ ≤ k * (15 * (x.m + x.n) + 6) ∧
    ∃ M', Between x e nx hd M' s' ∧ Reached (gr _ e) (temps x.m x.n) B k M M')
    (hl.trans_lt Nat.lt_two_pow_self) (fun k τ s' h1 => ⟨h1.1, lE_ok s'⟩) ?_ ?_ ?_
  · rintro k τ s' hk ⟨h1, h2, M', h3, h4⟩
    refine (round_ok hS hA h4.lt hB (fun v => ?_) h3).mono ?_
    · -- The net inflow is an integer, so it is an even multiple of the unit.
      obtain ⟨c, hc⟩ := hdiv v
      rw [← h4.net v, show x.l = k + (x.l - k - 1 + 1) by omega, pow_add, mul_assoc] at hc
      have h5 := mul_left_cancel₀ (pow_ne_zero k two_ne_zero) hc
      rw [h5, pow_succ, mul_assoc]
      exact (even_two_mul c).mul_left _
    · rintro s'' t ⟨h5, h6, M'', h7, h8⟩
      refine ⟨h5.trans h1, setReg_self _ _ _, ?_, M'', h7.congr rfl, h4.succ h8⟩
      rw [Nat.succ_mul]
      omega
  · refine ⟨setReg_self _ _ _, Nat.zero_le _, M, hs.congr rfl, hM, fun a c hc => ?_, fun a c hc => ?_,
      fun v => ?_, ?_⟩
    · rwa [pow_zero, Nat.one_mul] at hc
    · rwa [pow_zero, Nat.one_mul] at hc
    · rw [pow_zero, one_mul]
    · rw [pow_zero, Nat.one_mul]
  · rintro τ s' ⟨-, h1, h2⟩
    exact ⟨by omega, h2⟩

/-! ### The net inflows with the temporary arcs -/

/-- The excess at `v` in units of `2^-l`. -/
def exc (x : Inst) (v : ℕ) : ℤ := (inn x v x.m : ℤ) - outf x v x.m

theorem exc_eq (x : Inst) (v : ℕ) : exc x v = ((x.bn v : ℤ) - x.bp v) * 2 ^ x.l +
    ∑ i : Fin x.m, ((ind (x.hd i) v : ℤ) - ind (x.tl i) v) * x.f i := by
  have h1 : ∀ g : ℕ → ℕ, (∑ i ∈ Finset.range x.m, if g i = v then x.f i else 0 : ℕ) =
      ∑ i : Fin x.m, ind (g i) v * x.f i := fun g => by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by by_cases hg : g i = v <;> simp [ind, hg]
  rw [exc, inn, outf, h1, h1]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- The graph and the amounts after the setup. -/
structure Built (x : Inst) (e : List ℕ) (M : Fin (x.m + x.n) → ℕ) : Prop where
  tl_lt : ∀ i < x.m, x.tl i < x.n
  hd_lt : ∀ i < x.m, x.hd i < x.n
  ends : ∀ i < x.m, e.getD (2 * i) 0 = x.tl i ∧ e.getD (2 * i + 1) 0 = x.hd i
  temp : ∀ v < x.n, (0 < exc x v → e.getD (2 * (x.m + v)) 0 = v ∧ e.getD (2 * (x.m + v) + 1) 0 = x.n) ∧
    (¬ 0 < exc x v → e.getD (2 * (x.m + v)) 0 = x.n ∧ e.getD (2 * (x.m + v) + 1) 0 = v)
  amt : ∀ i : Fin x.m, M (Fin.castAdd x.n i) = x.f i
  temp_amt : ∀ v : Fin x.n, (M (Fin.natAdd x.m v) : ℤ) = |exc x v|

/-- The net inflow of any amounts, split into the original and the temporary arcs. -/
theorem net_split {M₀ : Fin (x.m + x.n) → ℕ} (hb : Built x e M₀) (M : Fin (x.m + x.n) → ℕ) (v : ℕ) :
    net (gr _ e) (fun a => (M a : ℤ)) v =
      ∑ i : Fin x.m, ((ind (x.hd i) v : ℤ) - ind (x.tl i) v) * M (Fin.castAdd x.n i) +
      ∑ w : Fin x.n, (if 0 < exc x w then (ind x.n v : ℤ) - ind (w : ℕ) v else ind (w : ℕ) v - ind x.n v) *
        M (Fin.natAdd x.m w) := by
  rw [net, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h1, h2⟩ := hb.ends i i.isLt
    rw [show (gr _ e).tgt (Fin.castAdd x.n i) = x.hd i from h2,
      show (gr _ e).src (Fin.castAdd x.n i) = x.tl i from h1]
  · refine Finset.sum_congr rfl fun w _ => ?_
    obtain ⟨h1, h2⟩ := hb.temp w w.isLt
    split_ifs with hw
    · rw [show (gr _ e).tgt (Fin.natAdd x.m w) = x.n from (h1 hw).2,
        show (gr _ e).src (Fin.natAdd x.m w) = w from (h1 hw).1]
    · rw [show (gr _ e).tgt (Fin.natAdd x.m w) = w from (h2 hw).2,
        show (gr _ e).src (Fin.natAdd x.m w) = x.n from (h2 hw).1]

/-- "After this change the net inflow at every old vertex is `b_v`. At the temporary vertex it is the
total excess." -/
theorem net_built {M : Fin (x.m + x.n) → ℕ} (hb : Built x e M) (v : ℕ) :
    net (gr _ e) (fun a => (M a : ℤ)) v =
      if v < x.n then ((x.bp v : ℤ) - x.bn v) * 2 ^ x.l else
        if v = x.n then ∑ w : Fin x.n, exc x w else 0 := by
  have h1 : ∑ w : Fin x.n, (if 0 < exc x w then (ind x.n v : ℤ) - ind (w : ℕ) v else
      ind (w : ℕ) v - ind x.n v) * M (Fin.natAdd x.m w) =
      ind x.n v * ∑ w : Fin x.n, exc x w - ∑ w : Fin x.n, (ind (w : ℕ) v : ℤ) * exc x w := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hb.temp_amt w]
    split_ifs with hw
    · rw [abs_of_pos hw]
      ring
    · rw [abs_of_nonpos (not_lt.1 hw)]
      ring
  rw [net_split hb, h1]
  simp only [hb.amt]
  split_ifs with hv hv
  · have h2 : ∑ w : Fin x.n, (ind (w : ℕ) v : ℤ) * exc x w = exc x v := by
      rw [Finset.sum_eq_single ⟨v, hv⟩]
      · simp [ind]
      · intro w _ hw
        have : (w : ℕ) ≠ v := fun h => hw (Fin.ext h)
        simp [ind, this]
      · simp
    rw [h2, exc_eq, show ind x.n v = 0 from ite_eq_right (by omega)]
    push_cast
    ring
  · have h2 : ∑ w : Fin x.n, (ind (w : ℕ) v : ℤ) * exc x w = 0 :=
      Finset.sum_eq_zero fun w _ => by
        have : (w : ℕ) ≠ v := by have := w.isLt; omega
        simp [ind, this]
    have h3 : ∑ i : Fin x.m, ((ind (x.hd i) v : ℤ) - ind (x.tl i) v) * x.f i = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have h4 : x.hd i ≠ v := by have := hb.hd_lt i i.isLt; omega
        have h5 : x.tl i ≠ v := by have := hb.tl_lt i i.isLt; omega
        simp [ind, h4, h5]
    rw [h2, h3, show ind x.n v = 1 from ite_eq_left hv.symm]
    push_cast
    ring
  · have h2 : ∑ w : Fin x.n, (ind (w : ℕ) v : ℤ) * exc x w = 0 :=
      Finset.sum_eq_zero fun w _ => by
        have : (w : ℕ) ≠ v := by have := w.isLt; omega
        simp [ind, this]
    have h3 : ∑ i : Fin x.m, ((ind (x.hd i) v : ℤ) - ind (x.tl i) v) * x.f i = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have h4 : x.hd i ≠ v := by have := hb.hd_lt i i.isLt; omega
        have h5 : x.tl i ≠ v := by have := hb.tl_lt i i.isLt; omega
        simp [ind, h4, h5]
    rw [h2, h3, show ind x.n v = 0 from ite_eq_right (Ne.symm hv)]
    push_cast
    ring

/-- The total excess is zero, since the net inflows sum to zero. -/
theorem sum_exc (h1 : ∀ i < x.m, x.tl i < x.n) (h2 : ∀ i < x.m, x.hd i < x.n)
    (hb : ∑ v : Fin x.n, ((x.bp v : ℤ) - x.bn v) = 0) : ∑ w : Fin x.n, exc x w = 0 := by
  have h3 : ∀ g < x.n, ∑ w : Fin x.n, (ind g (w : ℕ) : ℤ) = 1 := fun g hg => by
    rw [Finset.sum_eq_single ⟨g, hg⟩]
    · simp [ind]
    · intro w _ hw
      have : g ≠ (w : ℕ) := fun h => hw (Fin.ext h.symm)
      simp [ind, this]
    · simp
  have h4 : ∑ v : Fin x.n, ((x.bn v : ℤ) - x.bp v) = 0 := by
    rw [Finset.sum_sub_distrib] at hb ⊢
    omega
  simp only [exc_eq]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, h4, zero_mul, zero_add, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, h3 _ (h1 i i.isLt), h3 _ (h2 i i.isLt)]
  ring

theorem sum_temps (M : Fin (x.m + x.n) → ℕ) :
    ∑ a ∈ temps x.m x.n, M a = ∑ w : Fin x.n, M (Fin.natAdd x.m w) := by
  rw [temps, Finset.sum_filter, Fin.sum_univ_add]
  simp

/-- After the last round the temporary arcs are empty, and the original arcs carry a flow. -/
theorem final {M M' : Fin (x.m + x.n) → ℕ} {B : ℕ} (hb : Built x e M)
    (hsum : ∑ v : Fin x.n, |exc x v| < 2 ^ x.l)
    (hR : Reached (gr _ e) (temps x.m x.n) B x.l M M') {v : ℕ} (hv : v < x.n) :
    ∑ i : Fin x.m, ((ind (x.hd i) v : ℤ) - ind (x.tl i) v) * M' (Fin.castAdd x.n i) =
      (x.bp v : ℤ) - x.bn v := by
  -- "The total amount on temporary arcs is a nonnegative integer less than one, so it is zero."
  have h1 : ∑ w : Fin x.n, M' (Fin.natAdd x.m w) = 0 := by
    have h2 := hR.temp
    rw [sum_temps, sum_temps] at h2
    have h3 : ∑ w : Fin x.n, M (Fin.natAdd x.m w) < 2 ^ x.l := by
      have : ((∑ w : Fin x.n, M (Fin.natAdd x.m w) : ℕ) : ℤ) < 2 ^ x.l := by
        push_cast
        simpa only [hb.temp_amt] using hsum
      exact_mod_cast this
    by_contra h4
    have := Nat.le_mul_of_pos_right (2 ^ x.l) (Nat.pos_of_ne_zero h4)
    omega
  have h5 : ∀ w : Fin x.n, M' (Fin.natAdd x.m w) = 0 := fun w =>
    Finset.sum_eq_zero_iff.1 h1 w (Finset.mem_univ w)
  have h6 := hR.net v
  rw [net_built hb, ite_eq_left hv, net_split hb] at h6
  simp only [h5, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero] at h6
  refine mul_left_cancel₀ (pow_ne_zero x.l (two_ne_zero (α := ℤ))) (h6.trans (mul_comm _ _))

end EulerProgram

end MinCostFlowRandomizedNearLinear
