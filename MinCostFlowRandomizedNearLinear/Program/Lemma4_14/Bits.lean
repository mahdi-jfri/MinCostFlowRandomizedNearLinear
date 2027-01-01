module

public import MinCostFlowRandomizedNearLinear.Program.Attempts

/-!
# Lemma 4.14: random bits that are used in rounds

A loop makes one round for each scale, and each round uses the next `t` bits. The state before a round
depends only on the bits of the earlier rounds. So the probability that some round fails is at most the
sum of the bounds for the single rounds.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma4_14

variable {σ : Type*}

open scoped Classical in
/-- The probability as an average of zeros and ones. -/
theorem bitProb_eq_sum (R : ℕ) (p : List Bool → Prop) :
    bitProb R p = (∑ β : Fin R → Bool, if p (List.ofFn β) then (1 : ℝ) else 0) / 2 ^ R := by
  unfold bitProb
  rw [Finset.sum_boole]

theorem bitProb_nonneg (R : ℕ) (p : List Bool → Prop) : 0 ≤ bitProb R p := by
  unfold bitProb
  positivity

theorem bitProb_mono {R : ℕ} {p q : List Bool → Prop} (h : ∀ β, β.length = R → p β → q β) :
    bitProb R p ≤ bitProb R q := by
  classical
  rw [bitProb_eq_sum, bitProb_eq_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun β _ => ?_) (by positivity)
  by_cases hp : p (List.ofFn β)
  · rw [ite_eq_left hp, ite_eq_left (h _ List.length_ofFn hp)]
  · rw [ite_eq_right hp]
    split_ifs <;> norm_num

/-- Average over the later bits first, for fixed earlier bits. -/
theorem bitProb_add (t m : ℕ) (p : List Bool → Prop) :
    bitProb (t + m) p =
      (∑ b : Fin t → Bool, bitProb m fun β => p (List.ofFn b ++ β)) / 2 ^ t := by
  classical
  simp only [bitProb_eq_sum]
  rw [← Finset.sum_div, div_div, ← pow_add, Nat.add_comm m t,
    ← (Fin.appendEquiv t m).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, List.ofFn_fin_append]

/-- If the first `t` bits are good with probability at least `1 - ε`, and for all good first bits the
later bits succeed with probability at least `1 - δ`, then all bits succeed with probability at least
`1 - (ε + δ)`. -/
theorem le_bitProb_add {t m : ℕ} {q : List Bool → Prop} {p : List Bool → Prop} {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hq : 1 - ε ≤ bitProb t q)
    (hp : ∀ b : List Bool, b.length = t → q b → 1 - δ ≤ bitProb m fun β => p (b ++ β)) :
    1 - (ε + δ) ≤ bitProb (t + m) p := by
  classical
  have h1 : ∀ b : Fin t → Bool, (if q (List.ofFn b) then (1 : ℝ) else 0) - δ ≤
      bitProb m fun β => p (List.ofFn b ++ β) := fun b => by
    split_ifs with h
    · exact hp _ List.length_ofFn h
    · have := bitProb_nonneg m fun β => p (List.ofFn b ++ β)
      linarith
  have h2 : (0 : ℝ) < 2 ^ t := by positivity
  have h3 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h1 b
  have h4 : ∑ _b : Fin t → Bool, δ = 2 ^ t * δ := by simp
  rw [Finset.sum_sub_distrib, h4] at h3
  rw [bitProb_eq_sum, le_div_iff₀ h2] at hq
  rw [bitProb_add, le_div_iff₀ h2]
  linarith

/-- One round: use the first `t` bits, and keep the other bits. -/
def round (t : ℕ) (f : ℕ → σ → List Bool → σ) (s : σ × List Bool) (j : ℕ) : σ × List Bool :=
  (f j s.1 (s.2.take t), s.2.drop t)

/-- Suppose that a round that starts in the invariant `I` keeps it with probability at least `1 - ε`.
Then the invariant holds after `r` rounds with probability at least `1 - r ε`. -/
theorem le_bitProb_rounds {t n : ℕ} {f : ℕ → σ → List Bool → σ} {I : ℕ → σ → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j < n, ∀ s, I j s → 1 - ε ≤ bitProb t fun b => I (j + 1) (f j s b)) :
    ∀ (r j : ℕ) (s : σ), j + r = n → I j s →
      1 - r * ε ≤ bitProb (r * t) fun β => I n ((List.range' j r).foldl (round t f) (s, β)).1
  | 0, j, s, hj, hs => by
    obtain rfl : j = n := hj
    simp [bitProb, hs]
  | r + 1, j, s, hj, hs => by
    have h1 := h j (by omega) s hs
    have h2 : (r + 1) * t = t + r * t := by ring
    have h3 : 1 - ((r + 1 : ℕ) : ℝ) * ε = 1 - (ε + r * ε) := by push_cast; ring
    rw [h2, h3]
    refine le_bitProb_add (by positivity) h1 fun b hb hI => ?_
    have h4 := le_bitProb_rounds hε h r (j + 1) _ (by omega) hI
    have h5 : ∀ β, round t f (s, b ++ β) j = (f j s b, β) := fun β => by
      simp [round, ← hb]
    simpa only [List.range'_succ, List.foldl_cons, h5] using h4

end Lemma4_14

end MinCostFlowRandomizedNearLinear
