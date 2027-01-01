module

public import MinCostFlowRandomizedNearLinear.Paper.Section8.Lemma8_3
public import MinCostFlowRandomizedNearLinear.Program.Section8

/-!
# Lemma 5.3: uniform bits give uniform random numbers

Lemma 8.3 speaks of uniform random numbers, and the program gets uniform random bits. The random numbers use
the first `κ₀ m 128 κ` bits. So a list of bits is the same as the random numbers together with the bits that
are not used.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestBits

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The number of bits that the random numbers use. -/
def used (H : CutGraph V E) : ℕ := H.κ₀ * H.m * (128 * H.κ)

theorem getD_ofFn {R : ℕ} (β : Fin R → Bool) (p : ℕ) (hp : p < R) :
    (List.ofFn β).getD p false = β ⟨p, hp⟩ := by
  simp [List.getD_eq_getElem?_getD, hp]

/-- The random numbers of a list of bits, and the bits that are not used. -/
def split (H : CutGraph V E) {R : ℕ} (hR : used H ≤ R) (β : Fin R → Bool) :
    Outcome H × (Fin (R - used H) → Bool) :=
  (outcomeOfBits H (List.ofFn β), fun j => β ⟨used H + j, by omega⟩)

theorem split_injective (H : CutGraph V E) {R : ℕ} (hR : used H ≤ R) :
    Function.Injective (split H hR) := by
  intro β β' h
  funext p
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  by_cases hp : (p : ℕ) < used H
  · -- the bit belongs to one of the numbers
    have hB : 0 < 128 * H.κ := Nat.pos_of_ne_zero fun h0 => by
      rw [used, h0, Nat.mul_zero] at hp
      exact absurd hp (Nat.not_lt_zero _)
    have hm : 0 < H.m := Nat.pos_of_ne_zero fun h0 => by
      rw [used, h0, Nat.mul_zero, Nat.zero_mul] at hp
      exact absurd hp (Nat.not_lt_zero _)
    have hq : p / (128 * H.κ) < H.κ₀ * H.m := Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact hp)
    have hi : p / (128 * H.κ) / H.m < H.κ₀ := Nat.div_lt_of_lt_mul (by
      rwa [Nat.mul_comm H.m])
    have hb : p % (128 * H.κ) < 128 * H.κ := Nat.mod_lt _ hB
    have e : (p / (128 * H.κ) / H.m * H.m + p / (128 * H.κ) % H.m) * (128 * H.κ) + p % (128 * H.κ) =
        p := by
      rw [Nat.div_add_mod', Nat.div_add_mod']
    have h3 := congrArg Fin.val (congrFun (congrFun h1 ⟨_, hi⟩) ⟨_, Nat.mod_lt (p / (128 * H.κ)) hm⟩)
    have h4 := congrArg (fun a => a.testBit (p % (128 * H.κ))) h3
    simp only [split, outcomeOfBits] at h4
    rw [Nat.testBit_ofBits_lt _ _ hb, Nat.testBit_ofBits_lt _ _ hb] at h4
    simp only [e] at h4
    rwa [getD_ofFn β p p.isLt, getD_ofFn β' p p.isLt] at h4
  · have h3 := congrFun h2 ⟨p - used H, by omega⟩
    have e : (⟨used H + (p - used H), by omega⟩ : Fin R) = p := Fin.ext (by simp; omega)
    simpa only [split, e] using h3

theorem split_bijective (H : CutGraph V E) {R : ℕ} (hR : used H ≤ R) :
    Function.Bijective (split H hR) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨split_injective H hR, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have : 128 * H.κ * (H.m * H.κ₀) = used H := by unfold used; ring
  omega

/-- Lemma 8.3 for uniform bits: `T β` is the output of Algorithm 6 for the bits `β`. "The random bits are
uniform, so Lemma 8.3 applies." -/
theorem extension {H : CutGraph V E} (hH : H.IsValid) (hm : H.m = H.K) {𝓡 : TreeRules H}
    (h𝓡 : 𝓡.IsValid) {R : ℕ} (hR : used H ≤ R) (T : (Fin R → Bool) → CutTree V)
    (hT : ∀ β, 𝓡.IsOutput (outcomeOfBits H (List.ofFn β)) (T β)) :
    (∀ β, (T β).IsBranching ∧ ∀ v, (T β).depth v ≤ H.κ₀) ∧
      ∃ f : ∀ β, (V → ℝ) →ₗ[ℝ] ((T β).Node → ℝ), (∀ β, (T β).IsExtensionRule (f β)) ∧
        ∀ z, ∑ β, (T β).variation H (f β z) ≤ 2 ^ R * (H.Q₀ * H.variation z) := by
  let Ψ := (Equiv.ofBijective _ (split_bijective H hR)).symm
  have hΨ : ∀ p, outcomeOfBits H (List.ofFn (Ψ p)) = p.1 := fun p =>
    congrArg Prod.fst ((Equiv.ofBijective _ (split_bijective H hR)).apply_symm_apply p)
  have h := fun k : Fin (R - used H) → Bool => (lemma_8_3 hH h𝓡 hm).2 (fun o => T (Ψ (o, k)))
    fun o => by
      have := hT (Ψ (o, k))
      rwa [hΨ] at this
  choose h1 f hf hcost using h
  let P : (Fin R → Bool) → Type _ := fun β => (V → ℝ) →ₗ[ℝ] ((T β).Node → ℝ)
  let g : ∀ β, P β := Equiv.piCongrLeft P Ψ fun p => f p.2 p.1
  have hg : ∀ p, g (Ψ p) = f p.2 p.1 := fun p =>
    Equiv.piCongrLeft_apply_apply P Ψ (fun p => f p.2 p.1) p
  refine ⟨fun β => ?_, g, fun β => ?_, fun z => ?_⟩
  · obtain ⟨p, rfl⟩ := Ψ.surjective β
    exact h1 p.2 p.1
  · obtain ⟨p, rfl⟩ := Ψ.surjective β
    rw [hg]
    exact hf p.2 p.1
  · rw [← Equiv.sum_comp Ψ, Fintype.sum_prod_type_right]
    have hcard : (Fintype.card (Outcome H) : ℝ) * Fintype.card (Fin (R - used H) → Bool) = 2 ^ R := by
      have := Fintype.card_congr Ψ
      have h2 : Fintype.card (Fin R → Bool) = 2 ^ R := by simp
      rw [Fintype.card_prod, h2] at this
      exact_mod_cast this
    have hpos : (0 : ℝ) < Fintype.card (Outcome H) := by
      refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 => ?_
      rw [← h0, zero_mul] at hcard
      exact absurd hcard (by positivity)
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (b := ∑ _k : Fin (R - used H) → Bool,
      (Fintype.card (Outcome H) : ℝ) * (H.Q₀ * H.variation z)) ?_
    · have h2 := hcost k z
      rw [average, div_le_iff₀ hpos] at h2
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => ?_)) (h2.trans_eq (mul_comm _ _))
      rw [hg]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard]
      ring

end TestBits

end MinCostFlowRandomizedNearLinear
