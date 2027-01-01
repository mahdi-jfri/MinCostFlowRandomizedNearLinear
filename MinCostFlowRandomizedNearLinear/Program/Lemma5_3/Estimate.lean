module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Output

/-!
# Lemma 5.3: the bound on `‖π‖₁`

"By linearity of expectation, `E ‖π‖₁ ≤ 2^17 Q₀ ‖a Bᵀ χ‖₁`. By Markov's inequality, `‖π‖₁` exceeds
`(Q/2) ‖a Bᵀ χ‖₁` with probability at most `2^18 Q₀ / Q ≤ 2^-12 / κ ≤ 1/(1024 κ)`."
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

open Matrix TestMath
open TestMath.Pieces (Nodes)

/-- A family that is given on the lists of length `R` has an extension to all lists. -/
theorem exists_extend {R : ℕ} {P : List Bool → Type*} [∀ β, Inhabited (P β)]
    (φ : ∀ β : Fin R → Bool, P (List.ofFn β)) : ∃ Φ : ∀ β, P β, ∀ β, Φ (List.ofFn β) = φ β := by
  classical
  refine ⟨fun β => if h : ∃ β', List.ofFn β' = β then h.choose_spec ▸ φ h.choose else default,
    fun β => ?_⟩
  have h : ∃ β' : Fin R → Bool, List.ofFn β' = List.ofFn β := ⟨β, rfl⟩
  dsimp only
  rw [dite_eq_left h]
  have key : ∀ (β' : Fin R → Bool) (e : List.ofFn β' = List.ofFn β), e ▸ φ β' = φ β := by
    intro β' e
    obtain rfl := List.ofFn_injective e
    rfl
  exact key _ h.choose_spec

theorem exists_ofFn {R : ℕ} {β : List Bool} (h : β.length = R) : ∃ β' : Fin R → Bool, List.ofFn β' = β := by
  subst h
  exact ⟨β.get, List.ofFn_get β⟩

/-- Markov's inequality. If the sum of `Y ≥ 0` over all lists of `R` bits is at most `2^R K d`, then `Y`
is at most `t d` with probability at least `1 - p`, when `K ≤ p t`. -/
theorem markov {R : ℕ} (Y : List Bool → ℝ) (hY : ∀ β, 0 ≤ Y β) {K d t p : ℝ} (hd : 0 ≤ d) (ht : 0 < t)
    (hp : 0 ≤ p) (hK : K ≤ p * t) (h : ∑ β : Fin R → Bool, Y (List.ofFn β) ≤ 2 ^ R * (K * d)) :
    1 - p ≤ bitProb R fun β => Y β ≤ t * d := by
  classical
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R → Bool)))
    fun β => Y (List.ofFn β) ≤ t * d
  have hall : (Finset.univ : Finset (Fin R → Bool)).card = 2 ^ R := by simp
  rw [hall] at hcard
  have hcard' : ((Finset.univ.filter fun β : Fin R → Bool => Y (List.ofFn β) ≤ t * d).card : ℝ) +
      (Finset.univ.filter fun β : Fin R → Bool => ¬Y (List.ofFn β) ≤ t * d).card = 2 ^ R := by
    exact_mod_cast hcard
  have hpow : (0 : ℝ) < 2 ^ R := by positivity
  -- the lists with a large value
  have hbad : ((Finset.univ.filter fun β : Fin R → Bool => ¬Y (List.ofFn β) ≤ t * d).card : ℝ) ≤
      p * 2 ^ R := by
    rcases hd.eq_or_lt with rfl | hd
    · have h0 : ∀ β : Fin R → Bool, Y (List.ofFn β) ≤ t * 0 := fun β => by
        have h1 := Finset.single_le_sum (f := fun β : Fin R → Bool => Y (List.ofFn β))
          (fun β _ => hY _) (Finset.mem_univ β)
        rw [mul_zero, mul_zero] at h
        rw [mul_zero]
        exact h1.trans h
      rw [Finset.filter_eq_empty_iff.mpr fun β _ => not_not.mpr (h0 β), Finset.card_empty, Nat.cast_zero]
      positivity
    · have h1 : ((Finset.univ.filter fun β : Fin R → Bool => ¬Y (List.ofFn β) ≤ t * d).card : ℝ) *
          (t * d) ≤ ∑ β : Fin R → Bool, Y (List.ofFn β) := by
        rw [← nsmul_eq_mul]
        refine (Finset.card_nsmul_le_sum _ (fun β : Fin R → Bool => Y (List.ofFn β)) _ fun β hβ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun β _ _ => hY _)
        exact (not_le.mp (Finset.mem_filter.mp hβ).2).le
      have h2 : 2 ^ R * (K * d) ≤ p * 2 ^ R * (t * d) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hd.le) hpow.le
        linarith
      exact le_of_mul_le_mul_right (h1.trans (h.trans h2)) (mul_pos ht hd)
  unfold bitProb
  rw [le_div_iff₀ hpow]
  have e : ((Finset.univ.filter fun β : Fin R → Bool => Y (List.ofFn β) ≤ t * d).card : ℝ) =
      2 ^ R - (Finset.univ.filter fun β : Fin R → Bool => ¬Y (List.ofFn β) ≤ t * d).card := by linarith
  have goal : (1 - p) * 2 ^ R ≤
      ((Finset.univ.filter fun β : Fin R → Bool => Y (List.ofFn β) ≤ t * d).card : ℝ) := by
    rw [e]
    linarith
  convert goal

/-- `Q ≥ 2^30 κ Q₀`. -/
theorem bigQ_ge (h : ℕ) : 2 ^ 30 * kappa h * bigQ0 h ≤ bigQ h := Nat.le_pow_clog (by norm_num) _

/-- What Lemma 8.29 says about its program. -/
def IsTreeProgram (tree : CutInput × List Bool → List (Option ℕ)) : Prop :=
  ∀ Y : CutInput, Y.IsValid → ∃ 𝓡 : TreeRules Y.toCutGraph, 𝓡.IsValid ∧
    ∀ β, β.length = treeBits Y → ∃ T : CutTree (Fin Y.G.n),
      𝓡.IsOutput (outcomeOfBits Y.toCutGraph β) T ∧ StoresTree T (tree (Y, β))

/-- Lemma 5.3 without the program: "we run the algorithm of Lemma 8.3 with this `κ` on every component, and
we use the same random bits for all components." -/
theorem output_spec {tree : CutInput × List Bool → List (Option ℕ)} (htree : IsTreeProgram tree)
    {X : TestInput} (hX : X.IsValid) :
    (∀ β, β.length = testBits X.h → (testOutput tree X β).IsTestList X) ∧
      ∃ Φ : ∀ β, (Fin X.G.n → ℝ) →ₗ[ℝ] (Fin (testOutput tree X β).tests.length → ℝ),
        (∀ β, β.length = testBits X.h → ∀ χ,
          testMatrix X.G.graph X.scale ((testOutput tree X β).test X.G.n) *ᵥ Φ β χ =
            fun e => X.scale e * ((incidence X.G.graph)ᵀ *ᵥ χ) e) ∧
        ∀ χ, 1 - 1 / (1024 * kappa X.h) ≤ bitProb (testBits X.h) fun β =>
          ∑ j, |Φ β χ j| ≤
            bigQ X.h / 2 * ∑ e, |X.scale e * ((incidence X.G.graph)ᵀ *ᵥ χ) e| := by
  classical
  set R := testBits X.h with hR
  have hvalid : ∀ c : Comps X, (piece X c.1).IsValid := fun c => by
    have := compInput_isValid hX c.1.isLt c.2
    rwa [compInput_eq X c.1.isLt] at this
  choose 𝓡 h𝓡 hout using fun c : Comps X => htree (piece X c.1) (hvalid c)
  choose T hT hstore using fun (c : Comps X) (β : Fin R → Bool) => hout c (List.ofFn β) (List.length_ofFn)
  have hused : ∀ c : Comps X, TestBits.used (piece X c.1).toCutGraph ≤ R := fun c => by
    have h1 := (hvalid c).cutGraph.κ₀_le
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)).trans_eq ?_
    change kappa X.h * (64 * kappa X.h) * (128 * kappa X.h) = 128 * (64 * kappa X.h) * kappa X.h ^ 2
    ring
  have hext := fun c : Comps X =>
    TestBits.extension (hvalid c).cutGraph rfl (h𝓡 c) (hused c) (T c) (hT c)
  choose hbd f hf hcost using hext
  have hstore' : ∀ (β : Fin R → Bool) (c : Comps X),
      StoresTree (T c β) (tree (compInput X c.1, List.ofFn β)) := fun β c => by
    rw [compInput_eq X c.1.isLt]
    exact hstore c β
  have hdepth : ∀ (β : Fin R → Bool) (c : Comps X) v, (T c β).depth v ≤ kappa X.h := fun β c v =>
    ((hbd c β).2 v).trans (hvalid c).cutGraph.κ₀_le
  refine ⟨fun β hβ => ?_, ?_⟩
  · obtain ⟨β, rfl⟩ := exists_ofFn hβ
    exact isTestList hX tree _ (fun c => T c _) (hstore' _) (hdepth _) fun c => (hbd c _).1
  choose J hJ using fun β : Fin R → Bool =>
    allTests_spec hX tree (List.ofFn β) (fun c => T c β) (hstore' β) (hdepth β)
  let P := pieces X hX
  obtain ⟨Φ, hΦ⟩ := exists_extend (R := R)
    (P := fun β => (Fin X.G.n → ℝ) →ₗ[ℝ] (Fin (testOutput tree X β).tests.length → ℝ))
    fun β => (LinearMap.funLeft ℝ ℝ (J β)).comp (P.coeff fun c => f c β)
  have hΦ' : ∀ (β : Fin R → Bool) χ j, Φ (List.ofFn β) χ j = P.coeff (fun c => f c β) χ (J β j) :=
    fun β χ j => by rw [hΦ]; rfl
  refine ⟨Φ, fun β hβ χ => ?_, fun χ => ?_⟩
  · -- the representation
    obtain ⟨β, rfl⟩ := exists_ofFn hβ
    rw [← P.representation (fun c => (hbd c β).1) (fun c => f c β) (fun c => hf c β) χ]
    funext e
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (Equiv.sum_comp (J β) fun q =>
      testMatrix X.G.graph X.scale (P.testOf fun c => T c β) e q * P.coeff (fun c => f c β) χ q)
    refine congrArg₂ (· * ·) ?_ (hΦ' β χ j)
    exact congrArg (fun S => X.scale e * ((incidence X.G.graph)ᵀ *ᵥ ind S) e /
      testScale X.G.graph X.scale S) (hJ β j).2.2
  · -- the cost
    have hnorm : ∑ e, |X.scale e * ((incidence X.G.graph)ᵀ *ᵥ χ) e| =
        ∑ e, X.scale e * |χ (X.G.graph.tgt e) - χ (X.G.graph.src e)| :=
      Finset.sum_congr rfl fun e _ => by
        rw [TestMath.Pieces.incidence_mulVec, abs_mul, abs_of_pos (P.a_pos e)]
    set d := ∑ e, |X.scale e * ((incidence X.G.graph)ᵀ *ᵥ χ) e| with hd
    have hκ : (0 : ℝ) < kappa X.h := by
      have h1 := kappa_ge (X := X)
      have h2 := hX.h_ge
      exact_mod_cast (by omega : 0 < kappa X.h)
    have hQ : (2 : ℝ) ^ 30 * kappa X.h * bigQ0 X.h ≤ bigQ X.h := by exact_mod_cast bigQ_ge X.h
    have hQ₀ : (0 : ℝ) < bigQ0 X.h := by
      unfold bigQ0
      push_cast
      positivity
    refine markov (R := R) (fun β => ∑ j, |Φ β χ j|) (fun β => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (K := 2 ^ 17 * bigQ0 X.h) (d := d) (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ (by positivity) ?_ ?_
    · have : (0 : ℝ) < 2 ^ 30 * kappa X.h * bigQ0 X.h := by positivity
      linarith
    · -- `2^18 Q₀ / Q ≤ 2^-12 / κ ≤ 1 / (1024 κ)`
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      have h1 : (0 : ℝ) < kappa X.h * bigQ0 X.h := by positivity
      linarith
    · -- "By linearity of expectation"
      have hs : (0 : ℝ) < 2 ^ (20 * X.h) := by positivity
      have h1 : ∀ β : Fin R → Bool, ∑ j, |Φ (List.ofFn β) χ j| ≤ 2 ^ 17 / 2 ^ (20 * X.h) *
          ∑ c, (T c β).variation (P.H c) (f c β fun i => χ (P.vert c i)) := fun β => by
        refine le_trans (le_of_eq ?_) (P.cost (fun c => (hbd c β).1) (fun c => f c β) χ)
        rw [← Equiv.sum_comp (J β)]
        exact Finset.sum_congr rfl fun j _ => by rw [hΦ']
      refine (Finset.sum_le_sum fun β _ => h1 β).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hq : ∀ c : Comps X, ((P.H c).Q₀ : ℝ) = bigQ0 X.h := fun c => by
        have : (P.H c).Q₀ = bigQ0 X.h := by
          change 1024 * kappa X.h ^ 2 * (128 * (64 * kappa X.h * (512 * (64 * kappa X.h)))) =
            2 ^ 38 * kappa X.h ^ 4
          ring
        rw [this]
      have h2 : ∑ c, ∑ β : Fin R → Bool, (T c β).variation (P.H c) (f c β fun i => χ (P.vert c i)) ≤
          2 ^ R * (bigQ0 X.h * (2 ^ (20 * X.h) * d)) := by
        rw [hnorm, ← P.sum_variation χ, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [← hq c]
        exact hcost c _
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      field_simp

end TestProgram

end MinCostFlowRandomizedNearLinear
