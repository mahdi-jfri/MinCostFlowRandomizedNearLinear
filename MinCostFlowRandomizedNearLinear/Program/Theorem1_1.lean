module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_9
public import MinCostFlowRandomizedNearLinear.Program.Attempts
public import MinCostFlowRandomizedNearLinear.Program.Check
public import MinCostFlowRandomizedNearLinear.Program.Finish
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_14
public import MinCostFlowRandomizedNearLinear.Program.Prepare
public import MinCostFlowRandomizedNearLinear.Program.Prop4_19
public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.AttemptProgram
public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Bounds
public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Words
public import MinCostFlowRandomizedNearLinear.Statement.Main

/-!
# Theorem 1.1

Algorithm 2 and the proof of Theorem 1.1 (Section 4.9 of the paper).
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib.WordRAM

namespace Theorem1_1

/-- A larger event has a larger probability. -/
theorem bitProb_mono {R : ℕ} {p q : List Bool → Prop} (h : ∀ β, β.length = R → p β → q β) :
    bitProb R p ≤ bitProb R q := by
  classical
  unfold bitProb
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun β hβ => ?_))
    (by positivity)
  rw [Finset.mem_filter] at hβ ⊢
  exact ⟨hβ.1, h _ List.length_ofFn hβ.2⟩

/-- A sure event has probability one. -/
theorem bitProb_eq_one {R : ℕ} {p : List Bool → Prop} (h : ∀ β, β.length = R → p β) :
    bitProb R p = 1 := by
  classical
  unfold bitProb
  rw [Finset.filter_true_of_mem fun β _ => h _ List.length_ofFn]
  simp

/-- "Number of attempts." An attempt gives an answer with probability at least `3/4`. -/
theorem attempt_prob {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {P : Prepared} (hn : 1 ≤ n)
    (hb : P.balanced = true ↔ ∑ v, J.inflow v = 0)
    (hP : ∑ v, J.inflow v = 0 → ∃ num, P.Stores J num) :
    3 / 4 ≤ bitProb (attemptBits P) fun β => (attempt (P, β)).isSome := by
  by_cases hbal : P.balanced = true
  · have hJ := hb.mp hbal
    obtain ⟨num, hP⟩ := hP hJ
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨y, Pstar, hy⟩ := (lemma_4_9 J hJ).2.1
    have h1 := lemma_4_14.choose_spec.2.1 n m J P.A num hn hJ hP.stored y Pstar hy
    rw [attemptBits, ite_eq_left hbal]
    refine h1.le.trans (bitProb_mono fun β hβ h => ?_)
    obtain ⟨p, hp, he⟩ := h
    exact attempt_isSome hn hJ hP hbal hβ hy hp he
  · rw [bitProb_eq_one fun β _ => ?_]
    · norm_num
    · rw [attempt, ite_eq_right hbal]
      rfl

theorem encode_length {n m : ℕ} (J : FlowInstance (Fin n) (Fin m)) :
    J.encode.length = 2 + 4 * m + n := by
  simp [FlowInstance.encode, List.length_flatMap]
  omega

/-- The words of the input are at most `2 B₁`. -/
theorem encode_le {n m U C D : ℕ} {J : FlowInstance (Fin n) (Fin m)} (hb : J.IsBoundedBy U C D) :
    ∀ a ∈ J.encode, a ≤ 2 * (2 + n + m + U + C + D) := by
  have henc : ∀ (z : ℤ) (c : ℕ), |z| ≤ c → Signed.encode z ≤ 2 * c + 1 := fun z c h => by
    have := abs_le.mp h
    unfold Signed.encode
    split_ifs <;> omega
  intro a ha
  simp only [FlowInstance.encode, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | ⟨i, rfl | rfl | rfl | rfl⟩ | ⟨v, rfl⟩
  · omega
  · omega
  · have := (J.graph.src i).isLt
    omega
  · have := (J.graph.tgt i).isLt
    omega
  · have := hb.capacity_le i
    omega
  · have := henc _ _ (hb.cost_le i)
    omega
  · have := henc _ _ (hb.inflow_le v)
    omega

end Theorem1_1

open Theorem1_1

/-- **Theorem 1.1** (Minimum-cost flow). -/
theorem theorem_1_1 : MinCostFlowStatement := by
  obtain ⟨F, hF, hprep⟩ := prepare_program
  -- What is stored for every instance.
  have hstored : ∀ x : AnyInstance, 1 ≤ x.1 → (F x).balanced = true → (F x).IsStored := by
    rintro ⟨n, m, J⟩ hn hbal
    obtain ⟨h1, -, -, -, h2⟩ := hF n m J hn
    obtain ⟨num, h3⟩ := h2 (h1.mp hbal)
    exact ⟨n, m, J, num, hn, h1.mp hbal, h3⟩
  obtain ⟨r, P, C₀, hrun⟩ := exists_lasVegas_program
    (encodeAnswer := (id : List ℕ → List ℕ)) (attempt := attempt)
    (correct := fun (x : AnyInstance) (l : List ℕ) =>
      ∃ a : Answer (Fin x.1) (Fin x.2.1), a.IsCorrect x.2.2 ∧ l = a.encode)
    hprep (attemptBits_program _)
    (attempt_program.weaken 1 (fun a ha => by
      obtain ⟨⟨x, hx, hax⟩, hlen⟩ := ha
      exact ⟨fun hbal => hax ▸ hstored x hx (hax ▸ hbal), hlen⟩)
      (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega)
    (by
      rintro ⟨n, m, J⟩ hn
      obtain ⟨-, h1, h2, -, -⟩ := hF n m J hn
      dsimp only [Prepared.size]
      rw [h1]
      omega)
    (by
      rintro ⟨n, m, J⟩ hn β hβ l hl
      obtain ⟨h1, -, -, -, h2⟩ := hF n m J hn
      exact attempt_correct hn h1 h2 hβ hl)
    (by
      rintro ⟨n, m, J⟩ hn
      obtain ⟨h1, -, -, -, h2⟩ := hF n m J hn
      exact attempt_prob hn h1 h2)
  obtain ⟨K₁, hK₁⟩ := exists_time_le
  let K₂ : ℕ := 18 * 8192 * 512 ^ 3 * 135 ^ 4
  refine ⟨r, P, 134 * C₀ + (C₀ * K₁ * 2 ^ 10 + 11) + (2 + 1), C₀ * K₁ + 2 * K₂, ?_⟩
  intro U C D n m J hn hb w hw
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF n m J hn
  have hT := hK₁ n m U C D J hn hb
  have hsize := size_le_log hb hn
  set B := 2 + n + m + U + C + D with hB
  have hB1 : 1 ≤ B := by omega
  have hw' : ∀ k ≤ 134 * C₀ + (C₀ * K₁ * 2 ^ 10 + 11) + (2 + 1), logWidth k B ≤ w := fun k hk =>
    (logWidth_mono hk le_rfl).trans hw
  -- The time of the program is at most the time that `Theorem1_1.Bounds` bounds.
  set T := (n + m) * Nat.size J.numArcs + J.logN + attemptTime (F ⟨n, m, J⟩) +
    attemptBits (F ⟨n, m, J⟩) + J.encode.length + 1 with hTdef
  have hbits : attemptBits (F ⟨n, m, J⟩) ≤ loopBits (F ⟨n, m, J⟩).A.h := by
    unfold attemptBits
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hTle : (T : ℝ) ≤ K₁ * ((n + m) * lg (n + U + C + D) ^ 10) := by
    refine le_trans ?_ hT
    have e1 : loopBits (F ⟨n, m, J⟩).A.h ≤ loopBits J.logN := loopBits_mono h3
    have e2 : (F ⟨n, m, J⟩).A.k * (F ⟨n, m, J⟩).A.h ^ 10 ≤ J.numArcs * J.logN ^ 10 :=
      Nat.mul_le_mul h4 (Nat.pow_le_pow_left h3 10)
    have e3 := encode_length J
    refine Nat.cast_le.mpr ?_
    rw [hTdef]
    unfold attemptTime
    omega
  -- The words are long enough.
  have hroom : C₀ * T < 2 ^ w := by
    have h6 : ((C₀ * T : ℕ) : ℝ) ≤ ((C₀ * K₁ * 2 ^ 10 * B ^ 11 : ℕ) : ℝ) := by
      calc ((C₀ * T : ℕ) : ℝ) = C₀ * (T : ℝ) := Nat.cast_mul _ _
        _ ≤ C₀ * (K₁ * ((2 ^ 10 * B ^ 11 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (hTle.trans ?_) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left (timeBound_le n m U C D) (Nat.cast_nonneg _)
        _ = ((C₀ * K₁ * 2 ^ 10 * B ^ 11 : ℕ) : ℝ) := by push_cast; ring
    exact (Nat.cast_le.mp h6).trans_lt (mul_pow_lt hB1 (hw' _ (by omega)))
  have hwords : C₀ * (J.logN + Nat.size m + 1) ≤ w := by
    refine le_trans ?_ (hw' (134 * C₀) (by omega))
    calc C₀ * (J.logN + Nat.size m + 1) ≤ C₀ * (134 * (Nat.log 2 B + 1)) :=
          Nat.mul_le_mul_left _ hsize
      _ = logWidth (134 * C₀) B := by unfold logWidth; ring
  have hfits : ∀ a ∈ J.encode, Fits w a := fun a ha => by
    have h6 := mul_pow_lt (a := 2) (d := 1) hB1 (hw' _ (by omega))
    rw [pow_one] at h6
    exact (encode_le hb a ha).trans_lt h6
  obtain ⟨g1, g2, g3, g4, g5⟩ := hrun ⟨n, m, J⟩ hn w hwords hroom hfits
  refine ⟨g1, g2, fun t v d ht => ?_, g4.trans (ENNReal.ofReal_le_ofReal ?_),
    g5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · obtain ⟨l, ⟨a, ha, rfl⟩, hl⟩ := g3 t v d ht
    exact ⟨a, ha, hl⟩
  · have h6 : (0 : ℝ) ≤ (n + m) * lg (n + U + C + D) ^ 10 := by
      have := one_le_lg ((n : ℝ) + U + C + D)
      positivity
    calc (C₀ : ℝ) * (T : ℝ) ≤ C₀ * (K₁ * ((n + m) * lg (n + U + C + D) ^ 10)) :=
          mul_le_mul_of_nonneg_left hTle (Nat.cast_nonneg _)
      _ ≤ (C₀ * K₁ + 2 * K₂ : ℕ) * ((n + m) * lg (n + U + C + D) ^ 10) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ h6
          rw [← Nat.cast_mul]
          exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  · have h6 : (attemptBits (F ⟨n, m, J⟩) : ℝ) ≤ K₂ * lg (2 + n + m + U + C + D) ^ 4 :=
      (Nat.cast_le.mpr hbits).trans (loopBits_le_lg hb hn h3)
    have h7 : (0 : ℝ) ≤ lg (2 + n + m + U + C + D) ^ 4 := by
      have := one_le_lg (2 + n + m + U + C + D : ℝ)
      positivity
    have h8 : (0 : ℝ) ≤ (attemptBits (F ⟨n, m, J⟩) : ℝ) := Nat.cast_nonneg _
    calc 4 / 3 * (attemptBits (F ⟨n, m, J⟩) : ℝ) ≤ 2 * (attemptBits (F ⟨n, m, J⟩) : ℝ) := by linarith
      _ ≤ 2 * (K₂ * lg (2 + n + m + U + C + D) ^ 4) := by linarith
      _ = ((2 * K₂ : ℕ) : ℝ) * lg (2 + n + m + U + C + D) ^ 4 := by rw [Nat.cast_mul]; push_cast; ring
      _ ≤ (C₀ * K₁ + 2 * K₂ : ℕ) * lg (2 + n + m + U + C + D) ^ 4 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) h7

end MinCostFlowRandomizedNearLinear
