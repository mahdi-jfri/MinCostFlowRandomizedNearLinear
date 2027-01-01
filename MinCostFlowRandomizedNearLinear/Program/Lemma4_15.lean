module

public import MinCostFlowRandomizedNearLinear.Paper.Section4.Lemma4_15
public import MinCostFlowRandomizedNearLinear.Program.Arithmetic
public import MinCostFlowRandomizedNearLinear.Program.Arrays
public import MinCostFlowRandomizedNearLinear.Program.Data
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Whole

/-!
# Lemma 4.15: the running time of Euler rounding
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

/-- The input of Lemma 4.15 as it is stored. -/
structure EulerInput where
  /-- The graph. -/
  G : NetGraph
  /-- The capacities. -/
  u : List ℕ
  /-- The net inflows. -/
  b : List ℤ
  /-- The amounts are multiples of `2^-l`. -/
  l : ℕ
  /-- The amounts, in multiples of `2^-l`. -/
  f : List ℕ

namespace EulerInput

/-- The flow instance. Its costs do not matter. -/
def toInstance (X : EulerInput) : FlowInstance (Fin X.G.n) (Fin X.G.m) where
  graph := X.G.graph
  capacity e := X.u.getD e 0
  cost _ := 0
  inflow v := X.b.getD v 0

/-- The vector `f`. -/
noncomputable def amount (X : EulerInput) (e : Fin X.G.m) : ℝ :=
  X.f.getD e 0 / 2 ^ X.l

/-- The assumptions of Lemma 4.15. -/
structure IsValid (X : EulerInput) : Prop where
  /-- One capacity for each arc. -/
  u_length : X.u.length = X.G.m
  /-- One net inflow for each vertex. -/
  b_length : X.b.length = X.G.n
  /-- One amount for each arc. -/
  f_length : X.f.length = X.G.m
  /-- The net inflows sum to zero. -/
  sum_b : ∑ v, X.toInstance.inflow v = 0
  /-- `f ≤ u`. -/
  f_le : ∀ e, X.amount e ≤ X.toInstance.capacity e
  /-- `‖B f - b‖₁ < 1`. -/
  near : ∑ v, |(incidence X.G.graph *ᵥ X.amount) v - X.toInstance.inflow v| < 1

/-- The number of bits of the numbers in the computation: "multiples of `2^-l` of magnitude at most
`1 + k ‖u‖_∞ + ‖b‖_∞`", and the numbers of the vertices and the arcs. -/
def size (X : EulerInput) : ℕ :=
  X.l + Nat.size (1 + X.G.m * X.toInstance.maxCapacity + X.toInstance.maxInflow) +
    Nat.size (X.G.n + X.G.m)

/-- How the input is stored. -/
def layout : Layout EulerInput :=
  (NetGraph.layout.prod (Layout.nat.list.prod (Layout.int.list.prod (Layout.nat.prod
    Layout.nat.list)))).comap fun X => (X.G, X.u, X.b, X.l, X.f)

end EulerInput

namespace EulerProgram

open Lemma4_15

/-! ### The numbers that the program reads -/

/-- The edges as pairs of numbers, as they are stored. -/
def pairs (X : EulerInput) : List (ℕ × ℕ) := X.G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))

/-- The input in the form that the program uses. -/
def inst (X : EulerInput) : Inst where
  n := X.G.n
  m := X.G.m
  l := X.l
  tl i := ((pairs X)[i]?.getD (0, 0)).1
  hd i := ((pairs X)[i]?.getD (0, 0)).2
  bn v := (-(X.b[v]?.getD 0)).toNat
  bp v := (X.b[v]?.getD 0).toNat
  f i := X.f[i]?.getD 0

/-- The number of bits of the amounts. -/
def ampBits (X : EulerInput) : ℕ :=
  X.l + Nat.size (1 + X.G.m * X.toInstance.maxCapacity + X.toInstance.maxInflow)

/-- The number of bits of all numbers. -/
def allBits (X : EulerInput) : ℕ := X.size + 4

theorem length_pairs (X : EulerInput) : (pairs X).length = X.G.m := List.length_map _

theorem tl_eq (X : EulerInput) (i : Fin X.G.m) : (inst X).tl i = X.G.graph.src i := by
  have hi : (i : ℕ) < (pairs X).length := (length_pairs X).symm ▸ i.isLt
  change ((pairs X)[(i : ℕ)]?.getD (0, 0)).1 = _
  rw [List.getElem?_eq_getElem hi]
  simp [pairs, NetGraph.graph]

theorem hd_eq (X : EulerInput) (i : Fin X.G.m) : (inst X).hd i = X.G.graph.tgt i := by
  have hi : (i : ℕ) < (pairs X).length := (length_pairs X).symm ▸ i.isLt
  change ((pairs X)[(i : ℕ)]?.getD (0, 0)).2 = _
  rw [List.getElem?_eq_getElem hi]
  simp [pairs, NetGraph.graph]

theorem inflow_eq (X : EulerInput) (v : Fin X.G.n) :
    ((inst X).bp v : ℤ) - (inst X).bn v = X.toInstance.inflow v := by
  change ((X.b[(v : ℕ)]?.getD 0).toNat : ℤ) - (-(X.b[(v : ℕ)]?.getD 0)).toNat = X.b[(v : ℕ)]?.getD 0
  omega

section Reading

/-- The layout of the input next to a number. -/
abbrev LL : Layout (EulerInput × ℕ) := EulerInput.layout.prod .nat

variable (D : EulerInput × ℕ → Prop) (h : EulerInput × ℕ → ℕ)

theorem read_n : Computes LL .nat (fun y => y.1.G.n) D h (fun _ => 0) :=
  .rewire _ (fun _ => (0 : Fin 11)) fun _ _ _ _ hA => hA.1.1.1

theorem read_m : Computes LL .nat (fun y => y.1.G.m) D h (fun _ => 0) :=
  .rewire _ (fun _ => (2 : Fin 11)) fun y _ _ _ hA => hA.1.1.2.1.trans (length_pairs y.1)

theorem read_l : Computes LL .nat (fun y => y.1.l) D h (fun _ => 0) :=
  .rewire _ (fun _ => (7 : Fin 11)) fun _ _ _ _ hA => hA.1.2.2.2.1

theorem read_pair : Computes LL (.prod .nat .nat) (fun y => (pairs y.1)[y.2]?.getD (0, 0))
    (fun y => D y ∧ y.2 < y.1.G.m) h (fun _ => 0) :=
  ((Computes.get (.prod .nat .nat) (0, 0) fun _ => 0).comp
    (.pair₀ (A := LL) (B := (Layout.nat.prod .nat).list) (F := fun y => pairs y.1)
      (.rewire _ (![1, 2] : Fin 2 → Fin 11) fun y v s _ hA => ArrayRuns.holds_congr hA.1.1.2 fun i => by
        fin_cases i <;> rfl)
      (.rewire (B := .nat) (F := Prod.snd) _ (fun _ => (10 : Fin 11)) fun _ _ _ _ hA => hA.2))
    (fun y hy => by simpa [length_pairs] using hy.2) fun _ _ => Nat.zero_le _).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => le1 _) fun _ _ => Nat.zero_le _

theorem read_b : Computes LL .int (fun y => y.1.b[y.2]?.getD 0)
    (fun y => D y ∧ y.2 < y.1.b.length) h (fun _ => 0) :=
  ((Computes.get .int 0 fun _ => 0).comp
    (.pair₀ (A := LL) (B := Layout.int.list) (F := fun y => y.1.b)
      (.rewire _ (![5, 6] : Fin 2 → Fin 11) fun y v s _ hA => ArrayRuns.holds_congr hA.1.2.2.1 fun i => by
        fin_cases i <;> rfl)
      (.rewire (B := .nat) (F := Prod.snd) _ (fun _ => (10 : Fin 11)) fun _ _ _ _ hA => hA.2))
    (fun y hy => hy.2) fun _ _ => Nat.zero_le _).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => le1 _) fun _ _ => Nat.zero_le _

theorem read_f : Computes LL .nat (fun y => y.1.f[y.2]?.getD 0)
    (fun y => D y ∧ y.2 < y.1.f.length) h (fun _ => 0) :=
  ((Computes.get .nat 0 fun _ => 0).comp
    (.pair₀ (A := LL) (B := Layout.nat.list) (F := fun y => y.1.f)
      (.rewire _ (![8, 9] : Fin 2 → Fin 11) fun y v s _ hA => ArrayRuns.holds_congr hA.1.2.2.2.2 fun i => by
        fin_cases i <;> rfl)
      (.rewire (B := .nat) (F := Prod.snd) _ (fun _ => (10 : Fin 11)) fun _ _ _ _ hA => hA.2))
    (fun y hy => hy.2) fun _ _ => Nat.zero_le _).weaken 1 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => le1 _) fun _ _ => Nat.zero_le _

end Reading

/-- The positive part of an integer. -/
theorem computes_pos : Computes .int .nat (fun z => z.toNat) (fun _ => True)
    (fun z => Nat.size z.natAbs) (fun _ => 0) :=
  (computes_isNeg.ite ((Computes.const (B := .nat) 0 (fun _ => 0) (fun _ => rfl) _ _))
    (computes_natAbs.weaken 1 (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => by omega)
      fun _ _ => by omega)).weaken 1 (fun _ h => h) (fun z _ => by
        by_cases hz : z < 0 <;> simp [hz] <;> omega) (fun _ _ => by omega) fun _ _ => by omega

/-- The negative part of an integer. -/
theorem computes_negPart : Computes .int .nat (fun z => (-z).toNat) (fun _ => True)
    (fun z => Nat.size z.natAbs) (fun _ => 0) :=
  (computes_isNeg.ite (computes_natAbs.weaken 1 (fun _ _ => trivial) (fun _ _ => rfl)
    (fun _ _ => by omega) fun _ _ => by omega)
    (Computes.const (B := .nat) 0 (fun _ => 0) (fun _ => rfl) _ _)).weaken 1 (fun _ h => h) (fun z _ => by
        by_cases hz : z < 0 <;> simp [hz] <;> omega) (fun _ _ => by omega) fun _ _ => by omega

variable {X : EulerInput}

theorem natAbs_le {v : ℕ} (hv : v < X.G.n) :
    (X.b[v]?.getD 0).natAbs ≤ X.toInstance.maxInflow :=
  Finset.le_sup (f := fun v => (X.toInstance.inflow v).natAbs) (Finset.mem_univ (⟨v, hv⟩ : Fin X.G.n))

theorem size_b {v : ℕ} (hv : v < X.G.n) :
    Nat.size (X.b[v]?.getD 0).natAbs ≤ allBits X := by
  have h1 := Nat.size_le_size ((natAbs_le hv).trans (Nat.le_add_left _
    (1 + X.G.m * X.toInstance.maxCapacity)))
  unfold allBits EulerInput.size
  omega

theorem envOk : EnvOk EulerInput.layout EulerInput.IsValid allBits fun X => (inst X).env := by
  intro k
  have hs : ∀ D : EulerInput × ℕ → Prop, ∀ F : EulerInput × ℕ → ℕ,
      Computes LL .nat F D (fun y => allBits y.1) (fun _ => 0 + 0) →
      Computes LL .nat F D (fun y => allBits y.1) (fun _ => 0) := fun D F h => h
  fin_cases k
  · exact read_n _ _
  · exact read_m _ _
  · exact read_l _ _
  · exact hs _ _ ((Computes.rewire (A := .prod .nat .nat) (B := .nat) (F := Prod.fst) (dom := fun _ => True)
      (fun _ => 0) (fun _ => (0 : Fin 2)) fun _ _ _ _ hA => hA.1).comp
        (read_pair (fun y => y.1.IsValid) _) (fun _ _ => trivial) fun _ _ => Nat.zero_le _)
  · exact hs _ _ ((Computes.rewire (A := .prod .nat .nat) (B := .nat) (F := Prod.snd) (dom := fun _ => True)
      (fun _ => 0) (fun _ => (1 : Fin 2)) fun _ _ _ _ hA => hA.2).comp
        (read_pair (fun y => y.1.IsValid) _) (fun _ _ => trivial) fun _ _ => Nat.zero_le _)
  · exact hs _ _ (computes_negPart.comp ((read_b (fun y => y.1.IsValid) _).weaken 1
      (dom' := fun y => y.1.IsValid ∧ y.2 < y.1.G.n) (fun y hy => ⟨hy.1, hy.1.b_length.symm ▸ hy.2⟩)
      (fun _ _ => rfl) (fun _ _ => le1 _) fun _ _ => Nat.zero_le _) (fun _ _ => trivial)
      fun y hy => size_b hy.2)
  · exact hs _ _ (computes_pos.comp ((read_b (fun y => y.1.IsValid) _).weaken 1
      (dom' := fun y => y.1.IsValid ∧ y.2 < y.1.G.n) (fun y hy => ⟨hy.1, hy.1.b_length.symm ▸ hy.2⟩)
      (fun _ _ => rfl) (fun _ _ => le1 _) fun _ _ => Nat.zero_le _) (fun _ _ => trivial)
      fun y hy => size_b hy.2)
  · exact (read_f (fun y => y.1.IsValid) _).weaken 1
      (dom' := fun y => y.1.IsValid ∧ y.2 < y.1.G.m) (fun y hy => ⟨hy.1, hy.1.f_length.symm ▸ hy.2⟩)
      (fun _ _ => rfl) (fun _ _ => le1 _) fun _ _ => Nat.zero_le _

/-! ### The assumptions of the program -/

/-- The amounts are at most the capacities, in units of `2^-l`. -/
theorem f_le (hX : X.IsValid) (i : Fin X.G.m) :
    (inst X).f i ≤ 2 ^ X.l * X.toInstance.capacity i := by
  have h1 := hX.f_le i
  rw [EulerInput.amount, div_le_iff₀ (by positivity)] at h1
  have h2 : (inst X).f i ≤ X.toInstance.capacity i * 2 ^ X.l := by exact_mod_cast h1
  rwa [Nat.mul_comm] at h2

theorem excess_lt (hX : X.IsValid) {v a : ℕ} (ha : a ≤ X.toInstance.maxInflow) (g : ℕ → ℕ) :
    a * 2 ^ X.l + (∑ i ∈ Finset.range X.G.m, if g i = v then (inst X).f i else 0) < 2 ^ ampBits X := by
  have h1 : (∑ i ∈ Finset.range X.G.m, if g i = v then (inst X).f i else 0) ≤
      X.G.m * (2 ^ X.l * X.toInstance.maxCapacity) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ X.l * X.toInstance.maxCapacity) fun i hi => ?_).trans ?_
    · have hi : i < X.G.m := Finset.mem_range.1 hi
      have h2 := (f_le hX ⟨i, hi⟩).trans (Nat.mul_le_mul_left (2 ^ X.l)
        (Finset.le_sup (f := X.toInstance.capacity) (Finset.mem_univ (⟨i, hi⟩ : Fin X.G.m))))
      split_ifs
      · exact h2
      · exact Nat.zero_le _
    · simp
  have h2 := Nat.lt_size_self (1 + X.G.m * X.toInstance.maxCapacity + X.toInstance.maxInflow)
  rw [ampBits, pow_add]
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos X.l))
  have h3 := Nat.mul_le_mul_right (2 ^ X.l) ha
  have e1 : 2 ^ X.l * (1 + X.G.m * X.toInstance.maxCapacity + X.toInstance.maxInflow) =
      2 ^ X.l + X.G.m * (2 ^ X.l * X.toInstance.maxCapacity) + X.toInstance.maxInflow * 2 ^ X.l := by ring
  rw [e1]
  refine (Nat.add_le_add h3 h1).trans ?_
  rw [Nat.add_comm]
  exact Nat.add_le_add_right (Nat.le_add_left _ _) _

theorem good (hX : X.IsValid) : Good (inst X) (allBits X) (ampBits X) where
  fits := by
    have h1 := Nat.lt_size_self (X.G.n + X.G.m)
    have h2 : 2 ^ (Nat.size (X.G.n + X.G.m) + 3) ≤ 2 ^ allBits X :=
      Nat.pow_le_pow_right two_pos (by unfold allBits EulerInput.size; omega)
    rw [pow_add] at h2
    change 8 * (X.G.m + X.G.n) + 8 ≤ _
    omega
  bits := by unfold ampBits allBits EulerInput.size; omega
  l_le := by change X.l ≤ _; unfold allBits EulerInput.size; omega
  tl_lt i hi := (tl_eq X ⟨i, hi⟩).trans_lt (Fin.isLt _)
  hd_lt i hi := (hd_eq X ⟨i, hi⟩).trans_lt (Fin.isLt _)
  inn_lt v hv := excess_lt hX (by
    have := natAbs_le hv
    change (-(X.b[v]?.getD 0)).toNat ≤ _
    omega) _
  outf_lt v hv := excess_lt hX (by
    have := natAbs_le hv
    change (X.b[v]?.getD 0).toNat ≤ _
    omega) _
  f_lt i hi := by
    have h1 := excess_lt hX (Nat.zero_le _) (v := i) id
    rw [Nat.zero_mul, Nat.zero_add] at h1
    refine lt_of_le_of_lt ?_ h1
    have h2 : (if id i = i then (inst X).f i else 0) ≤ _ :=
      Finset.single_le_sum (f := fun j => if id j = i then (inst X).f j else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
    rw [ite_eq_left (show id i = i from rfl)] at h2
    exact h2

theorem ind_cast {n : ℕ} (a v : Fin n) : ind (a : ℕ) (v : ℕ) = if v = a then 1 else 0 := by
  unfold ind
  exact if_congr (by rw [Fin.ext_iff, eq_comm]) rfl rfl

/-- The net inflow of amounts that are given by a list. -/
theorem net_real (X : EulerInput) (g : ℕ → ℕ) (v : Fin X.G.n) (c : ℝ) :
    (incidence X.G.graph *ᵥ fun i => (g i : ℝ) * c) v =
      ((∑ i : Fin X.G.m, ((ind ((inst X).hd i) v : ℤ) - ind ((inst X).tl i) v) * g i : ℤ) : ℝ) * c := by
  simp only [mulVec, dotProduct, incidence]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd_eq, tl_eq, ind_cast, ind_cast]
  push_cast
  ring

theorem sum_inflow (hX : X.IsValid) :
    ∑ v : Fin (inst X).n, (((inst X).bp v : ℤ) - (inst X).bn v) = 0 := by
  rw [← hX.sum_b]
  exact Finset.sum_congr rfl fun v _ => inflow_eq X v

/-- `‖B f - b‖₁ < 1`, in units of `2^-l`. -/
theorem sum_excess (hX : X.IsValid) : ∑ v : Fin (inst X).n, |exc (inst X) v| < 2 ^ (inst X).l := by
  have h1 : ∀ v : Fin X.G.n, |(incidence X.G.graph *ᵥ X.amount) v - X.toInstance.inflow v| =
      ((|exc (inst X) v| : ℤ) : ℝ) * (2 ^ X.l)⁻¹ := fun v => by
    have h2 : X.amount = fun i : Fin X.G.m => ((inst X).f i : ℝ) * (2 ^ X.l)⁻¹ := funext fun i => div_eq_mul_inv _ _
    have h3 : (X.toInstance.inflow v : ℝ) = ((inst X).bp v : ℝ) - (inst X).bn v := by
      rw [← inflow_eq X v]
      push_cast
      rfl
    have h4 : (0 : ℝ) < 2 ^ X.l := by positivity
    have h5 : (incidence X.G.graph *ᵥ X.amount) v - X.toInstance.inflow v =
        (exc (inst X) v : ℝ) * (2 ^ X.l)⁻¹ := by
      rw [h2, net_real, h3, exc_eq, Int.cast_add, add_mul, Int.cast_mul, Int.cast_pow]
      change _ = _ * _ ^ X.l * _ + _
      rw [Int.cast_ofNat, mul_assoc, mul_inv_cancel₀ h4.ne', mul_one,
        Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_add_neg, neg_sub, add_comm]
      rfl
    rw [h5, abs_mul, abs_of_pos (inv_pos.2 h4), Int.cast_abs]
  have h2 := hX.near
  simp only [h1] at h2
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_lt_one (by positivity)] at h2
  exact_mod_cast h2

/-! ### The lengths of the arrays -/

theorem computes_lens (T : EulerInput → ℕ) (i : Fin 9) :
    Computes EulerInput.layout .nat (fun X => lens (inst X) i) EulerInput.IsValid allBits T := by
  have hn : Computes EulerInput.layout .nat (fun X => X.G.n) EulerInput.IsValid allBits (fun _ => 0) :=
    .rewire _ (fun _ => (0 : Fin 10)) fun _ _ _ _ hA => hA.1.1
  have hm : Computes EulerInput.layout .nat (fun X => X.G.m) EulerInput.IsValid allBits (fun _ => 0) :=
    .rewire _ (fun _ => (2 : Fin 10)) fun X _ _ _ hA => hA.1.2.1.trans (length_pairs X)
  have hsz : ∀ {X : EulerInput} {a b : ℕ}, X.IsValid → a + b ≤ 4 * (X.G.m + X.G.n) + 1 →
      bits₂ (a, b) ≤ 2 * (allBits X + 1) := fun {X a b} hX hab => by
    have h1 := (good hX).fits
    change 8 * (X.G.m + X.G.n) + 8 ≤ _ at h1
    exact size_add_le' (by omega)
  have hadd : ∀ {f g : EulerInput → ℕ}, Computes EulerInput.layout .nat f EulerInput.IsValid allBits
      (fun _ => 0) → Computes EulerInput.layout .nat g EulerInput.IsValid allBits (fun _ => 0) →
      (∀ X, f X + g X ≤ 4 * (X.G.m + X.G.n) + 1) →
      Computes EulerInput.layout .nat (fun X => f X + g X) EulerInput.IsValid allBits (fun _ => 0) := by
    intro f g hf hg hfg
    have h1 := (hf.pair hg).weaken (size' := fun X => 2 * (allBits X + 1)) (time' := fun _ => 0) 1
      (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega
    exact (computes_add.comp h1 (fun _ _ => trivial) fun X hX => hsz hX (hfg X)).weaken 2 (fun _ h => h)
      (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega
  have hk := hadd hm hn fun X => by omega
  have h2k := hadd hk hk fun X => by omega
  have hn1 := hadd hn (.const (B := .nat) 1 (fun _ => 1) (fun _ => rfl) _ _) fun X => by omega
  have fin : ∀ {f : EulerInput → ℕ}, Computes EulerInput.layout .nat f EulerInput.IsValid allBits
      (fun _ => 0) → ∀ g : EulerInput → ℕ, (∀ X, g X = f X) →
      Computes EulerInput.layout .nat g EulerInput.IsValid allBits T := fun hf g hg =>
    hf.weaken 1 (fun _ h => h) (fun X _ => hg X) (fun _ _ => by omega) fun _ _ => by omega
  fin_cases i
  · exact fin h2k _ fun X => Nat.two_mul _
  · exact fin h2k _ fun X => Nat.two_mul _
  · exact fin hn1 _ fun X => rfl
  · exact fin hn1 _ fun X => rfl
  · exact fin hk _ fun X => rfl
  · exact fin hk _ fun X => rfl
  · exact fin hk _ fun X => rfl
  · exact fin hn1 _ fun X => rfl
  · exact fin hn1 _ fun X => rfl

theorem lens_le (X : EulerInput) (i : Fin 9) :
    lens (inst X) i ≤ 100 * ((X.G.n + X.G.m) * (X.l + 1) + 1) := by
  have h1 : X.G.n + X.G.m ≤ (X.G.n + X.G.m) * (X.l + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : lens (inst X) i ≤ 2 * (X.G.m + X.G.n) + 1 := by
    fin_cases i <;> simp only [lens, inst] <;> simp <;> omega
  omega

end EulerProgram

open EulerProgram in
/-- **Lemma 4.15** (Euler rounding), with its running time. One program rounds `f` to an integral vector
`f'` with `B f' = b` and `0 ≤ f' ≤ u` that keeps the amounts of all empty and full arcs, in
`O((n + k) (l + 1))` word operations. -/
theorem lemma_4_15_program : ∃ F : EulerInput → List ℕ,
    (∀ X, X.IsValid → (F X).length = X.G.m ∧
      X.toInstance.IsFeasible (fun e => ((F X).getD e 0 : ℝ)) ∧
      ∀ e : Fin X.G.m, X.amount e = 0 ∨ X.amount e = X.toInstance.capacity e →
        ((F X).getD e 0 : ℝ) = X.amount e) ∧
    Computes EulerInput.layout Layout.nat.list F EulerInput.IsValid EulerInput.size
      (fun X => (X.G.n + X.G.m) * (X.l + 1)) := by
  have hle : ∀ X : EulerInput, 100 * ((X.G.m + X.G.n) * (X.l + 1)) ≤
      100 * ((X.G.n + X.G.m) * (X.l + 1) + 1) := fun X => by
    rw [Nat.add_comm X.G.m]
    omega
  refine ⟨fun X => ((out (allBits X) (inst X).env mainC (zeroSt 9 (lens (inst X)))).1.2 4).take X.G.m,
    fun X hX => ?_, ?_⟩
  · obtain ⟨s', t, h1, h2, h3, h4, h5, h6⟩ := main_ok (good hX) (sum_inflow hX) (sum_excess hX)
    have h3 : (s'.2 4).length = X.G.m + X.G.n := h3
    dsimp only
    rw [out_eq h1]
    have hget : ∀ i : Fin X.G.m, ((s'.2 4).take X.G.m).getD i 0 = (s'.2 4).getD i 0 := fun i => by
      simp [List.getD, List.getElem?_take_of_lt i.isLt]
    refine ⟨by rw [List.length_take, h3]; omega, ⟨?_, fun i => Nat.cast_nonneg _, fun i => ?_⟩,
      fun i hi => ?_⟩
    · funext v
      have h7 := net_real X (fun i => (s'.2 4).getD i 0) v 1
      simp only [mul_one] at h7
      simp only [hget]
      refine h7.trans ?_
      rw [← inflow_eq X v]
      exact_mod_cast h6 v v.isLt
    · rw [hget]
      exact_mod_cast h5 i i.isLt _ (f_le hX i)
    · -- Empty and full arcs have integral amounts.
      rw [hget]
      have h7 : ∀ c : ℕ, X.amount i = c → (((s'.2 4).getD i 0 : ℕ) : ℝ) = X.amount i := fun c hc => by
        have h8 : (inst X).f i = 2 ^ X.l * c := by
          rw [EulerInput.amount, div_eq_iff (by positivity)] at hc
          rw [Nat.mul_comm]
          exact_mod_cast hc
        rw [h4 i i.isLt c h8, hc]
      rcases hi with hi | hi
      · exact h7 0 (by rw [hi, Nat.cast_zero])
      · exact h7 _ hi
  · refine (computes_of_ev envOk mainC 4 (computes_lens _) ?_ 100 (fun X _ => lens_le X)
      fun X hX => ?_).weaken 4 (fun _ h => h) (fun _ _ => rfl) (fun X _ => ?_) fun X _ => by omega
    · exact (Computes.rewire (A := EulerInput.layout) (B := .nat) (F := fun X => X.G.m)
        (dom := EulerInput.IsValid) allBits (fun _ => (2 : Fin 10)) fun X _ _ _ hA =>
          hA.1.2.1.trans (length_pairs X)).weaken 1 (fun _ h => h) (fun _ _ => rfl)
          (fun _ _ => by omega) fun _ _ => by omega
    · obtain ⟨s', t, h1, h2, h3, -⟩ := main_ok (good hX) (sum_inflow hX) (sum_excess hX)
      exact ⟨s', t, h1, h2.trans (hle X), h3 ▸ Nat.le_add_right _ _⟩
    · unfold allBits
      omega

end MinCostFlowRandomizedNearLinear
