module

public import Mathlib.Analysis.Real.Sqrt
public import MinCostFlowRandomizedNearLinear.Paper.Instances

/-!
# The price change (Section 5): definitions

Definitions 5.1, 5.2, 5.4, 5.5, 5.7 and 5.9, and the new prices of Algorithm 3.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Matrix

/-! ## Tests -/

section Tests

variable {W A T : Type*} [DecidableEq W]

/-- The boundary `∂S`: the edges with exactly one end in `S`, whatever their directions
(Section 3.2). -/
def boundary [Fintype A] (G : DirectedMultigraph W A) (S : Finset W) : Finset A :=
  Finset.univ.filter fun e => ¬(G.src e ∈ S ↔ G.tgt e ∈ S)

/-- A test is a vertex set `S` with `∂S ≠ ∅` (Definition 5.1). -/
def IsTest [Fintype A] (G : DirectedMultigraph W A) (S : Finset W) : Prop :=
  (boundary G S).Nonempty

/-- The indicator vector of `S`. -/
def ind (S : Finset W) : W → ℝ :=
  fun v => if v ∈ S then 1 else 0

/-- `V_j = 2^16 up(a(∂S_j))` for the test `S` (Definition 5.1). -/
noncomputable def testScale [Fintype A] (G : DirectedMultigraph W A) (a : A → ℝ) (S : Finset W) : ℝ :=
  2 ^ 16 * up (∑ e ∈ boundary G S, a e)

/-- The test matrix `M_{ej} = a_e (Bᵀ 1_{S_j})_e / V_j` (Definition 5.1). -/
noncomputable def testMatrix [Fintype W] [Fintype A] (G : DirectedMultigraph W A) (a : A → ℝ)
    (S : T → Finset W) : Matrix A T ℝ :=
  fun e j => a e * ((incidence G)ᵀ *ᵥ ind (S j)) e / testScale G a (S j)

end Tests

/-- `κ = up(256 h)` (Definition 5.2). -/
def kappa (h : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (256 * h)

/-- `Q₀ = 2^38 κ^4` (Definition 5.2). -/
def bigQ0 (h : ℕ) : ℕ :=
  2 ^ 38 * kappa h ^ 4

/-- `Q` is the least power of four with `Q ≥ 2^30 κ Q₀` (Definition 5.2). -/
def bigQ (h : ℕ) : ℕ :=
  4 ^ Nat.clog 4 (2 ^ 30 * kappa h * bigQ0 h)

/-! ## Row rules and witnesses -/

/-- A row rule (Definition 5.4) maps every real `z` to a pair `(u, w)` with `u + w = z` and
`|u| ≤ 1 + |z|`. -/
structure IsRowRule (rule : ℝ → ℝ × ℝ) : Prop where
  /-- `u + w = z`. -/
  add_eq : ∀ z, (rule z).1 + (rule z).2 = z
  /-- `|u| ≤ 1 + |z|`. -/
  abs_le : ∀ z, |(rule z).1| ≤ 1 + |z|

/-- A row average (Definition 5.4) "assigns to each row `e` finitely many arguments with nonnegative
weights that sum to one". -/
structure RowAverage (R : Type*) where
  /-- The arguments of each row. -/
  args : R → Finset ℝ
  /-- The weight of each argument. -/
  weight : R → ℝ → ℝ
  /-- The weights are nonnegative. -/
  weight_nonneg : ∀ e, ∀ z ∈ args e, 0 ≤ weight e z
  /-- The weights of a row sum to one. -/
  weight_sum : ∀ e, ∑ z ∈ args e, weight e z = 1

/-- The weighted sum of the values of `φ_e` at the arguments of row `e` (Definition 5.4). -/
def RowAverage.avg {R : Type*} (A : RowAverage R) (φ : R → ℝ → ℝ) (e : R) : ℝ :=
  ∑ z ∈ A.args e, A.weight e z * φ e z

section Witness

variable {R C : Type*} [Fintype R] [Fintype C]

/-- The summand of row `e` in `J(z) = (u(z) - u_*)ᵀ (w(z) - M π)` (Definition 5.5). -/
def rowProduct (M : Matrix R C ℝ) (rule : R → ℝ → ℝ × ℝ) (ustar : R → ℝ) (π : C → ℝ) (e : R)
    (z : ℝ) : ℝ :=
  ((rule e z).1 - ustar e) * ((rule e z).2 - (M *ᵥ π) e)

/-- A witness (Definition 5.5): vectors `u_*` on the rows and `π` on the columns with `Mᵀ u_* = r`,
`‖u_*‖₁ ≤ 2 D`, `‖π‖₁ ≤ D`, and `J(z) ≥ -2^14 ε D` for every vector `z` on the rows. -/
structure IsWitness (M : Matrix R C ℝ) (rule : R → ℝ → ℝ × ℝ) (r : C → ℝ) (D ε : ℝ)
    (ustar : R → ℝ) (π : C → ℝ) : Prop where
  /-- `Mᵀ u_* = r`. -/
  transpose_mul : Mᵀ *ᵥ ustar = r
  /-- `‖u_*‖₁ ≤ 2 D`. -/
  sum_ustar : ∑ e, |ustar e| ≤ 2 * D
  /-- `‖π‖₁ ≤ D`. -/
  sum_π : ∑ j, |π j| ≤ D
  /-- `J(z) ≥ -2^14 ε D`. -/
  product_ge : ∀ z : R → ℝ, -(2 ^ 14 * ε * D) ≤ ∑ e, rowProduct M rule ustar π e (z e)

/-- The three bounds of Lemma 5.6(a) for the output `v` and a row average, for every witness. -/
def IsPriceCalculation (M : Matrix R C ℝ) (rule : R → ℝ → ℝ × ℝ) (r : C → ℝ) (D ε : ℝ)
    (v : C → ℝ) (A : RowAverage R) : Prop :=
  ∀ ustar π, IsWitness M rule r D ε ustar π →
    (∀ j, |(Mᵀ *ᵥ A.avg fun e z => (rule e z).1) j - r j| ≤ 4 * ε / 3) ∧
    (∀ e, |A.avg (fun e z => (rule e z).2) e - (M *ᵥ v) e| ≤ 64 * ε) ∧
    ∑ e, A.avg (rowProduct M rule ustar π) e + ε * ∑ j, |v j| ≤ 128 * ε * D

end Witness

/-! ## The data of one price change -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- `α = 2^-16` (Definition 5.7). -/
noncomputable def moveRest : ℝ :=
  (2 ^ 16)⁻¹

/-- `ε = 2^-28 / Q` (Definition 5.7). -/
noncomputable def calcError (h : ℕ) : ℝ :=
  (2 ^ 28)⁻¹ / bigQ h

/-- The edge scale `a = 1 / up(1 + [s]₊)` (Definition 5.7). -/
noncomputable def edgeScale (s : ℝ) : ℝ :=
  1 / up (1 + s⁺)

namespace FlowInstance

variable (J : FlowInstance V E)

/-- The scale `a_e` of every edge, for the prices `P` at the scale `γ` (Definition 5.7). -/
noncomputable def edgeScales (γ : ℝ) (P : SplitVertex J → ℝ) : SplitEdge J → ℝ :=
  fun e => edgeScale (J.scaledCost γ P e)

/-- The trial flow `X = [-s]₊` (Definition 5.7). -/
noncomputable def trialFlow (γ : ℝ) (P : SplitVertex J → ℝ) : SplitEdge J → ℝ :=
  fun e => (J.scaledCost γ P e)⁻

/-- `r_j = (γ d - B_s X)(S_j) / V_j` (Definition 5.7). -/
noncomputable def missingInflow {T : Type*} (γ : ℝ) (P : SplitVertex J → ℝ)
    (S : T → Finset (SplitVertex J)) (j : T) : ℝ :=
  (∑ v ∈ S j, (γ * J.splitInflow v - (J.splitIncidence *ᵥ J.trialFlow γ P) v)) /
    testScale J.splitGraph (J.edgeScales γ P) (S j)

/-- The ideal change of flow `u_* = (Y - X) / a` (Lemma 5.8). -/
noncomputable def idealFlow (y : SplitEdge J → ℝ) (γ : ℝ) (P : SplitVertex J → ℝ) : SplitEdge J → ℝ :=
  fun e => (γ * y e - J.trialFlow γ P e) / J.edgeScales γ P e

/-- The ideal change of prices `q_* = a B_sᵀ (γ (P_* - P))` (Lemma 5.8). -/
noncomputable def idealPrice (Pstar : SplitVertex J → ℝ) (γ : ℝ) (P : SplitVertex J → ℝ) :
    SplitEdge J → ℝ :=
  fun e => J.edgeScales γ P e * (J.splitIncidenceᵀ *ᵥ (γ • (Pstar - P))) e

end FlowInstance

/-- What Definition 5.7 assumes: `J` has a feasible midpoint, `y` and `P_*` are an optimal pair, `γ`
is a power of two with `N^-10 ≤ γ ≤ N^8`, and the prices `P` are grounded. -/
structure IsPriceState (J : FlowInstance V E) (y : SplitEdge J → ℝ) (Pstar : SplitVertex J → ℝ)
    (γ : ℝ) (P : SplitVertex J → ℝ) : Prop where
  /-- The net inflows of the given instance sum to zero. -/
  balanced : ∑ v, J.inflow v = 0
  /-- `y` and `P_*` are those of Lemma 4.9. -/
  pair : J.IsOptimalPair y Pstar
  /-- `γ` is a power of two. -/
  powTwo : IsPowTwo γ
  /-- `N^-10 ≤ γ`. -/
  le_scale : ((J.bigN : ℝ) ^ 10)⁻¹ ≤ γ
  /-- `γ ≤ N^8`. -/
  scale_le : γ ≤ (J.bigN : ℝ) ^ 8
  /-- `P` is grounded. -/
  grounded : J.IsGrounded P

/-! ## The rule on one edge -/

/-- The numbers of the edge rule (Definition 5.9) for one edge with scaled reduced cost `s`, where
`X = [-s]₊` and `a = 1/up(1+[s]₊)`: the trial flow `x`, the trial slack `l`, and the pair `(u, w)`. -/
structure EdgeRuleValues where
  /-- The trial flow. -/
  x : ℝ
  /-- The trial slack. -/
  l : ℝ
  /-- The proposed change of flow. -/
  u : ℝ
  /-- The proposed change of price. -/
  w : ℝ

/-- The edge rule (Definition 5.9). With `p = a / √Q` and `λ = p²`, let `t = X + a z - λ s`,
`ν = λ / (p + |t|)`, `x = ([t]₊ + ν) / (1 + λ)`, `l = ([-t]₊ + ν) / λ`, `u = (x - X) / a` and
`w = a (s - l + x) / Q`. -/
noncomputable def edgeRule (Q s z : ℝ) : EdgeRuleValues :=
  let a := edgeScale s
  let p := a / √Q
  let lam := p ^ 2
  let t := s⁻ + a * z - lam * s
  let ν := lam / (p + |t|)
  let x := (t⁺ + ν) / (1 + lam)
  let l := (t⁻ + ν) / lam
  { x, l, u := (x - s⁻) / a, w := a * (s - l + x) / Q }

/-- The prices `P + ((1-α) Q / γ) ∑_j (v_j / V_j) 1_{S_j}`, grounded at the root: the last two lines of
Algorithm 3. -/
noncomputable def FlowInstance.newPrices (J : FlowInstance V E) {T : Type*} [Fintype T] (γ : ℝ)
    (P : SplitVertex J → ℝ) (S : T → Finset (SplitVertex J)) (v : T → ℝ) : SplitVertex J → ℝ :=
  let P' := fun x => P x + (1 - moveRest) * bigQ J.logN / γ *
    ∑ j, v j / testScale J.splitGraph (J.edgeScales γ P) (S j) * ind (S j) x
  fun x => P' x - P' (.inl none)

end MinCostFlowRandomizedNearLinear
