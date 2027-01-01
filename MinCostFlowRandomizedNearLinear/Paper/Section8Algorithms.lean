module

public import MinCostFlowRandomizedNearLinear.Paper.Section8Defs

/-!
# Building the tests (Section 8): the algorithms

Algorithms 6 and 7 as functions of the random numbers, and Definitions 8.16, 8.20, 8.22 and 8.24.

The paper leaves some choices to the implementation: which flow a split returns, which matrix `J` the
pairing returns, the order of the entries of a row, the names, and the first vertex of a set.
`TreeRules` holds these choices. The results hold for all of them.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

variable {V E : Type*} [Fintype V] [Fintype E]

/-! ## Results for one split -/

/-- What Definition 8.4 and the uses of Section 8 assume about the partitions `𝒫_1, …, 𝒫_i`. -/
structure IsSequence (H : CutGraph V E) (P : ℕ → Setoid V) (i : ℕ) : Prop where
  /-- `𝒫_1` consists of single vertices. -/
  bot : P 1 = ⊥
  /-- `1 ≤ i ≤ κ`. -/
  i_range : 1 ≤ i ∧ i ≤ H.κ

/-- `cand'` arises from `cand` by one round (Definition 8.10), for some choice of the sides and some
flow as in Lemma 8.7. -/
def IsRound (H : CutGraph V E) (P : ℕ → Setoid V) (i : ℕ) (cand cand' : Setoid V) : Prop :=
  ∃ isLeft f, (roundData H P i cand isLeft).IsSplit H f ∧
    cand' = (roundData H P i cand isLeft).children f

/-- `cand` arises from the single candidate `V` by `r` rounds. -/
inductive IsAfterRounds (H : CutGraph V E) (P : ℕ → Setoid V) (i : ℕ) : ℕ → Setoid V → Prop
  /-- No round was made. -/
  | zero : IsAfterRounds H P i 0 ⊤
  /-- One more round. -/
  | succ {r cand cand'} (h : IsAfterRounds H P i r cand) (h' : IsRound H P i cand cand') :
      IsAfterRounds H P i (r + 1) cand'

/-! ## Pairing -/

/-- `d̄_v = up(d(v))` (Definition 8.14). -/
noncomputable def roundedDegree (H : CutGraph V E) (P : Setoid V) (v : V) : ℝ :=
  up (H.crossing P v)

open scoped Classical in
/-- The properties of the matrix `J` in Lemma 8.15, for a round with candidates `cand` and flow `f`. -/
structure IsPairing (H : CutGraph V E) (P : ℕ → Setoid V) (i : ℕ) (cand : Setoid V)
    (isLeft : V → Bool) (f : SplitFlow V E) (J : V → V → ℝ) : Prop where
  /-- `J` is symmetric. -/
  symm : ∀ v v', J v v' = J v' v
  /-- `J ≥ 0`. -/
  nonneg : ∀ v v', 0 ≤ J v v'
  /-- `J` is a matrix on `V_+`. -/
  support : ∀ v v', J v v' ≠ 0 → 0 < H.crossing (P i) v ∧ 0 < H.crossing (P i) v'
  /-- (a) Partners lie in the same child. -/
  same_child : ∀ v v', 0 < J v v' → (roundData H P i cand isLeft).children f v v'
  /-- (b) The row of `v` sums to `d̄_v`, and so does its column. -/
  row_sum : ∀ v, 0 < H.crossing (P i) v → ∑ v', J v v' = roundedDegree H (P i) v
  /-- (c) The marked entries of the row of `v` sum to at least `d̄_v / 8`. -/
  marked_sum : ∀ v, 0 < H.crossing (P i) v →
    roundedDegree H (P i) v / 8 ≤ ∑ v' with IsMarked H (P i) isLeft f v', J v v'
  /-- (d) `∑ J_{vv'} |z_v - z_{v'}| ≤ 2 Λ p(ẑ)`. -/
  cost : ∀ z : ℕ → Finset V → ℝ, ∑ v, ∑ v', J v v' * |atVertices P i z v - atVertices P i z v'| ≤
    2 * H.Λ * priceSize H P i z
  /-- The entries are multiples of `2^(-64 κ) / (2 R)`. -/
  grid : ∀ v v', OnGrid ((2 ^ (64 * H.κ) * (2 * H.R) : ℝ)⁻¹) (J v v')

/-! ## The algorithms

The paper leaves some choices to the implementation: which flow a split returns, which matrix `J` the
pairing returns, the order of the entries of a row, the names, and the first vertex of a set.
`TreeRules` holds these choices. The results hold for all of them. -/

/-- The choices of an implementation of Algorithms 6 and 7. -/
structure TreeRules (H : CutGraph V E) where
  /-- The flow of a split. -/
  split : SplitData V → SplitFlow V E
  /-- The matrix of a round. -/
  pair : (ℕ → Setoid V) → ℕ → Setoid V → (V → Bool) → V → V → ℝ
  /-- The order of the entries of row `v`, for a given set of marked vertices. -/
  order : (V → Prop) → V → List V
  /-- The names at the start of a stage. -/
  name : V → ℕ
  /-- The first vertex of a set. -/
  first : Finset V → V

/-- The conditions on the choices. -/
structure TreeRules.IsValid {H : CutGraph V E} (𝓡 : TreeRules H) : Prop where
  /-- Splits are as in Lemma 8.7. -/
  split : ∀ S : SplitData V, S.IsValid H → S.IsSplit H (𝓡.split S)
  /-- Pairings are as in Lemma 8.15. -/
  pair : ∀ P i cand isLeft, IsSequence H P i →
    IsPairing H P i cand isLeft (𝓡.split (roundData H P i cand isLeft)) (𝓡.pair P i cand isLeft)
  /-- Every row lists all vertices once. -/
  order_mem : ∀ marked v, (𝓡.order marked v).Nodup ∧ ∀ v', v' ∈ 𝓡.order marked v
  /-- The marked vertices come first. -/
  order_marked : ∀ marked v, (𝓡.order marked v).Pairwise fun a b => marked b → marked a
  /-- The names are distinct. -/
  name_injective : Function.Injective 𝓡.name
  /-- The names have `κ` bits. -/
  name_lt : ∀ v, 𝓡.name v < 2 ^ H.κ
  /-- The first vertex of a nonempty set lies in the set. -/
  first_mem : ∀ C : Finset V, C.Nonempty → 𝓡.first C ∈ C

/-- What a stage (Algorithm 7) keeps from round to round. -/
structure StageState (V : Type*) where
  /-- The candidates. -/
  cand : Setoid V
  /-- The names. -/
  name : V → ℕ
  /-- The index of the current bit. -/
  bit : ℕ

namespace TreeRules

variable {H : CutGraph V E} (𝓡 : TreeRules H)

/-- The side of `v` in a round of Algorithm 7: left if the current bit of its name is `0`. -/
def side (s : StageState V) : V → Bool :=
  fun v => !(s.name v).testBit s.bit

open scoped Classical in
/-- The partner of `v` for the random number `ω` (Algorithm 7): the first entry of row `v` at which the
partial sum of `J_{vv'} / d̄_v` exceeds `ω`. A vertex without such an entry keeps its own name. -/
noncomputable def partner (P : ℕ → Setoid V) (i : ℕ) (s : StageState V) (ω : ℝ) (v : V) : V :=
  let S := roundData H P i s.cand (side s)
  let row := 𝓡.order (IsMarked H (P i) (side s) (𝓡.split S)) v
  let J := 𝓡.pair P i s.cand (side s) v
  (row[row.findIdx fun v' => decide (ω <
    ((row.take (row.idxOf v' + 1)).map J).sum / roundedDegree H (P i) v)]?).getD v

/-- One round of Algorithm 7 with the random number `ω`. -/
noncomputable def round (P : ℕ → Setoid V) (i : ℕ) (s : StageState V) (ω : ℝ) : StageState V where
  cand := (roundData H P i s.cand (side s)).children (𝓡.split (roundData H P i s.cand (side s)))
  name v := s.name (𝓡.partner P i s ω v)
  bit := if ω < 1 / 8 ∧ s.bit + 1 < H.κ then s.bit + 1 else s.bit

/-- The candidates after `r` rounds of a stage (Algorithm 7) that starts with the candidates `cand` and
uses the random numbers `ω 0, ω 1, …`. -/
noncomputable def stageState (P : ℕ → Setoid V) (i : ℕ) (cand : Setoid V) (ω : ℕ → ℝ) :
    ℕ → StageState V
  | 0 => { cand := cand, name := 𝓡.name, bit := 0 }
  | r + 1 => 𝓡.round P i (stageState P i cand ω r) (ω r)

/-- The candidates after one stage of `K` rounds. -/
noncomputable def stage (P : ℕ → Setoid V) (i : ℕ) (cand : Setoid V) (ω : ℕ → ℝ) : Setoid V :=
  (𝓡.stageState P i cand ω H.K).cand

/-- The candidates after `s` stages that start from the single candidate `V`. -/
noncomputable def stages (P : ℕ → Setoid V) (i : ℕ) (ω : ℕ → ℝ) : ℕ → Setoid V
  | 0 => ⊤
  | s + 1 => 𝓡.stage P i (stages P i ω s) fun r => ω (s * H.K + r)

/-- The candidates after all `m` rounds of a transition. -/
noncomputable def candidates (P : ℕ → Setoid V) (i : ℕ) (ω : ℕ → ℝ) : Setoid V :=
  𝓡.stages P i ω (H.m / H.K)

/-- The flow of the last split of a transition. -/
noncomputable def lastFlow (P : ℕ → Setoid V) (i : ℕ) (ω : ℕ → ℝ) : SplitFlow V E :=
  𝓡.split (lastData H P i (𝓡.candidates P i ω))

/-- The vertex `v` is high in the transition from `𝒫_i`. All vertices are low in an added transition,
which starts from a partition with one block (Definition 8.22). -/
def IsHigh (P : ℕ → Setoid V) (i : ℕ) (ω : ℕ → ℝ) (v : V) : Prop :=
  P i ≠ ⊤ ∧ ¬(𝓡.lastFlow P i ω).low {v}

/-- The partition `𝒫_{i+1}` (Algorithm 6): "the nonempty sets `T ∩ V_hi` for all candidates `T` and the
nonempty sets `B ∩ V_lo` for all `B ∈ 𝒫_i`". A partition with one block is repeated. -/
def next (P : ℕ → Setoid V) (i : ℕ) (ω : ℕ → ℝ) : Setoid V where
  r v v' := (𝓡.IsHigh P i ω v ∧ 𝓡.IsHigh P i ω v' ∧ 𝓡.candidates P i ω v v') ∨
    (¬𝓡.IsHigh P i ω v ∧ ¬𝓡.IsHigh P i ω v' ∧ P i v v')
  iseqv :=
    { refl := fun v => by
        by_cases h : 𝓡.IsHigh P i ω v
        · exact .inl ⟨h, h, Setoid.refl' _ v⟩
        · exact .inr ⟨h, h, Setoid.refl' _ v⟩
      symm := fun h => h.imp (fun h => ⟨h.2.1, h.1, Setoid.symm' _ h.2.2⟩)
        fun h => ⟨h.2.1, h.1, Setoid.symm' _ h.2.2⟩
      trans := by
        rintro _ _ _ (h | h) (h' | h')
        · exact .inl ⟨h.1, h'.2.1, Setoid.trans' _ h.2.2 h'.2.2⟩
        · exact absurd h.2.1 h'.1
        · exact absurd h'.1 h.2.1
        · exact .inr ⟨h.1, h'.2.1, Setoid.trans' _ h.2.2 h'.2.2⟩ }

/-- The partitions `𝒫_1, …, 𝒫_i` of Algorithm 6, for the random numbers `ω i r` of round `r` of the
transition from `𝒫_i`. -/
noncomputable def parts (ω : ℕ → ℕ → ℝ) : ℕ → ℕ → Setoid V
  | 0 => fun _ => ⊥
  | 1 => fun _ => ⊥
  | i + 2 => Function.update (parts ω (i + 1)) (i + 2) (𝓡.next (parts ω (i + 1)) (i + 1) (ω (i + 1)))

end TreeRules

/-- The random numbers of all rounds of all transitions: for each a number `a < 2^(128 κ)`, which stands
for `ω = a / 2^(128 κ)`. All outcomes have the same probability. -/
abbrev Outcome (H : CutGraph V E) : Type :=
  Fin H.κ₀ → Fin H.m → Fin (2 ^ (128 * H.κ))

/-- The number `ω` of round `r` of the transition from `𝒫_i`. -/
noncomputable def Outcome.value {H : CutGraph V E} (o : Outcome H) (i r : ℕ) : ℝ :=
  if h : i < H.κ₀ ∧ r < H.m then ((o ⟨i, h.1⟩ ⟨r, h.2⟩ : ℕ) : ℝ) / 2 ^ (128 * H.κ) else 0

/-- The expectation of `X` for a uniform element of a finite type. -/
noncomputable def average {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) : ℝ :=
  (∑ o, X o) / Fintype.card Ω

/-- The distance `μ(z)` to vectors that are constant on every candidate (Definition 8.16): the minimum of
`∑_v d_i(v) |z_v - c_v|`. -/
noncomputable def distToConst (H : CutGraph V E) (P cand : Setoid V) (z : V → ℝ) : ℝ :=
  ⨅ c : { c : V → ℝ // ∀ v v', cand v v' → c v = c v' }, ∑ v, (H.crossing P v : ℝ) * |z v - c.1 v|

/-! ## The last split -/

section LastSplit

variable {H : CutGraph V E} (hH : H.IsValid) {P : ℕ → Setoid V} {i : ℕ} (hP : IsSequence H P i)
  {cand : Setoid V} (hc : IsAfterRounds H P i H.m cand)

/-- `P'` is the partition that Algorithm 6 makes from the last split with the flow `f`. -/
def IsNextPartition (P : ℕ → Setoid V) (i : ℕ) (cand : Setoid V) (f : SplitFlow V E)
    (P' : Setoid V) : Prop :=
  ∀ v v', P' v v' ↔ (¬f.low {v} ∧ ¬f.low {v'} ∧ cand v v') ∨ (f.low {v} ∧ f.low {v'} ∧ P i v v')

/-- `d^new_i(v)`: the weight of the edges at `v` that cross `𝒫_{i+1}` but not `𝒫_i` (Definition 8.20). -/
noncomputable def newDegree (H : CutGraph V E) (P P' : Setoid V) (v : V) : ℕ :=
  H.weightOf fun e => H.IsEnd e v ∧ ¬P' (H.graph.src e) (H.graph.tgt e) ∧
    P (H.graph.src e) (H.graph.tgt e)

end LastSplit

/-! ## The extension of a fixed price vector -/

namespace TreeRules

variable {H : CutGraph V E} (𝓡 : TreeRules H) (o : Outcome H) (z : V → ℝ)

/-- The partitions `𝒫_1, …, 𝒫_i` for the outcome `o`. -/
noncomputable def partsOf (i : ℕ) : ℕ → Setoid V :=
  𝓡.parts o.value i

/-- `v` is high in the transition from `𝒫_i`, for the outcome `o`. -/
def High (i : ℕ) (v : V) : Prop :=
  𝓡.IsHigh (𝓡.partsOf o i) i (o.value i) v

open scoped Classical in
/-- The vectors `f_1, f_2, …` (Definition 8.22). A high vertex gets the average of `z` over its candidate
`T` with weights `d_i`, or the price of the first vertex of `T` if `d_i(T) = 0`. -/
noncomputable def f : ℕ → V → ℝ
  | 0 => z
  | 1 => z
  | i + 2 => fun v =>
      let T := block (𝓡.candidates (𝓡.partsOf o (i + 1)) (i + 1) (o.value (i + 1))) v
      let d := fun v' => (H.crossing (𝓡.partsOf o (i + 1) (i + 1)) v' : ℝ)
      if 𝓡.High o (i + 1) v then
        if ∑ v' ∈ T, d v' = 0 then z (𝓡.first T) else (∑ v' ∈ T, d v' * z v') / ∑ v' ∈ T, d v'
      else f (i + 1) v

/-- The prices `ẑ_i` on `ℱ_i` (Definition 8.22): the group `C` at level `j` gets `f_j[C]`. -/
noncomputable def zhat (j : ℕ) (C : Finset V) : ℝ :=
  𝓡.f o z j (𝓡.first C)

/-- `𝒞_i = |ẑ_i|_{ℱ_i}` (Definition 8.22). -/
noncomputable def variationAt (i : ℕ) : ℝ :=
  forestVariation H (𝓡.partsOf o i) i (𝓡.zhat o z)

/-- `d_i` as a real vector. -/
noncomputable def degree (i : ℕ) (v : V) : ℝ :=
  H.crossing (𝓡.partsOf o i i) v

open scoped Classical in
/-- `y_i(v) = |z_v - f_{i+1}(v)|` for high vertices and `0` for low ones (Definition 8.24). -/
noncomputable def y (i : ℕ) (v : V) : ℝ :=
  if 𝓡.High o i v then |z v - 𝓡.f o z (i + 1) v| else 0

/-- `ρ_i(v) = |z_v - f_i(v)|` (Definition 8.24). -/
noncomputable def ρ (i : ℕ) (v : V) : ℝ :=
  |z v - 𝓡.f o z i v|

/-- `Y_i(v) = ∑_{j<i} y_j(v)` (Definition 8.24). -/
noncomputable def Y (i : ℕ) (v : V) : ℝ :=
  ∑ j ∈ Finset.Ico 1 i, 𝓡.y o z j v

/-- `ℓ_i(v) = ∑_{j<i} |f_{j+1}(v) - f_j(v)|` (Definition 8.24). -/
noncomputable def pathLength (i : ℕ) (v : V) : ℝ :=
  ∑ j ∈ Finset.Ico 1 i, |𝓡.f o z (j + 1) v - 𝓡.f o z j v|

/-- The potential `Φ_i = 𝒞_i + d_iᵀ (ρ_i + 2 Y_i)` (Definition 8.24). -/
noncomputable def Φ (i : ℕ) : ℝ :=
  𝓡.variationAt o z i + ∑ v, 𝓡.degree o i v * (𝓡.ρ o z i v + 2 * 𝓡.Y o z i v)

open scoped Classical in
/-- `μ_i`: the number `μ(z)` after the rounds of the transition from `𝒫_i`, or zero for an added
transition (Lemma 8.25). -/
noncomputable def μ (i : ℕ) : ℝ :=
  if 𝓡.partsOf o i i = ⊤ then 0
  else distToConst H (𝓡.partsOf o i i) (𝓡.candidates (𝓡.partsOf o i) i (o.value i)) z

/-- The output of Algorithm 6: `T` is `ℱ_i` after suppression, for the first `i` for which `𝒫_i` has one
block. After suppression different nodes have different leaf sets. So `T` has exactly one node for
every group of `ℱ_i`. -/
def IsOutput (T : CutTree V) : Prop :=
  ∃ i, 1 ≤ i ∧ 𝓡.partsOf o i i = ⊤ ∧ (∀ j, 1 ≤ j → j < i → 𝓡.partsOf o i j ≠ ⊤) ∧
    (∀ x, ∃ j v, 1 ≤ j ∧ j ≤ i ∧ T.leaves x = group (𝓡.partsOf o i) i j v) ∧
    ∀ j v, 1 ≤ j → j ≤ i → ∃! x, T.leaves x = group (𝓡.partsOf o i) i j v

end TreeRules

end MinCostFlowRandomizedNearLinear
