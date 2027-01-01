module

public import MinCostFlowRandomizedNearLinear.Program.Section7.Scatter

/-!
# One pass of Algorithm 5 on integers

All vectors are lists of integers. The unit of `p`, `x`, `y` and `ȳ` is `Δ = 2^(-64 ℓ)`. The unit of `d`
is finer, `2^-(320 ℓ + 1 + q)` with `θ = 2^-q`, because the first `d` is not a multiple of `Δ`. This is
also the unit of `v`. No other number of a pass is rounded: `a` and `q` have the unit `2^(-128 ℓ)`, and
`ϱ` has the unit `2^-(256 ℓ + 1)`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace BoxProgram

open Cslib.WordRAM

/-! ### Entrywise operations on six lists -/

/-- The numbers that an entrywise operation gets: `ℓ` and the exponent `q` of `θ`, and one entry of each
of six lists. An operation that needs fewer lists ignores the others. -/
abbrev Row : Type := (ℕ × ℕ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)

abbrev rowL : Layout Row := (Layout.nat.prod .nat).prod
  (Layout.int.prod (Layout.int.prod (Layout.int.prod (Layout.int.prod (Layout.int.prod .int)))))

/-- The numbers have at most `k (ℓ + 1)` bits. -/
structure RowDom (k : ℕ) (P : Row → Prop) (y : Row) : Prop where
  pos : P y
  q : y.1.2 ≤ k * (y.1.1 + 1)
  s1 : Nat.size y.2.1.natAbs ≤ k * (y.1.1 + 1)
  s2 : Nat.size y.2.2.1.natAbs ≤ k * (y.1.1 + 1)
  s3 : Nat.size y.2.2.2.1.natAbs ≤ k * (y.1.1 + 1)
  s4 : Nat.size y.2.2.2.2.1.natAbs ≤ k * (y.1.1 + 1)
  s5 : Nat.size y.2.2.2.2.2.1.natAbs ≤ k * (y.1.1 + 1)
  s6 : Nat.size y.2.2.2.2.2.2.natAbs ≤ k * (y.1.1 + 1)

/-- The operation `φ` takes `O(ℓ)` steps on inputs with `O(ℓ)` bits and `P`. -/
def IsOp (P : Row → Prop) (φ : Row → ℤ) : Prop :=
  ∀ k, Num rowL (RowDom k P) (fun y => y.1.1) (fun y => y.1.1) φ

/-- `φ` is applied to every entry. -/
def zip6 (φ : Row → ℤ) (sc : ℕ × ℕ) (n : ℕ) (l1 l2 l3 l4 l5 l6 : List ℤ) : List ℤ :=
  (List.range n).map fun i => φ (sc, (l1.getD i 0, l2.getD i 0, l3.getD i 0, l4.getD i 0,
    l5.getD i 0, l6.getD i 0))

theorem length_zip6 (φ : Row → ℤ) (sc : ℕ × ℕ) (n : ℕ) (l1 l2 l3 l4 l5 l6 : List ℤ) :
    (zip6 φ sc n l1 l2 l3 l4 l5 l6).length = n := by simp [zip6]

theorem getD_zip6 (φ : Row → ℤ) (sc : ℕ × ℕ) {n i : ℕ} (hi : i < n) (l1 l2 l3 l4 l5 l6 : List ℤ) :
    (zip6 φ sc n l1 l2 l3 l4 l5 l6).getD i 0 = φ (sc, (l1.getD i 0, l2.getD i 0, l3.getD i 0,
      l4.getD i 0, l5.getD i 0, l6.getD i 0)) := by
  rw [List.getD_eq_getElem _ _ (by rwa [length_zip6])]
  simp [zip6]

section Leaves

variable (k : ℕ) (P : Row → Prop)

/-- The parts of a row. -/
theorem row_leaves :
    let D := RowDom k P
    let h : Row → ℕ := fun y => y.1.1
    Amt rowL D h h (fun y => y.1.1) ∧ Amt rowL D h h (fun y => y.1.2) ∧
    Num rowL D h h (fun y => y.2.1) ∧ Num rowL D h h (fun y => y.2.2.1) ∧
    Num rowL D h h (fun y => y.2.2.2.1) ∧ Num rowL D h h (fun y => y.2.2.2.2.1) ∧
    Num rowL D h h (fun y => y.2.2.2.2.2.1) ∧ Num rowL D h h (fun y => y.2.2.2.2.2.2) := by
  intro D h
  have h0 := ident rowL D h h
  have h1 := snd h0
  have h2 := snd h1
  have h3 := snd h2
  have h4 := snd h3
  have h5 := snd h4
  exact ⟨⟨fst (fst h0), 1, fun y _ => by change y.1.1 ≤ 1 * (y.1.1 + 1); omega⟩,
    ⟨snd (fst h0), k, fun y hy => hy.q⟩,
    ⟨fst h1, k, fun y hy => hy.s1⟩, ⟨fst h2, k, fun y hy => hy.s2⟩, ⟨fst h3, k, fun y hy => hy.s3⟩,
    ⟨fst h4, k, fun y hy => hy.s4⟩, ⟨fst h5, k, fun y hy => hy.s5⟩, ⟨snd h5, k, fun y hy => hy.s6⟩⟩

end Leaves

/-! ### The operations of a pass -/

/-- `a = 1 + B p`, from `B p`. -/
def opA (y : Row) : ℤ := 2 ^ (2 * (64 * y.1.1)) + y.2.1
/-- A difference. -/
def opSub (y : Row) : ℤ := y.2.1 - y.2.2.1
/-- A square. -/
def opSq (y : Row) : ℤ := y.2.1 * y.2.1
/-- `ϱ = p (φ(x) - 2 q(x))`, from `p`, `Bᵀ x²` and `q(x)`. -/
def opRho (y : Row) : ℤ :=
  y.2.1 * (2 ^ (3 * (64 * y.1.1) + 1) - y.2.2.1 - y.2.2.2.1 * 2 ^ (64 * y.1.1 + 2))
/-- `v = (1 + θ) A ϱ`, from `A ϱ`. -/
def opV (y : Row) : ℤ := y.2.1 * (2 ^ y.1.2 + 1)
/-- The denominator in `opY`. -/
def opDen (y : Row) : ℤ := y.2.2.1 * 2 ^ (2 * (64 * y.1.1) + 1 + y.1.2)
/-- `y = [clip(x + (v - d) / a)]`, from `x`, `a`, `v`, `d` and the ends of the interval. -/
def opY (y : Row) : ℤ :=
  max y.2.2.2.2.2.1 (min y.2.2.2.2.2.2
    (tdiv (y.2.1 * opDen y + (y.2.2.2.1 - y.2.2.2.2.1)) (opDen y)))
/-- `p' = ⌈p (1 - q + q²)⌉`, from `p` and `q`. -/
def opP (y : Row) : ℤ :=
  -(-(y.2.1 * (2 ^ (4 * (64 * y.1.1)) - y.2.2.1 * 2 ^ (2 * (64 * y.1.1)) + y.2.2.1 * y.2.2.1)) /
    2 ^ (4 * (64 * y.1.1)))
/-- `x' = [a y / a']`, from `a`, `y` and `a'`. -/
def opX (y : Row) : ℤ := tdiv (y.2.1 * y.2.2.1) y.2.2.2.1
/-- `d' = [(1 + θ) d - θ v]`, from `d` and `v`. -/
def opD (y : Row) : ℤ :=
  tdiv (y.2.1 * (2 ^ y.1.2 + 1) - y.2.2.1) (2 ^ (4 * (64 * y.1.1) + 1 + 2 * y.1.2)) *
    2 ^ (4 * (64 * y.1.1) + 1 + y.1.2)
/-- `2^q ȳ + y`. -/
def opMid (y : Row) : ℤ := y.2.1 * 2 ^ y.1.2 + y.2.2.1
/-- The new average, from `ȳ`, `y` and `d'`. -/
def opBar (y : Row) : ℤ :=
  if 0 < y.2.2.2.1 then opMid y / (2 ^ y.1.2 + 1) else -(-opMid y / (2 ^ y.1.2 + 1))

/-- No condition on the row. -/
def NoCond (_ : Row) : Prop := True

theorem isOp_A : IsOp NoCond opA := fun k => by
  obtain ⟨hl, hq, h1, -⟩ := row_leaves k NoCond
  exact (Num.pow ((hl.cmul 64).cmul 2)).add h1

theorem isOp_Sub : IsOp NoCond opSub := fun k => by
  obtain ⟨hl, hq, h1, h2, -⟩ := row_leaves k NoCond
  exact h1.sub h2

theorem isOp_Sq : IsOp NoCond opSq := fun k => by
  obtain ⟨hl, hq, h1, h2, -⟩ := row_leaves k NoCond
  exact h1.mul h1 fun _ _ => le_rfl

theorem isOp_Rho : IsOp NoCond opRho := fun k => by
  obtain ⟨hl, hq, h1, h2, h3, -⟩ := row_leaves k NoCond
  exact h1.mul (((Num.pow (((hl.cmul 64).cmul 3).add (Amt.const 1))).sub h2).sub
    (h3.shift ((hl.cmul 64).add (Amt.const 2)))) fun _ _ => le_rfl

theorem isOp_V : IsOp NoCond opV := fun k => by
  obtain ⟨hl, hq, h1, -⟩ := row_leaves k NoCond
  exact h1.mul ((Num.pow hq).add Num.one) fun _ _ => le_rfl

theorem isOp_Y : IsOp (fun y => 0 < y.2.2.1) opY := fun k => by
  obtain ⟨hl, hq, h1, h2, h3, h4, h5, h6⟩ := row_leaves k fun y => 0 < y.2.2.1
  have hd : Num rowL (RowDom k fun y => 0 < y.2.2.1) (fun y => y.1.1) (fun y => y.1.1) opDen :=
    h2.shift ((((hl.cmul 64).cmul 2).add (Amt.const 1)).add hq)
  exact h5.max (h6.min (((h1.mul hd fun _ _ => le_rfl).add (h3.sub h4)).tdiv hd
    (fun y hy => mul_pos hy.pos (by positivity)) fun _ _ => le_rfl))

theorem isOp_P : IsOp NoCond opP := fun k => by
  obtain ⟨hl, hq, h1, h2, -⟩ := row_leaves k NoCond
  have e4 := Num.pow ((hl.cmul 64).cmul 4)
  exact ((h1.mul ((e4.sub (h2.shift ((hl.cmul 64).cmul 2))).add (h2.mul h2 fun _ _ => le_rfl))
    fun _ _ => le_rfl).neg.div e4 (fun _ _ => by positivity) fun _ _ => le_rfl).neg

theorem isOp_X : IsOp (fun y => 0 < y.2.2.2.1) opX := fun k => by
  obtain ⟨hl, hq, h1, h2, h3, -⟩ := row_leaves k fun y => 0 < y.2.2.2.1
  exact (h1.mul h2 fun _ _ => le_rfl).tdiv h3 (fun y hy => hy.pos) fun _ _ => le_rfl

theorem isOp_D : IsOp NoCond opD := fun k => by
  obtain ⟨hl, hq, h1, h2, -⟩ := row_leaves k NoCond
  have e := ((hl.cmul 64).cmul 4).add (Amt.const 1)
  exact (((h1.mul ((Num.pow hq).add Num.one) fun _ _ => le_rfl).sub h2).tdiv
    (Num.pow (e.add (hq.cmul 2))) (fun _ _ => by positivity) fun _ _ => le_rfl).shift (e.add hq)

theorem isOp_Bar : IsOp NoCond opBar := fun k => by
  obtain ⟨hl, hq, h1, h2, h3, -⟩ := row_leaves k NoCond
  have hm := (h1.shift hq).add h2
  have hd := (Num.pow hq).add Num.one
  refine (Num.ite (lt Num.zero h3) (hm.div hd (fun _ _ => by positivity) fun _ _ => le_rfl)
    (hm.neg.div hd (fun _ _ => by positivity) fun _ _ => le_rfl).neg).congr fun y _ => ?_
  simp only [opBar, opMid, decide_eq_true_eq]

/-! ### The vectors of a pass -/

/-- What stays fixed in all passes: `ℓ`, the exponent `q` of `θ`, the numbers `n` of rows and `m` of
columns of `A`, the nonzero entries of `A`, `Aᵀ`, `B` and `Bᵀ`, and the ends of the intervals. -/
structure Ctx where
  ell : ℕ
  q : ℕ
  n : ℕ
  m : ℕ
  eA : List Ent
  eAT : List Ent
  eB : List Ent
  eBT : List Ent
  lo : List ℤ
  hi : List ℤ

namespace Ctx

/-- The parts of a context in one tuple. -/
def tuple (c : Ctx) : (ℕ × ℕ × ℕ × ℕ) × (List Ent × List Ent × List Ent × List Ent) ×
    (List ℤ × List ℤ) :=
  ((c.ell, c.q, c.n, c.m), (c.eA, c.eAT, c.eB, c.eBT), (c.lo, c.hi))

/-- How a context is stored. -/
def layout : Layout Ctx :=
  ((Layout.nat.prod (Layout.nat.prod (Layout.nat.prod .nat))).prod
    ((entL.list.prod (entL.list.prod (entL.list.prod entL.list))).prod
      (Layout.int.list.prod Layout.int.list))).comap tuple

/-- `a = 1 + B p`. -/
def aVec (c : Ctx) (p : List ℤ) : List ℤ :=
  let r := scat (64 * c.ell) c.n c.eB p
  zip6 opA (c.ell, c.q) c.n r r r r r r

/-- `Aᵀ (u - w)`. -/
def qVec (c : Ctx) (u w : List ℤ) : List ℤ :=
  scat (64 * c.ell) c.m c.eAT (zip6 opSub (c.ell, c.q) c.n u w w w w w)

/-- `Bᵀ x²`. -/
def sqVec (c : Ctx) (x : List ℤ) : List ℤ :=
  scat (64 * c.ell) c.m c.eBT (zip6 opSq (c.ell, c.q) c.n x x x x x x)

/-- `ϱ`. -/
def rhoVec (c : Ctx) (p x b : List ℤ) : List ℤ :=
  let r := c.qVec x b
  zip6 opRho (c.ell, c.q) c.m p (c.sqVec x) r r r r

/-- `v`. -/
def vVec (c : Ctx) (p x b : List ℤ) : List ℤ :=
  let r := scat (64 * c.ell) c.n c.eA (c.rhoVec p x b)
  zip6 opV (c.ell, c.q) c.n r r r r r r

/-- `y`. -/
def yVec (c : Ctx) (p x b d : List ℤ) : List ℤ :=
  zip6 opY (c.ell, c.q) c.n x (c.aVec p) (c.vVec p x b) d c.lo c.hi

/-- `p'`. -/
def pVec (c : Ctx) (p x b d : List ℤ) : List ℤ :=
  let r := c.qVec (c.yVec p x b d) b
  zip6 opP (c.ell, c.q) c.m p r r r r r

/-- `x'`. -/
def xVec (c : Ctx) (p x b d : List ℤ) : List ℤ :=
  let r := c.aVec (c.pVec p x b d)
  zip6 opX (c.ell, c.q) c.n (c.aVec p) (c.yVec p x b d) r r r r

/-- `d'`. -/
def dVec (c : Ctx) (p x b d : List ℤ) : List ℤ :=
  let r := c.vVec p x b
  zip6 opD (c.ell, c.q) c.n d r r r r r

/-- `ȳ'`. -/
def barVec (c : Ctx) (p x b d : List ℤ) : List ℤ :=
  let r := c.dVec p x b d
  zip6 opBar (c.ell, c.q) c.n b (c.yVec p x b d) r r r r

end Ctx

/-- The state `(p, x, ȳ, d)`. -/
abbrev St : Type := List ℤ × List ℤ × List ℤ × List ℤ

/-- How a state is stored. -/
abbrev stL : Layout St :=
  Layout.int.list.prod (Layout.int.list.prod (Layout.int.list.prod Layout.int.list))

/-- One pass. -/
def pass (c : Ctx) (s : St) : St :=
  (c.pVec s.1 s.2.1 s.2.2.1 s.2.2.2, c.xVec s.1 s.2.1 s.2.2.1 s.2.2.2,
    c.barVec s.1 s.2.1 s.2.2.1 s.2.2.2, c.dVec s.1 s.2.1 s.2.2.1 s.2.2.2)

/-! ### The program of a pass -/

/-- The entries of a matrix with `t` rows and `s` columns, in a context with `n` rows. -/
structure GoodEnts (ell n t s : ℕ) (l : List Ent) : Prop where
  lt : ∀ a ∈ l, a.1 < t ∧ a.2.1 < s
  exp_le : ∀ a ∈ l, a.2.2.2 ≤ 64 * ell
  length_le : l.length ≤ 4 * ell * n

/-- What the program needs of a context. -/
structure GoodCtx (k : ℕ) (c : Ctx) : Prop where
  ell_pos : 1 ≤ c.ell
  q_le : c.q ≤ 6 * c.ell
  n_le : c.n ≤ 2 ^ c.ell
  m_le : c.m ≤ 2 * c.n
  eA : GoodEnts c.ell c.n c.n c.m c.eA
  eAT : GoodEnts c.ell c.n c.m c.n c.eAT
  eB : GoodEnts c.ell c.n c.n c.m c.eB
  eBT : GoodEnts c.ell c.n c.m c.n c.eBT
  lo_length : c.lo.length = c.n
  hi_length : c.hi.length = c.n
  lo_size : ∀ z ∈ c.lo, Nat.size z.natAbs ≤ k * (c.ell + 1)
  hi_size : ∀ z ∈ c.hi, Nat.size z.natAbs ≤ k * (c.ell + 1)

/-- What the program needs of a state: the lengths, `O(ℓ)` bits, and positive step sizes, which are
divisors. -/
structure GoodSt (k : ℕ) (c : Ctx) (s : St) : Prop where
  p_length : s.1.length = c.m
  x_length : s.2.1.length = c.n
  b_length : s.2.2.1.length = c.n
  d_length : s.2.2.2.length = c.n
  p_size : ∀ z ∈ s.1, Nat.size z.natAbs ≤ k * (c.ell + 1)
  x_size : ∀ z ∈ s.2.1, Nat.size z.natAbs ≤ k * (c.ell + 1)
  b_size : ∀ z ∈ s.2.2.1, Nat.size z.natAbs ≤ k * (c.ell + 1)
  d_size : ∀ z ∈ s.2.2.2, Nat.size z.natAbs ≤ k * (c.ell + 1)
  a_pos : ∀ i < c.n, 0 < (c.aVec s.1).getD i 0
  a_pos' : ∀ i < c.n, 0 < (c.aVec (c.pVec s.1 s.2.1 s.2.2.1 s.2.2.2)).getD i 0

section Program

variable {X : Type*} {A : Layout X} {dom : X → Prop} {h W : X → ℕ}

/-- An entrywise operation on six vectors. -/
theorem Vec.zip6 {P : Row → Prop} {φ : Row → ℤ} (hφ : IsOp P φ) {q n : X → ℕ}
    (hh : Computes A .nat h dom h W) (hq : Computes A .nat q dom h W) (hq' : ∀ x, dom x → q x ≤ 6 * h x)
    (hn : Computes A .nat n dom h W) (K : ℕ) (hW : ∀ x, dom x → n x * (h x + 1) ≤ K * (W x + 1))
    {l1 l2 l3 l4 l5 l6 : X → List ℤ}
    (h1 : Vec A dom h W n l1) (h2 : Vec A dom h W n l2) (h3 : Vec A dom h W n l3)
    (h4 : Vec A dom h W n l4) (h5 : Vec A dom h W n l5) (h6 : Vec A dom h W n l6)
    (hP : ∀ x, dom x → ∀ i < n x, P ((h x, q x), ((l1 x).getD i 0, (l2 x).getD i 0, (l3 x).getD i 0,
      (l4 x).getD i 0, (l5 x).getD i 0, (l6 x).getD i 0))) :
    Vec A dom h W n fun x =>
      BoxProgram.zip6 φ (h x, q x) (n x) (l1 x) (l2 x) (l3 x) (l4 x) (l5 x) (l6 x) := by
  obtain ⟨c1, e1, k1, b1⟩ := h1
  obtain ⟨c2, e2, k2, b2⟩ := h2
  obtain ⟨c3, e3, k3, b3⟩ := h3
  obtain ⟨c4, e4, k4, b4⟩ := h4
  obtain ⟨c5, e5, k5, b5⟩ := h5
  obtain ⟨c6, e6, k6, b6⟩ := h6
  -- one constant for all lists
  let k := k1 + k2 + k3 + k4 + k5 + k6 + 6
  have hk : ∀ k' ≤ k, ∀ a b : ℕ, a ≤ k' * (b + 1) → a ≤ k * (b + 1) := fun k' hk' a b h =>
    h.trans (Nat.mul_le_mul_right _ hk')
  obtain ⟨cφ, kφ, bφ⟩ := hφ k
  let LL := (Layout.nat.prod .nat).prod (Layout.int.list.prod (Layout.int.list.prod
    (Layout.int.list.prod (Layout.int.list.prod (Layout.int.list.prod Layout.int.list)))))
  let g : X → (ℕ × ℕ) × (List ℤ × List ℤ × List ℤ × List ℤ × List ℤ × List ℤ) := fun x =>
    ((h x, q x), (l1 x, l2 x, l3 x, l4 x, l5 x, l6 x))
  have hg : Computes A LL g dom h W :=
    pair (pair hh hq) (pair c1 (pair c2 (pair c3 (pair c4 (pair c5 c6)))))
  let D : ((ℕ × ℕ) × (List ℤ × List ℤ × List ℤ × List ℤ × List ℤ × List ℤ)) × ℕ → Prop :=
    fun y => ∃ x, dom x ∧ y.1 = g x ∧ y.2 < n x
  let hD : ((ℕ × ℕ) × (List ℤ × List ℤ × List ℤ × List ℤ × List ℤ × List ℤ)) × ℕ → ℕ :=
    fun y => y.1.1.1
  have h0 := ident (LL.prod .nat) D hD hD
  have hi := snd h0
  have t1 := snd (fst h0)
  have t2 := snd t1
  have t3 := snd t2
  have t4 := snd t3
  have t5 := snd t4
  have n1 : Num (LL.prod .nat) D hD hD fun y => y.1.2.1.getD y.2 0 :=
    Num.get (fst t1) hi (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact hi.trans_eq (e1 x hx).symm) k1
      (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact b1 x hx)
  have n2 : Num (LL.prod .nat) D hD hD fun y => y.1.2.2.1.getD y.2 0 :=
    Num.get (fst t2) hi (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact hi.trans_eq (e2 x hx).symm) k2
      (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact b2 x hx)
  have n3 : Num (LL.prod .nat) D hD hD fun y => y.1.2.2.2.1.getD y.2 0 :=
    Num.get (fst t3) hi (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact hi.trans_eq (e3 x hx).symm) k3
      (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact b3 x hx)
  have n4 : Num (LL.prod .nat) D hD hD fun y => y.1.2.2.2.2.1.getD y.2 0 :=
    Num.get (fst t4) hi (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact hi.trans_eq (e4 x hx).symm) k4
      (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact b4 x hx)
  have n5 : Num (LL.prod .nat) D hD hD fun y => y.1.2.2.2.2.2.1.getD y.2 0 :=
    Num.get (fst t5) hi (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact hi.trans_eq (e5 x hx).symm) k5
      (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact b5 x hx)
  have n6 : Num (LL.prod .nat) D hD hD fun y => y.1.2.2.2.2.2.2.getD y.2 0 :=
    Num.get (snd t5) hi (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact hi.trans_eq (e6 x hx).symm) k6
      (by rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩; exact b6 x hx)
  have hrow : Computes (LL.prod .nat) rowL (fun y => (y.1.1, (y.1.2.1.getD y.2 0, y.1.2.2.1.getD y.2 0,
      y.1.2.2.2.1.getD y.2 0, y.1.2.2.2.2.1.getD y.2 0, y.1.2.2.2.2.2.1.getD y.2 0,
      y.1.2.2.2.2.2.2.getD y.2 0))) D hD hD :=
    pair (fst (fst h0)) (pair n1.1 (pair n2.1 (pair n3.1 (pair n4.1 (pair n5.1 n6.1)))))
  have hdom : ∀ y, D y → RowDom k P (y.1.1, (y.1.2.1.getD y.2 0, y.1.2.2.1.getD y.2 0,
      y.1.2.2.2.1.getD y.2 0, y.1.2.2.2.2.1.getD y.2 0, y.1.2.2.2.2.2.1.getD y.2 0,
      y.1.2.2.2.2.2.2.getD y.2 0)) := by
    rintro ⟨_, i⟩ ⟨x, hx, rfl, hi⟩
    refine ⟨hP x hx i hi, hk 6 (by omega) _ _ ((hq' x hx).trans (by change _ ≤ 6 * (h x + 1); omega)),
      hk k1 (by omega) _ _ (size_getD (b1 x hx) i), hk k2 (by omega) _ _ (size_getD (b2 x hx) i),
      hk k3 (by omega) _ _ (size_getD (b3 x hx) i), hk k4 (by omega) _ _ (size_getD (b4 x hx) i),
      hk k5 (by omega) _ _ (size_getD (b5 x hx) i), hk k6 (by omega) _ _ (size_getD (b6 x hx) i)⟩
  exact Vec.tab (h' := fun y => y.1.1) (b := fun y => φ (y.1.1, (y.1.2.1.getD y.2 0,
      y.1.2.2.1.getD y.2 0, y.1.2.2.2.1.getD y.2 0, y.1.2.2.2.2.1.getD y.2 0,
      y.1.2.2.2.2.2.1.getD y.2 0, y.1.2.2.2.2.2.2.getD y.2 0))) hg hn
    ⟨comp cφ hrow 1 hdom (fun y _ => by change y.1.1.1 ≤ 1 * (y.1.1.1 + 1); omega)
      (fun y _ => by change y.1.1.1 ≤ 1 * (y.1.1.1 + 1); omega), kφ, fun y hy => bφ _ (hdom y hy)⟩
    (fun _ _ => rfl) K hW

/-- A product with a sparse matrix. -/
theorem Vec.scat {n t s : X → ℕ} {l : X → List Ent} {u : X → List ℤ}
    (hh : Computes A .nat h dom h W) (ht : Computes A .nat t dom h W)
    (hl : Computes A entL.list l dom h W) (hu : Vec A dom h W s u)
    (hg : ∀ x, dom x → GoodEnts (h x) (n x) (t x) (s x) (l x))
    (hn : ∀ x, dom x → n x ≤ 2 ^ h x) (K : ℕ)
    (hW : ∀ x, dom x → t x + 4 * h x * n x ≤ K * (W x + 1)) :
    Vec A dom h W t fun x => BoxProgram.scat (64 * h x) (t x) (l x) (u x) := by
  obtain ⟨cu, eu, ku, bu⟩ := hu
  have hd : ∀ x, dom x → ScatDom (ku + 4) (h x, t x, l x, u x) := fun x hx => by
    refine ⟨fun a ha => ?_, (hg x hx).exp_le, fun z hz => (bu x hx z hz).trans
      (Nat.mul_le_mul_right _ (by omega)), ?_⟩
    · have := (hg x hx).lt a ha
      exact ⟨this.1, this.2.trans_eq (eu x hx).symm⟩
    · -- the number of entries is at most `4 ℓ 2^ℓ`
      have h1 : (l x).length ≤ h x * 2 ^ (h x + 2) := by
        refine (hg x hx).length_le.trans ?_
        have := Nat.mul_le_mul_left (4 * h x) (hn x hx)
        refine this.trans (le_of_eq ?_)
        rw [pow_add]; ring
      have h2 := (Nat.size_le_size h1).trans (size_shift_le _ _)
      have h3 := size_le_self (h x)
      change Nat.size (l x).length ≤ (ku + 4) * (h x + 1)
      rw [Nat.add_mul]
      omega
  refine ⟨comp (computes_scat (ku + 4)) (pair hh (pair ht (pair hl cu))) (K + 1) hd
    (fun x _ => ?_) (fun x hx => ?_), fun x _ => length_scat _ _ _ _, 2 * (ku + 4) + 64,
    fun x hx z hz => ?_⟩
  · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · have h1 := (hg x hx).length_le
    have h2 := hW x hx
    exact (Nat.add_le_add_left h1 _).trans (h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ K)))
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    have := size_psum (hd x hx) (l x).length i
    simpa only [List.take_length] using this

end Program

section PassProgram

variable (k : ℕ)

/-- The input of a pass is good. The last part is the number of the pass, which is not used. -/
def PassDom (x : Ctx × St × ℕ) : Prop := GoodCtx k x.1 ∧ GoodSt k x.1 x.2.1

/-- **One pass** takes `O(n ℓ)` steps. -/
theorem computes_pass : Computes (Ctx.layout.prod (stL.prod .nat)) stL (fun x => pass x.1 x.2.1)
    (PassDom k) (fun x => x.1.ell) (fun x => x.1.n * x.1.ell) := by
  let A := Ctx.layout.prod (stL.prod .nat)
  let h : Ctx × St × ℕ → ℕ := fun x => x.1.ell
  let W : Ctx × St × ℕ → ℕ := fun x => x.1.n * x.1.ell
  have h0 := ident A (PassDom k) h W
  have hc := uncomap Ctx.tuple (fst h0)
  have c1 := fst hc
  have hell : Computes A .nat h (PassDom k) h W := fst c1
  have hq : Computes A .nat (fun x => x.1.q) (PassDom k) h W := fst (snd c1)
  have hn : Computes A .nat (fun x => x.1.n) (PassDom k) h W := fst (snd (snd c1))
  have hm : Computes A .nat (fun x => x.1.m) (PassDom k) h W := snd (snd (snd c1))
  have c2 := fst (snd hc)
  have heA : Computes A entL.list (fun x => x.1.eA) (PassDom k) h W := fst c2
  have heAT : Computes A entL.list (fun x => x.1.eAT) (PassDom k) h W := fst (snd c2)
  have heB : Computes A entL.list (fun x => x.1.eB) (PassDom k) h W := fst (snd (snd c2))
  have heBT : Computes A entL.list (fun x => x.1.eBT) (PassDom k) h W := snd (snd (snd c2))
  have c3 := snd (snd hc)
  have hlo : Vec A (PassDom k) h W (fun x => x.1.n) fun x => x.1.lo :=
    ⟨fst c3, fun x hx => hx.1.lo_length, k, fun x hx => hx.1.lo_size⟩
  have hhi : Vec A (PassDom k) h W (fun x => x.1.n) fun x => x.1.hi :=
    ⟨snd c3, fun x hx => hx.1.hi_length, k, fun x hx => hx.1.hi_size⟩
  have s0 := fst (snd h0)
  have hp : Vec A (PassDom k) h W (fun x => x.1.m) fun x => x.2.1.1 :=
    ⟨fst s0, fun x hx => hx.2.p_length, k, fun x hx => hx.2.p_size⟩
  have hx : Vec A (PassDom k) h W (fun x => x.1.n) fun x => x.2.1.2.1 :=
    ⟨fst (snd s0), fun x hx => hx.2.x_length, k, fun x hx => hx.2.x_size⟩
  have hb : Vec A (PassDom k) h W (fun x => x.1.n) fun x => x.2.1.2.2.1 :=
    ⟨fst (snd (snd s0)), fun x hx => hx.2.b_length, k, fun x hx => hx.2.b_size⟩
  have hd : Vec A (PassDom k) h W (fun x => x.1.n) fun x => x.2.1.2.2.2 :=
    ⟨snd (snd (snd s0)), fun x hx => hx.2.d_length, k, fun x hx => hx.2.d_size⟩
  -- the time bounds
  have hnW : ∀ x, PassDom k x → x.1.n ≤ W x := fun x hx => Nat.le_mul_of_pos_right _ hx.1.ell_pos
  have hWn : ∀ x, PassDom k x → x.1.n * (h x + 1) ≤ 4 * (W x + 1) := fun x hx => by
    have := hnW x hx
    have e : x.1.n * (h x + 1) = W x + x.1.n := by simp only [h, W]; ring
    omega
  have hWm : ∀ x, PassDom k x → x.1.m * (h x + 1) ≤ 4 * (W x + 1) := fun x hx => by
    have h1 := hnW x hx
    have h2 := Nat.mul_le_mul_right (h x + 1) hx.1.m_le
    have e : 2 * x.1.n * (h x + 1) = 2 * W x + 2 * x.1.n := by simp only [h, W]; ring
    omega
  have hSn : ∀ x, PassDom k x → x.1.n + 4 * h x * x.1.n ≤ 6 * (W x + 1) := fun x hx => by
    have := hnW x hx
    have e : 4 * h x * x.1.n = 4 * W x := by simp only [h, W]; ring
    omega
  have hSm : ∀ x, PassDom k x → x.1.m + 4 * h x * x.1.n ≤ 6 * (W x + 1) := fun x hx => by
    have h1 := hnW x hx
    have h2 := hx.1.m_le
    have e : 4 * h x * x.1.n = 4 * W x := by simp only [h, W]; ring
    omega
  have hq' : ∀ x, PassDom k x → x.1.q ≤ 6 * h x := fun x hx => hx.1.q_le
  have hN : ∀ x, PassDom k x → x.1.n ≤ 2 ^ h x := fun x hx => hx.1.n_le
  -- the vectors of the pass
  have mkA : ∀ {u : Ctx × St × ℕ → List ℤ}, Vec A (PassDom k) h W (fun x => x.1.m) u →
      Vec A (PassDom k) h W (fun x => x.1.n) fun x => x.1.aVec (u x) := fun hu => by
    have hr := Vec.scat hell hn heB hu (fun x hx => hx.1.eB) hN 6 hSn
    exact Vec.zip6 isOp_A hell hq hq' hn 4 hWn hr hr hr hr hr hr fun _ _ _ _ => trivial
  have mkQ : ∀ {u w : Ctx × St × ℕ → List ℤ}, Vec A (PassDom k) h W (fun x => x.1.n) u →
      Vec A (PassDom k) h W (fun x => x.1.n) w →
      Vec A (PassDom k) h W (fun x => x.1.m) fun x => x.1.qVec (u x) (w x) := fun hu hw =>
    Vec.scat hell hm heAT (Vec.zip6 isOp_Sub hell hq hq' hn 4 hWn hu hw hw hw hw hw
      fun _ _ _ _ => trivial) (fun x hx => hx.1.eAT) hN 6 hSm
  have vS : Vec A (PassDom k) h W (fun x => x.1.m) fun x => x.1.sqVec x.2.1.2.1 :=
    Vec.scat hell hm heBT (Vec.zip6 isOp_Sq hell hq hq' hn 4 hWn hx hx hx hx hx hx
      fun _ _ _ _ => trivial) (fun x hx => hx.1.eBT) hN 6 hSm
  have vRho : Vec A (PassDom k) h W (fun x => x.1.m)
      fun x => x.1.rhoVec x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 := by
    have hr := mkQ hx hb
    exact Vec.zip6 isOp_Rho hell hq hq' hm 4 hWm hp vS hr hr hr hr fun _ _ _ _ => trivial
  have vV : Vec A (PassDom k) h W (fun x => x.1.n)
      fun x => x.1.vVec x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 := by
    have hr := Vec.scat hell hn heA vRho (fun x hx => hx.1.eA) hN 6 hSn
    exact Vec.zip6 isOp_V hell hq hq' hn 4 hWn hr hr hr hr hr hr fun _ _ _ _ => trivial
  have vA := mkA hp
  have vY : Vec A (PassDom k) h W (fun x => x.1.n)
      fun x => x.1.yVec x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 :=
    Vec.zip6 isOp_Y hell hq hq' hn 4 hWn hx vA vV hd hlo hhi fun x hx i hi => hx.2.a_pos i hi
  have vP : Vec A (PassDom k) h W (fun x => x.1.m)
      fun x => x.1.pVec x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 := by
    have hr := mkQ vY hb
    exact Vec.zip6 isOp_P hell hq hq' hm 4 hWm hp hr hr hr hr hr fun _ _ _ _ => trivial
  have vX : Vec A (PassDom k) h W (fun x => x.1.n)
      fun x => x.1.xVec x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 := by
    have hr := mkA vP
    exact Vec.zip6 isOp_X hell hq hq' hn 4 hWn vA vY hr hr hr hr fun x hx i hi => hx.2.a_pos' i hi
  have vD : Vec A (PassDom k) h W (fun x => x.1.n)
      fun x => x.1.dVec x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 :=
    Vec.zip6 isOp_D hell hq hq' hn 4 hWn hd vV vV vV vV vV fun _ _ _ _ => trivial
  have vB : Vec A (PassDom k) h W (fun x => x.1.n)
      fun x => x.1.barVec x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 :=
    Vec.zip6 isOp_Bar hell hq hq' hn 4 hWn hb vY vD vD vD vD fun _ _ _ _ => trivial
  exact pair vP.1 (pair vX.1 (pair vB.1 vD.1))

end PassProgram

end BoxProgram

end MinCostFlowRandomizedNearLinear
