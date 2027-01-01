module

public import MinCostFlowRandomizedNearLinear.Program.Section7
public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Greedy
public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Sums
public import MinCostFlowRandomizedNearLinear.Paper.Section8Defs

/-!
# The program for one split, as functions (for Lemma 8.7)

`Raw` is the stored input of a split. Every table that the program makes is a function of it. The nodes of
the network have numbers: the vertex `v` has the number `v`, and the other nodes have numbers from `n` to
`2 n - 1`. The rows of the box problem have the numbers `0, …, m + 4 n - 1`: first the edges, then one link
for every node number, then the left spokes, and then the right spokes. All amounts are integers in units
of `2^(-64 κ)`, and all capacities are multiplied by `R`, as in the paper.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

/-- The stored input. -/
structure Raw where
  /-- The parameter `κ`. -/
  κ : ℕ
  /-- The number of rounds. -/
  rounds : ℕ
  /-- The number of vertices. -/
  n : ℕ
  /-- The edges. -/
  edges : List (ℕ × ℕ)
  /-- The weights. -/
  w : List ℕ
  /-- The partitions. -/
  parts : List (List ℕ)
  /-- The candidates. -/
  cand : List ℕ
  /-- The factor `τ`. -/
  τ : ℕ
  /-- The left weights. -/
  νL : List ℕ
  /-- The right weights. -/
  νR : List ℕ

namespace Raw

/-- How the input is stored. -/
def layout : Layout Raw :=
  ((Layout.nat.prod (Layout.nat.prod ((Layout.nat.prod (Layout.nat.prod .nat).list).prod Layout.nat.list))).prod
    (Layout.nat.list.list.prod (Layout.nat.list.prod (Layout.nat.prod
      (Layout.nat.list.prod Layout.nat.list))))).comap fun X =>
    ((X.κ, X.rounds, (X.n, X.edges), X.w), X.parts, X.cand, X.τ, X.νL, X.νR)

variable (X : Raw)

/-- The number of edges. -/
def m : ℕ := X.edges.length

/-- The tail of an edge. -/
def src (e : ℕ) : ℕ := (X.edges.getD e (0, 0)).1

/-- The head of an edge. -/
def tgt (e : ℕ) : ℕ := (X.edges.getD e (0, 0)).2

/-- The candidate of a vertex. -/
def cnd (v : ℕ) : ℕ := X.cand.getD v 0

/-- The block of a vertex in the partition `𝒫_{a+1}`. -/
def prt (a v : ℕ) : ℕ := (X.parts.getD a []).getD v 0

/-- The left weight. -/
def nuL (v : ℕ) : ℕ := X.νL.getD v 0

/-- The right weight. -/
def nuR (v : ℕ) : ℕ := X.νR.getD v 0

/-! ### The nodes above every vertex -/

/-- A pair of a class and a block as one number. -/
def key (c p : List ℕ) (v : ℕ) : ℕ := c.getD v 0 * 2 ^ X.κ + p.getD v 0

/-- The least vertex with the same class and the same block. -/
def refine (c p : List ℕ) (v : ℕ) : ℕ :=
  ((List.range X.n).filter fun u => decide (X.key c p u = X.key c p v)).getD 0 0

/-- The tables of the least vertices of the nodes, for the levels of the partitions in the list. Every table
is made from the one above it. -/
def leadsOf : List (List ℕ) → List (List ℕ)
  | [] => []
  | p :: ps => tab X.n (X.refine ((leadsOf ps).headD X.cand) p) :: leadsOf ps

/-- The least vertex of the node at level `a + 1` that contains `v`. -/
def lead (a v : ℕ) : ℕ := ((X.leadsOf X.parts).getD a []).getD v 0

/-- The least vertices of the nodes at level `a + 1` that are in the node of `v` at level `a + 2`. -/
def heads (a v : ℕ) : List ℕ :=
  ((List.range X.n).filter fun u => decide (X.lead a u = u)).filter fun u =>
    decide (X.lead (a + 1) u = X.lead (a + 1) v)

/-- The number of the node of `v` at level `a + 2` if it is not already a node at level `a + 1`, and `0`
otherwise. The number is `n` plus the least vertex of the second child. -/
def newId (a v : ℕ) : ℕ := if 1 < (X.heads a v).length then X.n + (X.heads a v).getD 1 0 else 0

/-- The numbers of all nodes that contain `v`, from the smallest node to the top. -/
def path (v : ℕ) : List ℕ :=
  v :: (tab (X.parts.length - 1) fun a => X.newId a v).filter fun x => decide (0 < x)

/-- The top of a vertex. -/
def top (v : ℕ) : ℕ := (X.path v).getD ((X.path v).length - 1) 0

/-- The nodes above `v` with their parents. -/
def links (v : ℕ) : List (ℕ × ℕ) :=
  tab ((X.path v).length - 1) fun t => ((X.path v).getD t 0, (X.path v).getD (t + 1) 0)

/-- The parents of a node, once for every vertex below it. -/
def parents (c : ℕ) : List ℕ :=
  (((tab X.n X.links).flatten).filter fun a => decide (a.1 = c)).map Prod.snd

/-- The parent of a node, and the node itself if it has no parent. -/
def par (c : ℕ) : ℕ := (X.parents c).getD 0 c

/-! ### The rows -/

/-- The number of rows. -/
def D : ℕ := X.m + 4 * X.n

/-- The entries of the numbers in `l` that are not in `l'`. -/
def diff (l l' : List ℕ) (neg : Bool) : List (ℕ × Bool) :=
  (l.filter fun c => decide ((l'.filter fun c' => decide (c' = c)).length = 0)).map fun c => (c, neg)

/-- The nonzero entries of the incidence matrix, summed over the tests. -/
def row (r : ℕ) : List (ℕ × Bool) :=
  if r < X.m then
    diff (X.path (X.src r)) (X.path (X.tgt r)) false ++ diff (X.path (X.tgt r)) (X.path (X.src r)) true
  else if r < X.m + 2 * X.n then [(r - X.m, false)]
  else if r < X.m + 3 * X.n then (X.path (r - (X.m + 2 * X.n))).map fun c => (c, true)
  else (X.path (r - (X.m + 3 * X.n))).map fun c => (c, true)

/-- The entries without signs. -/
def absRow (r : ℕ) : List (ℕ × Bool) := (X.row r).map fun a => (a.1, false)

/-- The weight of an edge inside a candidate, and `0` for the other edges. -/
def cw (e : ℕ) : ℕ := if X.cnd (X.src e) = X.cnd (X.tgt e) then X.w.getD e 0 else 0

/-- What a row contributes to the numbers `L(C)`. -/
def val (r : ℕ) : ℕ :=
  if r < X.m then X.τ * X.cw r
  else if r < X.m + 2 * X.n then 0
  else if r < X.m + 3 * X.n then X.nuL (r - (X.m + 2 * X.n))
  else X.nuR (r - (X.m + 3 * X.n))

/-- The number `L(C)`. -/
def L (c : ℕ) : ℕ := (csum X.D X.absRow (fun r => (X.val r : ℤ)) c).natAbs

/-- The number `Q₀`. -/
def Q : ℕ := 2 ^ 32 * (X.κ * (X.κ * X.κ)) * X.rounds

/-- The capacities, multiplied by `R = 2 Q₀`. -/
def u (r : ℕ) : ℕ :=
  if r < X.m then 2 * X.Q * (X.τ * X.cw r)
  else if r < X.m + 2 * X.n then (if X.par (r - X.m) = r - X.m then 0 else X.L (r - X.m))
  else if r < X.m + 3 * X.n then 2 * X.Q * X.nuL (r - (X.m + 2 * X.n))
  else 2 * X.Q * X.nuR (r - (X.m + 3 * X.n))

/-! ### The box problem -/

/-- The exponent of `a_e`, the least power of two that is at least `2 u_e`. -/
def lga (r : ℕ) : ℕ := Nat.size (2 * X.u r - 1)

/-- The number `a_e`. -/
def aa (r : ℕ) : ℕ := if X.u r = 0 then 0 else 2 ^ X.lga r

/-- The exponent of the normalizer of a test. -/
def lgV (c : ℕ) : ℕ := 16 + Nat.size ((csum X.D X.absRow (fun r => (X.aa r : ℤ)) c).natAbs - 1)

/-- A row of the test matrix. -/
def mrow (r : ℕ) : List (ℕ × Bool × ℕ) :=
  if X.u r = 0 then [] else (X.row r).map fun a => (a.1, a.2, X.lgV a.1 - X.lga r)

/-- The upper end `u_e / a_e` of an interval. -/
def hi (r : ℕ) : ℤ := ((X.u r * 2 ^ (64 * X.κ - X.lga r) : ℕ) : ℤ)

/-- The costs: `a_e` on the right spokes. -/
def cost (r : ℕ) : ℤ := ((if r < X.m + 3 * X.n then 0 else X.aa r * 2 ^ (64 * X.κ) : ℕ) : ℤ)

/-- The box problem. -/
def box : BoxInput where
  ell := X.κ
  q := Nat.size (2 ^ 59 * X.κ * X.Q) - 1
  rows := tab X.D X.mrow
  cols := 2 * X.n
  lo := tab X.D fun r => -X.hi r
  hi := tab X.D X.hi
  c := tab X.D X.cost

variable (F : BoxInput → List ℤ)

/-- The rough flow. -/
def G (r : ℕ) : ℤ := (X.aa r : ℤ) * (F X.box).getD r 0

/-- The excess of a test. -/
def ex (c : ℕ) : ℤ := csum X.D X.row (X.G F) c

/-! ### The low nodes -/

/-- The amount `g` can grow by `1/8` within the capacity `u`. -/
def isOpen (g : ℤ) (u : ℕ) : Bool :=
  !decide (((u * 2 ^ (64 * X.κ) : ℕ) : ℤ) < g + ((2 ^ (64 * X.κ - 3) : ℕ) : ℤ))

/-- The two ends of an edge or a link. -/
def ends (r : ℕ) : ℕ × ℕ := if r < X.m then (X.src r, X.tgt r) else (r - X.m, X.par (r - X.m))

/-- The open directions of an edge or a link. -/
def arcs (r : ℕ) : List (ℕ × ℕ) :=
  (if X.isOpen (X.G F r) (X.u r) then [X.ends r] else []) ++
    if X.isOpen (-X.G F r) (X.u r) then [((X.ends r).2, (X.ends r).1)] else []

/-- The ends of the open arcs at a node. -/
def adj (c : ℕ) : List ℕ :=
  (((tab (X.m + 2 * X.n) (X.arcs F)).flatten).filter fun a => decide (a.1 = c)).map Prod.snd

/-- The vertices with an open left spoke. -/
def starts : List ℕ :=
  (List.range X.n).filter fun v => X.isOpen (X.G F (X.m + 2 * X.n + v)) (X.u (X.m + 2 * X.n + v))

/-- The low nodes. -/
def low (c : ℕ) : Bool := search (2 * X.n) (X.adj F) (X.starts F) c

/-! ### The repair -/

/-- The two ends of an edge between different tops. -/
def drow (e : ℕ) : List (ℕ × Bool) :=
  if X.top (X.src e) = X.top (X.tgt e) then [] else [(X.src e, false), (X.tgt e, false)]

/-- The number `d_T(v)`. -/
def dT (v : ℕ) : ℕ := (csum X.m X.drow (fun e => (X.cw e : ℤ)) v).natAbs

/-- The bound `(τ d_T(v) + ν_v) / 128`. -/
def bb (v : ℕ) : ℕ := (X.τ * X.dT v + (X.nuL v + X.nuR v)) * 2 ^ (64 * X.κ - 7)

/-- What a vertex sends to the hub. -/
def t (v : ℕ) : ℤ := greedy X.n X.top X.bb (fun c => -X.ex F c) v

/-- What the vertices of a node send. -/
def ts (c : ℕ) : ℤ := csum X.n (fun v => (X.path v).map fun c => (c, false)) (X.t F) c

/-- The amount on a link after the repair. -/
def linkAmount (c : ℕ) : ℤ := X.G F (X.m + c) - (X.ex F c + X.ts F c)

/-- The amount on a left spoke after the repair. -/
def leftAmount (v : ℕ) : ℤ := X.G F (X.m + 2 * X.n + v) - if X.nuL v < X.nuR v then 0 else X.t F v

/-- The amount on a right spoke after the repair. -/
def rightAmount (v : ℕ) : ℤ := (if X.nuL v < X.nuR v then X.t F v else 0) - X.G F (X.m + 3 * X.n + v)

/-- The links of the output. -/
def outLinks : List (ℕ × ℕ × ℤ) :=
  (List.range (2 * X.n)).filterMap fun c =>
    if X.par c = c then none else some (c, X.par c, X.linkAmount F c)

/-- The output: edges, links, left spokes, right spokes, low nodes. -/
def output : List ℤ × List (ℕ × ℕ × ℤ) × List ℤ × List ℤ × List Bool :=
  (tab X.m (X.G F), X.outLinks F, tab X.n (X.leftAmount F), tab X.n (X.rightAmount F), tab (2 * X.n) (X.low F))

end Raw

/-- The stored input `X` belongs to the graph `H` and the split `S`. -/
structure Agrees (X : Raw) {n m : ℕ} (H : CutGraph (Fin n) (Fin m)) (S : SplitData (Fin n)) : Prop where
  hH : H.IsValid
  hS : S.IsValid H
  n_eq : X.n = n
  m_eq : X.m = m
  κ_eq : X.κ = H.κ
  rounds_eq : X.rounds = H.m
  src_eq : ∀ e : Fin m, (H.graph.src e : ℕ) = X.src e
  tgt_eq : ∀ e : Fin m, (H.graph.tgt e : ℕ) = X.tgt e
  w_length : X.w.length = m
  w_eq : ∀ e : Fin m, H.w e = X.w.getD e 0
  parts_length : X.parts.length = S.i
  part_length : ∀ p ∈ X.parts, p.length = n
  part_lt : ∀ p ∈ X.parts, ∀ v ∈ p, v < n
  prt_iff : ∀ a < S.i, ∀ v v' : Fin n, S.P (a + 1) v v' ↔ X.prt a v = X.prt a v'
  cand_length : X.cand.length = n
  cand_lt : ∀ v ∈ X.cand, v < n
  cnd_iff : ∀ v v' : Fin n, S.cand v v' ↔ X.cnd v = X.cnd v'
  τ_eq : X.τ = S.τ
  νL_length : X.νL.length = n
  νR_length : X.νR.length = n
  νL_eq : ∀ v : Fin n, S.νL v = X.nuL v
  νR_eq : ∀ v : Fin n, S.νR v = X.nuR v

/-- The inputs of the program. -/
def Raw.IsValid (X : Raw) : Prop :=
  ∃ (n m : ℕ) (H : CutGraph (Fin n) (Fin m)) (S : SplitData (Fin n)), Agrees X H S

end SplitProgram

end MinCostFlowRandomizedNearLinear
