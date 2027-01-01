module

public import MinCostFlowRandomizedNearLinear.Program.Section7.Entries
public import MinCostFlowRandomizedNearLinear.Program.Section7.Pass

/-!
# The start of Algorithm 5 and the loop over the passes

From the stored input we compute the lists of the nonzero entries of `A`, `Aᵀ`, `B` and `Bᵀ` and the first
state. Then we run all passes.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace BoxProgram

open Cslib.WordRAM

/-- The input `(ℓ, q, rows, cols, lo, hi, c)`. -/
abbrev Raw : Type := ℕ × ℕ × SparseRows × ℕ × List ℤ × List ℤ × List ℤ

/-- How the input is stored. -/
abbrev rawL : Layout Raw := Layout.nat.prod (Layout.nat.prod (SparseRows.layout.prod (Layout.nat.prod
    (Layout.int.list.prod (Layout.int.list.prod Layout.int.list)))))

/-- What the program needs of its input. -/
structure RawDom (x : Raw) : Prop where
  ell_pos : 1 ≤ x.1
  q_le : x.2.1 ≤ 6 * x.1
  n_pos : 1 ≤ x.2.2.1.length
  n_le : x.2.2.1.length ≤ 2 ^ x.1
  cols_le : x.2.2.2.1 ≤ x.2.2.1.length
  rows : x.2.2.1.IsValid x.2.2.1.length x.2.2.2.1 (2 * x.1) (64 * x.1)
  lo_length : x.2.2.2.2.1.length = x.2.2.1.length
  hi_length : x.2.2.2.2.2.1.length = x.2.2.1.length
  c_length : x.2.2.2.2.2.2.length = x.2.2.1.length
  lo_size : ∀ z ∈ x.2.2.2.2.1, Nat.size z.natAbs ≤ 500 * (x.1 + 1)
  hi_size : ∀ z ∈ x.2.2.2.2.2.1, Nat.size z.natAbs ≤ 500 * (x.1 + 1)
  c_size : ∀ z ∈ x.2.2.2.2.2.2, Nat.size z.natAbs ≤ 500 * (x.1 + 1)

/-- The context of an input. -/
def ctx (x : Raw) : Ctx where
  ell := x.1
  q := x.2.1
  n := x.2.2.1.length
  m := 2 * x.2.2.2.1
  eA := dblE x.2.2.2.1 (baseE x.2.2.1)
  eAT := swapE (dblE x.2.2.2.1 (baseE x.2.2.1))
  eB := absE (dblE x.2.2.2.1 (baseE x.2.2.1))
  eBT := swapE (absE (dblE x.2.2.2.1 (baseE x.2.2.1)))
  lo := x.2.2.2.2.1
  hi := x.2.2.2.2.2.1

/-- `d = θ 2^(-8 ℓ) c` in the unit of `d`. -/
def opStart (y : Row) : ℤ := y.2.1 * 2 ^ (248 * y.1.1 + 1)

/-- Line 1 of Algorithm 5. -/
def start (x : Raw) : St :=
  let c := x.2.2.2.2.2.2
  ((List.range (2 * x.2.2.2.1)).map fun _ => 2 ^ (64 * x.1),
    (List.range x.2.2.1.length).map fun _ => 0, (List.range x.2.2.1.length).map fun _ => 0,
    zip6 opStart (x.1, x.2.1) x.2.2.1.length c c c c c c)

/-- The number of passes. -/
def rounds (x : Raw) : ℕ := 64 * x.1 * 2 ^ x.2.1

/-- The output of the program. -/
def result (x : Raw) : List ℤ := ((pass (ctx x))^[rounds x] (start x)).2.2.1

/-! ### The entries -/

theorem length_baseE_le {rows : SparseRows} {L : ℕ} (h : ∀ row ∈ rows, row.length ≤ L) :
    (baseE rows).length ≤ rows.length * L := by
  rw [baseE, List.length_flatten, List.map_map]
  refine (List.sum_le_length_nsmul _ L ?_).trans (by simp)
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  have hi := List.mem_range.1 hi
  simp only [Function.comp_apply, List.length_map]
  rw [List.getD_eq_getElem _ _ hi]
  exact h _ (List.getElem_mem _)

variable {x : Raw}

theorem mem_base (hx : RawDom x) {a : Ent} (h : a ∈ baseE x.2.2.1) :
    a.1 < x.2.2.1.length ∧ a.2.1 < x.2.2.2.1 ∧ a.2.2.2 ≤ 64 * x.1 := by
  obtain ⟨h1, row, h2, h3⟩ := mem_baseE h
  exact ⟨h1, hx.rows.col_lt row h2 _ h3, hx.rows.exp_le row h2 _ h3⟩

theorem mem_dblE (hx : RawDom x) {a : Ent} (h : a ∈ dblE x.2.2.2.1 (baseE x.2.2.1)) :
    a.1 < x.2.2.1.length ∧ a.2.1 < 2 * x.2.2.2.1 ∧ a.2.2.2 ≤ 64 * x.1 := by
  rcases List.mem_append.1 h with h | h
  · have := mem_base hx h
    exact ⟨this.1, by omega, this.2.2⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    have := mem_base hx hb
    exact ⟨this.1, by change x.2.2.2.1 + b.2.1 < _; omega, this.2.2⟩

theorem length_dblE_le (hx : RawDom x) :
    (dblE x.2.2.2.1 (baseE x.2.2.1)).length ≤ 4 * x.1 * x.2.2.1.length := by
  have h := length_baseE_le hx.rows.row_length
  have e : 4 * x.1 * x.2.2.1.length = x.2.2.1.length * (2 * x.1) + x.2.2.1.length * (2 * x.1) := by
    ring
  rw [dblE, List.length_append, List.length_map]
  omega

theorem goodCtx (hx : RawDom x) : GoodCtx 500 (ctx x) := by
  have hl := length_dblE_le hx
  have hA : GoodEnts x.1 x.2.2.1.length x.2.2.1.length (2 * x.2.2.2.1)
      (dblE x.2.2.2.1 (baseE x.2.2.1)) :=
    ⟨fun a ha => ⟨(mem_dblE hx ha).1, (mem_dblE hx ha).2.1⟩, fun a ha => (mem_dblE hx ha).2.2, hl⟩
  have hswap : ∀ {n t s : ℕ} {l : List Ent}, GoodEnts x.1 n t s l → GoodEnts x.1 n s t (swapE l) :=
    fun h => ⟨fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact (h.lt b hb).symm, fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact h.exp_le b hb, by simpa [swapE] using h.length_le⟩
  have habs : ∀ {n t s : ℕ} {l : List Ent}, GoodEnts x.1 n t s l → GoodEnts x.1 n t s (absE l) :=
    fun h => ⟨fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact h.lt b hb, fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact h.exp_le b hb, by simpa [absE] using h.length_le⟩
  exact ⟨hx.ell_pos, hx.q_le, hx.n_le, Nat.mul_le_mul_left 2 hx.cols_le, hA, hswap hA, habs hA,
    hswap (habs hA), hx.lo_length, hx.hi_length, hx.lo_size, hx.hi_size⟩

/-! ### Programs on lists of entries -/

section Lists

variable {X Y Z Γ : Type*} {A : Layout X} {dom : X → Prop} {h W : X → ℕ}

/-- A function of constant time on every entry of a list, with a fixed input `g x`. -/
theorem mapList {G : Layout Γ} {B : Layout Y} {C : Layout Z} {g : X → Γ} {l : X → List Y}
    {f : Γ × Y → Z} {dom' : Γ × Y → Prop} {h' : Γ → ℕ}
    (hf : Computes (G.prod B) C f dom' (fun y => h' y.1) fun _ => 0) (hg : Computes A G g dom h W)
    (hl : Computes A B.list l dom h W) (hd : ∀ x, dom x → ∀ y ∈ l x, dom' (g x, y))
    (k : ℕ) (hh : ∀ x, dom x → h' (g x) ≤ k * (h x + 1))
    (hW : ∀ x, dom x → (l x).length ≤ k * (W x + 1)) :
    Computes A C.list (fun x => (l x).map fun y => f (g x, y)) dom h W :=
  comp (hf.map (fun y => h' y.1) fun _ _ _ _ => le_rfl) (pair hg hl) k hd hh fun x hx => by
    simpa using hW x hx

theorem boolConst (b : Bool) : Computes A .bool (fun _ => b) dom h W :=
  mono (Computes.const b (fun _ => b.toNat) (fun _ => rfl) dom h) (fun _ h => h) 0
    fun _ _ => by omega

theorem append {B : Layout Y} {l l' : X → List Y} (hl : Computes A B.list l dom h W)
    (hl' : Computes A B.list l' dom h W) (k : ℕ)
    (hW : ∀ x, dom x → (l x).length + (l' x).length ≤ k * (W x + 1)) :
    Computes A B.list (fun x => l x ++ l' x) dom h W :=
  comp (Computes.append B fun _ => 0) (pair hl hl') k (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) hW

end Lists

section Start

/-- `ℓ`. -/
abbrev sz (x : Raw) : ℕ := x.1

/-- The time of the start. -/
abbrev tm (x : Raw) : ℕ := x.2.2.1.length * x.1

theorem n_le_tm (hx : RawDom x) : x.2.2.1.length ≤ tm x := Nat.le_mul_of_pos_right _ hx.ell_pos

theorem computes_n : Computes rawL .nat (fun x => x.2.2.1.length) RawDom sz tm :=
  comp (Computes.length _ fun _ => 0) (fst (snd (snd (ident rawL RawDom sz tm)))) 0
    (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

/-- Row `i`, with the number `i` at every entry. -/
theorem computes_row : Computes (SparseRows.layout.prod .nat) entL.list
    (fun y : SparseRows × ℕ => (y.1.getD y.2 []).map fun a => (y.2, a)) (fun y => y.2 < y.1.length)
    (fun _ => 0) (fun y => (y.1.getD y.2 []).length) := by
  have h0 := ident (SparseRows.layout.prod .nat) (fun y : SparseRows × ℕ => y.2 < y.1.length)
    (fun _ => 0) (fun y => (y.1.getD y.2 []).length)
  have hr : Computes (SparseRows.layout.prod .nat)
      (Layout.nat.prod (Layout.bool.prod .nat)).list (fun y : SparseRows × ℕ => y.1.getD y.2 [])
      (fun y => y.2 < y.1.length) (fun _ => 0) (fun y => (y.1.getD y.2 []).length) :=
    comp (Computes.get (Layout.nat.prod (Layout.bool.prod .nat)).list [] fun _ => 0) h0 0
      (fun _ h => h) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  exact mapList (G := .nat) (B := Layout.nat.prod (Layout.bool.prod .nat)) (C := entL)
    (f := fun a => a) (dom' := fun _ => True) (h' := fun _ => 0) (ident _ _ _ _) (snd h0) hr
    (fun _ _ _ _ => trivial) 1 (fun _ _ => Nat.zero_le _) fun _ _ => by omega

theorem computes_base : Computes rawL entL.list (fun x => baseE x.2.2.1) RawDom sz tm := by
  have h0 := ident rawL RawDom sz tm
  have hrows := fst (snd (snd h0))
  have hr : Computes rawL Layout.nat.list (fun x => List.range x.2.2.1.length) RawDom sz tm :=
    comp (Computes.range fun _ => 0) computes_n 1 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
      fun x hx => by have := n_le_tm hx; omega
  have hrow : ∀ x, RawDom x → ∀ i ∈ List.range x.2.2.1.length,
      (x.2.2.1.getD i []).length ≤ 2 * x.1 := fun x hx i hi => by
    rw [List.getD_eq_getElem _ _ (List.mem_range.1 hi)]
    exact hx.rows.row_length _ (List.getElem_mem _)
  have hm := comp (computes_row.map (fun _ => 0) fun _ _ _ _ => le_rfl) (pair hrows hr) 3
    (fun x hx i hi => List.mem_range.1 hi) (fun _ _ => Nat.zero_le _) fun x hx => by
      refine (List.sum_le_length_nsmul _ (2 * x.1 + 1) ?_).trans ?_
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        exact Nat.succ_le_succ (hrow x hx i hi)
      · have h1 := n_le_tm hx
        have e : x.2.2.1.length * (2 * x.1 + 1) = 2 * tm x + x.2.2.1.length := by
          simp only [tm]; ring
        simp only [List.length_map, List.length_range, smul_eq_mul, e]
        omega
  have hfl := Computes.flatten entL fun _ => 0
  refine congr (comp hfl hm 3 (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun x hx => ?_) fun _ _ => rfl
  have h1 := n_le_tm hx
  have h2 : (baseE x.2.2.1).length ≤ x.2.2.1.length * (2 * x.1) :=
    length_baseE_le hx.rows.row_length
  have e : x.2.2.1.length * (2 * x.1) = 2 * tm x := by simp only [tm]; ring
  rw [e] at h2
  simp only [List.length_map, List.length_range]
  exact (Nat.add_le_add h1 h2).trans (by omega)

theorem computes_dbl : Computes rawL entL.list (fun x => dblE x.2.2.2.1 (baseE x.2.2.1))
    RawDom sz tm := by
  have h0 := ident rawL RawDom sz tm
  have hcols := fst (snd (snd (snd h0)))
  have hb := computes_base
  have hlen : ∀ x, RawDom x → (baseE x.2.2.1).length ≤ 2 * (tm x + 1) := fun x hx => by
    have h2 : (baseE x.2.2.1).length ≤ x.2.2.1.length * (2 * x.1) :=
      length_baseE_le hx.rows.row_length
    have e : x.2.2.1.length * (2 * x.1) = 2 * tm x := by simp only [tm]; ring
    omega
  -- one entry of `-M`
  let D : (ℕ × ℕ) × Ent → Prop := fun y => y.2.2.1 < y.1.2 ∧ y.1.2 ≤ 2 ^ y.1.1
  have hf : Computes ((Layout.nat.prod .nat).prod entL) entL
      (fun y : (ℕ × ℕ) × Ent => (y.2.1, y.1.2 + y.2.2.1, !y.2.2.2.1, y.2.2.2.2)) D
      (fun y => y.1.1) fun _ => 0 := by
    have g0 := ident ((Layout.nat.prod .nat).prod entL) D (fun y => y.1.1) fun _ => 0
    have g1 := snd g0
    have g2 := snd g1
    have g3 := snd g2
    have hadd := comp computes_add (pair (snd (fst g0)) (fst g2)) 2 (fun _ _ => trivial)
      (fun y hy => by
        have h1 : Nat.size y.1.2 ≤ y.1.1 + 1 := Nat.size_le.2 (hy.2.trans_lt
          (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
        have h2 := Nat.size_le_size hy.1.le
        simp only [bits₂]
        omega) fun _ _ => Nat.zero_le _
    have hnot : Computes ((Layout.nat.prod .nat).prod entL) .bool
        (fun y : (ℕ × ℕ) × Ent => !y.2.2.2.1) D (fun y => y.1.1) fun _ => 0 :=
      congr (ite (fst g3) (boolConst false) (boolConst true)) fun y _ => by
        cases y.2.2.2.1 <;> rfl
    exact pair (fst g1) (pair hadd (pair hnot (snd g3)))
  have hneg := mapList (h' := fun y => y.1) hf (pair (fst h0) hcols) hb
    (fun x hx a ha => ⟨(mem_base hx ha).2.1, hx.cols_le.trans hx.n_le⟩) 2
    (fun x _ => by change x.1 ≤ 2 * (x.1 + 1); omega) hlen
  exact append hb hneg 4 fun x hx => by
    have := hlen x hx
    rw [List.length_map]
    omega

theorem dbl_time (hx : RawDom x) :
    (dblE x.2.2.2.1 (baseE x.2.2.1)).length ≤ 4 * (tm x + 1) := by
  have h := length_dblE_le hx
  have e : 4 * x.1 * x.2.2.1.length = 4 * tm x := by simp only [tm]; ring
  omega

theorem computes_swap {l : Raw → List Ent} (hl : Computes rawL entL.list l RawDom sz tm)
    (hW : ∀ x, RawDom x → (l x).length ≤ 4 * (tm x + 1)) :
    Computes rawL entL.list (fun x => swapE (l x)) RawDom sz tm := by
  have g0 := ident (Layout.nat.prod entL) (fun _ => True) (fun _ => 0) fun _ => 0
  have g1 := snd g0
  exact mapList (h' := fun _ => 0) (pair (fst (snd g1)) (pair (fst g1) (snd (snd g1))))
    (fst (ident rawL RawDom sz tm)) hl (fun _ _ _ _ => trivial) 4 (fun _ _ => Nat.zero_le _) hW

theorem computes_abs {l : Raw → List Ent} (hl : Computes rawL entL.list l RawDom sz tm)
    (hW : ∀ x, RawDom x → (l x).length ≤ 4 * (tm x + 1)) :
    Computes rawL entL.list (fun x => absE (l x)) RawDom sz tm := by
  have g0 := ident (Layout.nat.prod entL) (fun _ => True) (fun _ => 0) fun _ => 0
  have g1 := snd g0
  exact mapList (h' := fun _ => 0)
    (pair (fst g1) (pair (fst (snd g1)) (pair (boolConst false) (snd (snd (snd g1))))))
    (fst (ident rawL RawDom sz tm)) hl (fun _ _ _ _ => trivial) 4 (fun _ _ => Nat.zero_le _) hW

theorem computes_m : Computes rawL .nat (fun x => 2 * x.2.2.2.1) RawDom sz tm := by
  have hcols := fst (snd (snd (snd (ident rawL RawDom sz tm))))
  refine congr (comp (F := fun x : Raw => (x.2.2.2.1, x.2.2.2.1)) computes_add (pair hcols hcols) 2
    (fun _ _ => trivial) (fun x hx => ?_) fun _ _ => Nat.zero_le _) fun x _ => two_mul _
  have h1 : Nat.size x.2.2.2.1 ≤ x.1 + 1 := Nat.size_le.2 ((hx.cols_le.trans hx.n_le).trans_lt
    (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  change Nat.size x.2.2.2.1 + Nat.size x.2.2.2.1 ≤ 2 * (x.1 + 1)
  omega

/-- The context is computed in `O(n ℓ)` steps. -/
theorem computes_ctx : Computes rawL Ctx.layout ctx RawDom sz tm := by
  have h0 := ident rawL RawDom sz tm
  have hA := computes_dbl
  have hB := computes_abs hA fun x hx => dbl_time hx
  have hAT := computes_swap hA fun x hx => dbl_time hx
  have hBT := computes_swap hB fun x hx => by simpa [absE] using dbl_time hx
  have h5 := snd (snd (snd (snd h0)))
  exact tocomap Ctx.tuple (pair (pair (fst h0) (pair (fst (snd h0)) (pair computes_n computes_m)))
    (pair (pair hA (pair hAT (pair hB hBT))) (pair (fst h5) (fst (snd h5)))))

theorem isOp_start : IsOp NoCond opStart := fun k => by
  obtain ⟨hl, hq, h1, -⟩ := row_leaves k NoCond
  exact h1.shift ((hl.cmul 248).add (Amt.const 1))

/-- The first state is computed in `O(n ℓ)` steps. -/
theorem computes_start : Computes rawL stL start RawDom sz tm := by
  have h0 := ident rawL RawDom sz tm
  have hell := fst h0
  have hW : ∀ x, RawDom x → x.2.2.1.length * (sz x + 1) ≤ 4 * (tm x + 1) := fun x hx => by
    have h1 := n_le_tm hx
    have e : x.2.2.1.length * (sz x + 1) = tm x + x.2.2.1.length := by simp only [sz, tm]; ring
    omega
  have hWm : ∀ x, RawDom x → 2 * x.2.2.2.1 * (sz x + 1) ≤ 8 * (tm x + 1) := fun x hx => by
    have h1 := hW x hx
    have h2 := Nat.mul_le_mul_right (sz x + 1) hx.cols_le
    rw [Nat.mul_assoc]
    omega
  have hc : Vec rawL RawDom sz tm (fun x => x.2.2.1.length) fun x => x.2.2.2.2.2.2 :=
    ⟨snd (snd (snd (snd (snd (snd h0))))), fun x hx => hx.c_length, 500, fun x hx => hx.c_size⟩
  have hd := Vec.zip6 isOp_start hell (fst (snd h0)) (fun x hx => hx.q_le) computes_n 4 hW
    hc hc hc hc hc hc fun _ _ _ _ => trivial
  have hz := Vec.tab (h' := fun l => l) (b := fun _ => 0) hell computes_n Num.zero
    (fun _ _ => rfl) 4 hW
  have hp : Vec rawL RawDom sz tm (fun x => 2 * x.2.2.2.1)
      fun x => (List.range (2 * x.2.2.2.1)).map fun _ => 2 ^ (64 * x.1) :=
    Vec.tab (h' := fun l => l) (b := fun y => 2 ^ (64 * y.1)) hell computes_m
      (Num.pow (Amt.cmul 64 ⟨fst (ident _ _ _ _), 1, fun y _ => by
        change y.1 ≤ 1 * (y.1 + 1); omega⟩)) (fun _ _ => rfl) 8 hWm
  exact pair hp.1 (pair hz.1 (pair hz.1 hd.1))

end Start

/-! ### The loop -/

theorem foldDom_pass (c : Ctx) (dom : Ctx × St × ℕ → Prop) (s₀ : St) (T : ℕ)
    (h : ∀ t < T, ∀ i, dom (c, (pass c)^[t] s₀, i)) : ∀ (l : List ℕ) (t : ℕ), t + l.length ≤ T →
      FoldDom (fun x : Ctx × St × ℕ => pass x.1 x.2.1) dom c ((pass c)^[t] s₀) l
  | [], _, _ => trivial
  | i :: l, t, ht => by
    rw [List.length_cons] at ht
    refine ⟨h t (by omega) i, ?_⟩
    have := foldDom_pass c dom s₀ T h l (t + 1) (by omega)
    rwa [Function.iterate_succ_apply'] at this

theorem foldCost_pass (c : Ctx) (N : ℕ) : ∀ (l : List ℕ) (s : St),
    foldCost (fun x : Ctx × St × ℕ => pass x.1 x.2.1) (fun x => x.1.n * x.1.ell) c s l =
      l.length * (c.n * c.ell + 1)
  | [], _ => by simp [foldCost]
  | i :: l, s => by
    rw [foldCost, foldCost_pass c N l, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

/-- The time of all passes. -/
abbrev total (x : Raw) : ℕ := x.2.2.1.length * x.1 ^ 2 * 2 ^ x.2.1

theorem tm_le_total (hx : RawDom x) : tm x ≤ total x := by
  have h1 : 1 ≤ x.1 * 2 ^ x.2.1 := Nat.mul_pos hx.ell_pos (Nat.two_pow_pos _)
  have e : total x = tm x * (x.1 * 2 ^ x.2.1) := by simp only [total, tm]; ring
  rw [e]
  exact Nat.le_mul_of_pos_right _ h1

/-- **The whole program.** It computes `result`, if all states have `O(ℓ)` bits. -/
theorem computes_result {dom : Raw → Prop} (hd : ∀ x, dom x → RawDom x)
    (hst : ∀ x, dom x → ∀ t < rounds x, GoodSt 500 (ctx x) ((pass (ctx x))^[t] (start x))) :
    Computes rawL Layout.int.list result dom sz total := by
  have hc : Computes rawL Ctx.layout ctx dom sz total :=
    mono computes_ctx hd 1 fun x hx => by have := tm_le_total (hd x hx); omega
  have hs : Computes rawL stL start dom sz total :=
    mono computes_start hd 1 fun x hx => by have := tm_le_total (hd x hx); omega
  have h0 := ident rawL dom sz total
  have hT : ∀ x, dom x → rounds x ≤ 64 * (total x + 1) := fun x hx => by
    have h1 : 1 ≤ x.2.2.1.length * x.1 := Nat.mul_pos (hd x hx).n_pos (hd x hx).ell_pos
    have h2 := Nat.le_mul_of_pos_right (64 * x.1 * 2 ^ x.2.1) h1
    have e : 64 * x.1 * 2 ^ x.2.1 * (x.2.2.1.length * x.1) = 64 * total x := by
      simp only [total]; ring
    unfold rounds
    omega
  have hell : Amt rawL dom sz total fun x => x.1 :=
    ⟨fst h0, 1, fun x _ => by change x.1 ≤ 1 * (x.1 + 1); omega⟩
  have hr : Computes rawL .nat rounds dom sz total :=
    comp (F := fun x : Raw => (64 * x.1, x.2.1)) computes_shiftLeft (pair (hell.cmul 64).1 (fst (snd h0))) 70 (fun _ _ => trivial)
      (fun x hx => by
        have h1 := size_le_self (64 * x.1)
        have h2 := (hd x hx).q_le
        change Nat.size (64 * x.1) + x.2.1 ≤ 70 * (x.1 + 1)
        omega) fun _ _ => Nat.zero_le _
  have hrange : Computes rawL Layout.nat.list (fun x => List.range (rounds x)) dom sz total :=
    comp (Computes.range fun _ => 0) hr 64 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) hT
  have hf := comp (Computes.foldl (size := fun c : Ctx => c.ell) (computes_pass 500))
    (pair hc (pair hs hrange)) 128
    (fun x hx => by
      have := foldDom_pass (ctx x) (PassDom 500) (start x) (rounds x)
        (fun t ht _ => ⟨goodCtx (hd x hx), hst x hx t ht⟩) (List.range (rounds x)) 0 (by simp)
      exact this)
    (fun x _ => by change x.1 ≤ 128 * (x.1 + 1); omega)
    (fun x hx => by
      simp only [foldCost_pass _ 0, List.length_range]
      have h1 : 1 ≤ x.2.2.1.length * x.1 := Nat.mul_pos (hd x hx).n_pos (hd x hx).ell_pos
      change rounds x * (x.2.2.1.length * x.1 + 1) ≤ 128 * (total x + 1)
      have h2 : rounds x * (x.2.2.1.length * x.1 + 1) ≤
          rounds x * (2 * (x.2.2.1.length * x.1)) := Nat.mul_le_mul_left _ (by omega)
      have e : rounds x * (2 * (x.2.2.1.length * x.1)) = 128 * total x := by
        simp only [rounds, total]; ring
      omega)
  refine congr (fst (snd (snd hf))) fun x _ => ?_
  simp only [result, List.foldl_const, List.length_range]

end BoxProgram

end MinCostFlowRandomizedNearLinear
