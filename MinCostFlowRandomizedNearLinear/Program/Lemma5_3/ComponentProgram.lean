module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Bounds
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Components
public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.SearchProgram

/-!
# Lemma 5.3: the program that finds the components

Every part of the algorithm is a function of the whole input. A part computes the earlier parts that it
needs again. There are constantly many parts, so this costs a constant factor.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

/-- The input of Lemma 5.3: a graph and random bits. -/
abbrev In : Type := TestInput × List Bool

/-- How the input is stored. -/
abbrev inL : Layout In := TestInput.layout.prod .bits

/-- The inputs of Lemma 5.3. -/
def Dom (x : In) : Prop := x.1.IsValid ∧ x.2.length = testBits x.1.h

/-- The word size. -/
def bitsIn (x : In) : ℕ := x.1.h

/-- The size `σ`. -/
def workIn (x : In) : ℕ := x.1.G.n + x.1.G.m

/-- The time bound `σ κ^9`. -/
def timeIn (x : In) : ℕ := workIn x * kappa x.1.h ^ 9

section Facts

variable {x : In} (hx : Dom x)

include hx

theorem facts : 64 ≤ bitsIn x ∧ workIn x ≤ 2 ^ bitsIn x ∧ workIn x * kappa (bitsIn x) ^ 9 ≤ timeIn x :=
  ⟨hx.1.h_ge, hx.1.size_le, le_rfl⟩

theorem small {q K : ℕ} (i : ℕ) (hi : i ≤ 9) (h : q ≤ K * (workIn x * kappa x.1.h ^ i)) :
    q ≤ K * (timeIn x + 1) :=
  h.trans (Nat.mul_le_mul_left _ ((pow_le hx.1.h_ge hi).trans (Nat.le_succ _)))

theorem small₀ {q K : ℕ} (h : q ≤ K * workIn x) : q ≤ K * (timeIn x + 1) :=
  small hx 0 (by norm_num) (by simpa using h)

theorem kappa_pos : 1 ≤ kappa x.1.h := by
  have h1 := hx.1.h_ge
  have h2 := kappa_ge (X := x.1)
  omega

theorem small₂ {q K : ℕ} (h : q ≤ K * workIn x) : q ≤ K * (workIn x * kappa (bitsIn x) ^ 2) :=
  h.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (kappa_pos hx))))

theorem a_le (e : ℕ) : |x.1.a.getD e 0| ≤ 20 * x.1.h := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : e < x.1.a.length
  · rw [List.getElem?_eq_getElem h]
    exact hx.1.a_range _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (not_lt.mp h)]
    simp

end Facts

/-! ## The parts of the input -/

theorem getInput : Computes inL (Layout.nat.prod ((Layout.nat.prod (Layout.nat.prod .nat).list).prod
    Layout.int.list)) (fun x => (x.1.h, (x.1.G.n, ends x.1), x.1.a)) Dom bitsIn timeIn :=
  have h : Computes inL TestInput.layout (fun x => x.1) Dom bitsIn timeIn := fst self
  h

theorem getH : Computes inL .nat bitsIn Dom bitsIn timeIn := fst getInput

theorem getN : Computes inL .nat (fun x => x.1.G.n) Dom bitsIn timeIn := fst (fst (snd getInput))

theorem getEnds : Computes inL (Layout.nat.prod .nat).list (fun x => ends x.1) Dom bitsIn timeIn :=
  snd (fst (snd getInput))

theorem getA : Computes inL Layout.int.list (fun x => x.1.a) Dom bitsIn timeIn := snd (snd getInput)

theorem getKappa : Computes inL .nat (fun x => kappa x.1.h) Dom bitsIn timeIn :=
  kappaRule getH fun x hx => by
    have h1 := (facts hx).1
    have h2 := hx.1.n_pos
    refine ⟨le_trans (by norm_num) h1, ?_⟩
    have h3 : 1 ≤ workIn x := h2.trans (Nat.le_add_right _ _)
    have h4 : kappa x.1.h ^ 1 ≤ kappa x.1.h ^ 9 := Nat.pow_le_pow_right (kappa_pos hx) (by norm_num)
    rw [pow_one] at h4
    exact h4.trans (Nat.le_mul_of_pos_left _ h3)

/-! ## The components -/

theorem length_pairs (X : TestInput) :
    ((ends X).flatMap fun e => [(e.1, e.2), (e.2, e.1)]).length = 2 * X.G.m := by
  rw [length_flatMap_eq]
  simp [Nat.mul_comm]

theorem computes_nbrs : Computes inL Layout.nat.list.list (fun x => nbrs x.1) Dom bitsIn timeIn := by
  refine bucketRule (S := workIn) (l := fun x : In => (ends x.1).flatMap fun e => [(e.1, e.2), (e.2, e.1)])
    getN ?_ (fun x hx => facts hx) 2 fun x hx => small₂ hx ?_
  · refine flatMap (l := fun x : In => ends x.1)
      (f := fun y : In × ℕ × ℕ => [(y.2.1, y.2.2), (y.2.2, y.2.1)]) (t := fun _ => 0) getEnds
      (double (snd self) (pair (snd (snd self)) (fst (snd self)))) 2 (fun x hx => small₀ hx ?_)
      fun x hx => small₀ hx ?_
    · refine (sum_map_le (c := 1) fun _ _ => le_rfl).trans ?_
      rw [length_ends]
      unfold workIn
      omega
    · refine (sum_map_le (c := 2) fun _ _ => le_rfl).trans ?_
      rw [length_ends]
      unfold workIn
      omega
  · rw [length_pairs]
    unfold workIn
    omega

theorem computes_labs : Computes inL Layout.nat.list (fun x => labs x.1) Dom bitsIn timeIn := by
  have hq : ∀ x : In, x.1.G.n + (nbrs x.1).flatten.length ≤ 2 * workIn x := fun x => by
    have h1 := flatten_bucket_le x.1.G.n ((ends x.1).flatMap fun e => [(e.1, e.2), (e.2, e.1)])
    rw [length_pairs] at h1
    unfold workIn nbrs
    omega
  refine app (F := fun x : In => (x.1.G.n, nbrs x.1)) computes_labels (pair getN computes_nbrs) 42
    fun x hx => ⟨⟨length_nbrs x.1, nbrs_lt x.1⟩, ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := facts hx
    exact (bits_le h1 h2 (small₂ hx (hq x))).trans (Nat.mul_le_mul_right _ (by norm_num))
  · obtain ⟨h1, h2, -⟩ := facts hx
    exact (time_le h1 h2 (small₂ hx (hq x))).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem computes_comps : Computes inL Layout.nat.list.list (fun x => comps x.1) Dom bitsIn timeIn := by
  refine bucketRule (S := workIn) (l := fun x : In => (List.range x.1.G.n).map fun v => ((labs x.1).getD v 0, v))
    getN ?_ (fun x hx => facts hx) 2 fun x hx => small₂ hx ?_
  · refine mapCtx (B := .nat) (l := fun x : In => List.range x.1.G.n) (ctx := fun x : In => labs x.1)
      (f := fun y : (In × List ℕ) × ℕ => (y.1.2.getD y.2 0, y.2)) (t := fun _ => 0) computes_labs
      (range getN 1 fun x hx => small₀ hx ?_)
      (pair (getDSafe (snd (fst self)) (snd self) fun _ => natConst 0) (snd self)) 1 fun x hx => small₀ hx ?_
    · unfold workIn
      omega
    · refine (sum_map_le (c := 1) fun _ _ => le_rfl).trans ?_
      rw [List.length_range]
      unfold workIn
      omega
  · rw [List.length_map, List.length_range]
    unfold workIn
    omega

theorem sum_comps_le (X : TestInput) : ((comps X).map List.length).sum ≤ X.G.n := by
  have h := flatten_bucket_le X.G.n ((List.range X.G.n).map fun v => ((labs X).getD v 0, v))
  rw [List.length_flatten, List.length_map, List.length_range] at h
  exact h

theorem computes_places : Computes inL Layout.nat.list.list (fun x => places x.1) Dom bitsIn timeIn := by
  refine bucketRule (S := workIn) (l := fun x : In => (comps x.1).flatMap fun vs =>
      (List.range vs.length).map fun i => (vs.getD i 0, i))
    getN ?_ (fun x hx => facts hx) 2 fun x hx => small₂ hx ?_
  · refine flatMap (B := Layout.nat.list) (l := fun x : In => comps x.1)
      (f := fun y : In × List ℕ => (List.range y.2.length).map fun i => (y.2.getD i 0, i))
      (t := fun y => y.2.length) computes_comps ?_ 2 (fun x hx => small₀ hx ?_) fun x hx => small₀ hx ?_
    · refine map (B := .nat) (l := fun y : In × List ℕ => List.range y.2.length)
        (f := fun z : (In × List ℕ) × ℕ => (z.1.2.getD z.2 0, z.2)) (t := fun _ => 0)
        (range (length (snd self)) 1 fun y _ => by omega)
        (pair (getDSafe (snd (fst self)) (snd self) fun _ => natConst 0) (snd self)) 1 fun y _ => ?_
      refine (sum_map_le (c := 1) fun _ _ => le_rfl).trans ?_
      rw [List.length_range]
      omega
    · rw [sum_map_add_one, length_comps]
      have := sum_comps_le x.1
      unfold workIn
      change ((comps x.1).map List.length).sum + _ ≤ _
      omega
    · simp only [List.length_map, List.length_range]
      have := sum_comps_le x.1
      unfold workIn
      change ((comps x.1).map List.length).sum ≤ _
      omega
  · rw [length_flatMap_eq]
    simp only [List.length_map, List.length_range]
    have := sum_comps_le x.1
    unfold workIn
    change _ + ((comps x.1).map List.length).sum ≤ _
    omega

/-! ## The edges of the components -/

/-- The integral weight of an edge takes a shift. -/
theorem computes_weight : Computes (Layout.nat.prod .int) .nat
    (fun x : ℕ × ℤ => 2 ^ ((20 * x.1 : ℕ) + x.2 : ℤ).natAbs) (fun x => |x.2| ≤ 20 * x.1) (fun x => x.1)
    (fun _ => 0) := by
  have hb := size_le_self
  have h0 := self (A := Layout.nat.prod .int) (dom := fun x : ℕ × ℤ => |x.2| ≤ 20 * x.1)
    (size := fun x => x.1) (T := fun _ => 0)
  have h1 : Computes _ .nat (fun x : ℕ × ℤ => x.1 * 20) _ _ _ :=
    app (F := fun x : ℕ × ℤ => (x.1, 20)) computes_mul (pair (fst h0) (natConst 20)) 20 fun x _ => by
      have g1 := hb x.1
      have g2 := hb 20
      exact ⟨trivial, by dsimp only [bits₂]; omega, by dsimp only; omega⟩
  have h2 : Computes _ .int (fun x : ℕ × ℤ => ((x.1 * 20 : ℕ) : ℤ)) _ _ _ :=
    app (F := fun x : ℕ × ℤ => x.1 * 20) computes_ofNat h1 20 fun x _ => by
      have g1 := hb (x.1 * 20)
      exact ⟨trivial, by omega, Nat.zero_le _⟩
  have h3 : Computes _ .int (fun x : ℕ × ℤ => ((x.1 * 20 : ℕ) : ℤ) + x.2) _ _ _ :=
    app (F := fun x : ℕ × ℤ => (((x.1 * 20 : ℕ) : ℤ), x.2)) computes_int_add (pair h2 (snd h0)) 40
      fun x hx => by
        have g0 := abs_le.mp hx
        have g1 := hb (x.1 * 20)
        have g2 := hb x.2.natAbs
        refine ⟨trivial, ?_, Nat.zero_le _⟩
        dsimp only [intBits₂]
        rw [Int.natAbs_natCast]
        omega
  have h4 : Computes _ .nat (fun x : ℕ × ℤ => (((x.1 * 20 : ℕ) : ℤ) + x.2).natAbs) _ _ _ :=
    app (F := fun x : ℕ × ℤ => ((x.1 * 20 : ℕ) : ℤ) + x.2) computes_natAbs h3 40 fun x hx => by
      have g0 := abs_le.mp hx
      have g1 := hb (((x.1 * 20 : ℕ) : ℤ) + x.2).natAbs
      exact ⟨trivial, by omega, Nat.zero_le _⟩
  refine congr (app (F := fun x : ℕ × ℤ => (1, (((x.1 * 20 : ℕ) : ℤ) + x.2).natAbs)) computes_shiftLeft
    (pair (natConst 1) h4) 41 fun x hx => ⟨trivial, ?_, Nat.zero_le _⟩) (fun _ h => h) fun x _ => ?_
  · have g0 := abs_le.mp hx
    have g1 := hb 1
    dsimp only
    omega
  · dsimp only
    rw [one_mul, Nat.mul_comm]

/-- The first entry of a list. -/
theorem headRule {X : Type*} {A : Layout X} {dom : X → Prop} {size T : X → ℕ} {l : X → List ℕ}
    (hl : Computes A Layout.nat.list l dom size T) : Computes A .nat (fun x => (l x).headD 0) dom size T :=
  congr (getDSafe hl (natConst 0) fun _ => natConst 0) (fun _ h => h) fun x _ => by cases l x <;> rfl

/-- What the loop over the edges reads. -/
abbrev EdgeCtx : Type := (List (ℕ × ℕ) × List ℕ) × List (List ℕ) × List ℤ × ℕ

/-- How it is stored. -/
abbrev edgeCtx : Layout EdgeCtx := ((Layout.nat.prod .nat).list.prod Layout.nat.list).prod
  (Layout.nat.list.list.prod (Layout.int.list.prod .nat))

theorem length_edgeList_le (X : TestInput) : ((List.range (ends X).length).filterMap fun e =>
    if decide (((ends X).getD e (0, 0)).1 = ((ends X).getD e (0, 0)).2) then none
    else some (edgeData X e)).length ≤ X.G.m :=
  (List.length_filterMap_le _ _).trans_eq (by rw [List.length_range, length_ends])

theorem computes_compEdges : Computes inL ((Layout.nat.prod .nat).prod .nat).list.list
    (fun x => compEdges x.1) Dom bitsIn timeIn := by
  let ctx : In → EdgeCtx := fun x => ((ends x.1, labs x.1), places x.1, x.1.a, x.1.h)
  refine bucketRule (S := workIn) (l := fun x : In => (List.range (ends x.1).length).filterMap fun e =>
      if decide (((ends x.1).getD e (0, 0)).1 = ((ends x.1).getD e (0, 0)).2) then none
      else some (edgeData x.1 e))
    getN ?_ (fun x hx => facts hx) 1 fun x hx => small₂ hx ?_
  · let P : (In × EdgeCtx) × ℕ → Prop := fun y =>
      (Dom y.1.1 ∧ y.1.2 = ctx y.1.1) ∧ y.2 ∈ List.range (ends y.1.1.1).length
    have h0 := self (A := (inL.prod edgeCtx).prod .nat) (dom := P) (size := fun y => bitsIn y.1.1)
      (T := fun _ => 0)
    have hc := snd (fst h0)
    have hp : Computes _ (Layout.nat.prod .nat) (fun y : (In × EdgeCtx) × ℕ => y.1.2.1.1.getD y.2 (0, 0))
        _ _ _ := getDSafe (fst (fst hc)) (snd h0) fun _ => pair (natConst 0) (natConst 0)
    have hu : Computes _ .nat (fun y : (In × EdgeCtx) × ℕ => (y.1.2.1.1.getD y.2 (0, 0)).1) _ _ _ := fst hp
    have hv : Computes _ .nat (fun y : (In × EdgeCtx) × ℕ => (y.1.2.1.1.getD y.2 (0, 0)).2) _ _ _ := snd hp
    have hl : Computes _ .nat (fun y : (In × EdgeCtx) × ℕ =>
        y.1.2.1.2.getD (y.1.2.1.1.getD y.2 (0, 0)).1 0) _ _ _ :=
      getDSafe (snd (fst hc)) hu fun _ => natConst 0
    have hpu : Computes _ .nat (fun y : (In × EdgeCtx) × ℕ =>
        (y.1.2.2.1.getD (y.1.2.1.1.getD y.2 (0, 0)).1 []).headD 0) _ _ _ :=
      headRule (getDSafe (fst (snd hc)) hu fun _ => nilConst)
    have hpv : Computes _ .nat (fun y : (In × EdgeCtx) × ℕ =>
        (y.1.2.2.1.getD (y.1.2.1.1.getD y.2 (0, 0)).2 []).headD 0) _ _ _ :=
      headRule (getDSafe (fst (snd hc)) hv fun _ => nilConst)
    have ha : Computes _ .int (fun y : (In × EdgeCtx) × ℕ => y.1.2.2.2.1.getD y.2 0) _ _ _ :=
      getDSafe (fst (snd (snd hc))) (snd h0) fun _ => fast (.const 0 (fun _ => Cslib.WordRAM.Signed.encode 0) (fun _ => rfl) _ _)
    have hw : Computes _ .nat (fun y : (In × EdgeCtx) × ℕ =>
        2 ^ ((20 * y.1.2.2.2.2 : ℕ) + y.1.2.2.2.1.getD y.2 0 : ℤ).natAbs) _ _ _ :=
      app (F := fun y : (In × EdgeCtx) × ℕ => (y.1.2.2.2.2, y.1.2.2.2.1.getD y.2 0)) computes_weight
        (pair (snd (snd (snd hc))) ha) 1 (by
          rintro ⟨⟨x, w⟩, e⟩ ⟨⟨hx, hw⟩, -⟩
          change w = ctx x at hw
          subst hw
          exact ⟨a_le hx e, by dsimp only [ctx, bitsIn]; omega, Nat.zero_le _⟩)
    refine filterMapCtx (B := .nat) (l := fun x : In => List.range (ends x.1).length) (ctx := ctx)
      (f := fun y : (In × EdgeCtx) × ℕ =>
        if decide ((y.1.2.1.1.getD y.2 (0, 0)).1 = (y.1.2.1.1.getD y.2 (0, 0)).2) then none
        else some (y.1.2.1.2.getD (y.1.2.1.1.getD y.2 (0, 0)).1 0,
          (((y.1.2.2.1.getD (y.1.2.1.1.getD y.2 (0, 0)).1 []).headD 0,
            (y.1.2.2.1.getD (y.1.2.1.1.getD y.2 (0, 0)).2 []).headD 0),
            2 ^ ((20 * y.1.2.2.2.2 : ℕ) + y.1.2.2.2.1.getD y.2 0 : ℤ).natAbs)))
      (t := fun _ => 0) (pair (pair getEnds computes_labs) (pair computes_places (pair getA getH)))
      (range (length getEnds) 1 fun x hx => small₀ hx ?_)
      (branch (eq hu hv) noneConst (sub (toSome (pair hl (pair (pair hpu hpv) hw))) fun _ h => h.1)) 1
      fun x hx => small₀ hx ?_
    · rw [length_ends]
      unfold workIn
      omega
    · refine (sum_map_le (c := 1) fun _ _ => le_rfl).trans ?_
      rw [List.length_range, length_ends]
      unfold workIn
      omega
  · have := length_edgeList_le x.1
    unfold workIn
    omega

theorem sum_compEdges_le (X : TestInput) : ((compEdges X).map List.length).sum ≤ X.G.m := by
  rw [← List.length_flatten]
  exact (flatten_bucket_le _ _).trans (length_edgeList_le X)

end TestProgram

end MinCostFlowRandomizedNearLinear
