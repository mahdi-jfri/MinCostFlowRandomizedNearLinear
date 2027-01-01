module

public import MinCostFlowRandomizedNearLinear.Program.Check.Access
public import MinCostFlowRandomizedNearLinear.Program.Section4Data

/-!
# The certificate check of Algorithm 2

"If `f` or `q` is not integral, `f` is not feasible, or `q` does not certify `f`, go back." The amounts and
prices are stored as integers, so only the last two conditions are checked.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CheckProgram

open Matrix Cslib.WordRAM BoxProgram

/-! ### The function -/

/-- The amounts as integers. -/
def ints (f : List ℕ) : List ℤ := (List.range f.length).map fun i => ((f.getD i 0 : ℕ) : ℤ)

/-- The reduced cost of the step along arc `i`. -/
def redCost (A : StoredInstance) (q : List ℤ) (i : ℕ) : ℤ :=
  (arcAt A i).2.2.2 - q.getD (arcAt A i).2.1 0 + q.getD (arcAt A i).1 0

/-- The conditions on one arc: the capacity, and the reduced costs of its residual steps. -/
def arcOk (A : StoredInstance) (f : List ℕ) (q : List ℤ) (i : ℕ) : Bool :=
  (if decide ((f.getD i 0 : ℤ) < (arcAt A i).2.2.1) then !decide (redCost A q i < 0)
    else !decide (((arcAt A i).2.2.1 : ℤ) < f.getD i 0)) &&
  if decide ((0 : ℤ) < f.getD i 0) then !decide (0 < redCost A q i) else true

/-- The check of Algorithm 2. -/
def check (x : StoredInstance × List ℕ × List ℤ) : Bool :=
  ((List.range (x.1.n + 1)).all fun v =>
    decide ((net x.1 (ints x.2.1)).getD v 0 = inflowAt x.1 v)) &&
  (List.range x.1.k).all fun i => arcOk x.1 x.2.1 x.2.2 i

theorem arcOk_iff (A : StoredInstance) (f : List ℕ) (q : List ℤ) (i : ℕ) : arcOk A f q i = true ↔
    f.getD i 0 ≤ (arcAt A i).2.2.1 ∧ (f.getD i 0 < (arcAt A i).2.2.1 → 0 ≤ redCost A q i) ∧
      (0 < f.getD i 0 → redCost A q i ≤ 0) := by
  unfold arcOk
  generalize redCost A q i = r
  generalize f.getD i 0 = z
  generalize (arcAt A i).2.2.1 = c
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.cast_lt, Nat.cast_pos]
  by_cases h1 : z < c
  · by_cases h2 : 0 < z
    · simp [h1, h2, h1.le]
    · simp [h1, h2, h1.le]
  · by_cases h2 : 0 < z
    · simp [h1, h2]
    · simp [h1, h2]

theorem getD_ints {f : List ℕ} {i : ℕ} : (ints f).getD i 0 = f.getD i 0 := by
  unfold ints
  rcases lt_or_ge i f.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ h]
    rfl

section Correct

variable {n m : ℕ} {J : FlowInstance (Fin n) (Fin m)} {A : StoredInstance}
  {num : J.groups ⊕ Fin n × Bool ≃ Fin A.k} (hS : A.Stores J num)

include hS

/-- The reduced cost in the program is the reduced cost of the paper. -/
theorem redCost_num (q : List ℤ) (i : J.groups ⊕ Fin n × Bool) : (redCost A q (num i) : ℝ) =
    J.augmented.cost i - integralPrices n q (J.augmented.graph.tgt i) +
      integralPrices n q (J.augmented.graph.src i) := by
  simp [redCost, arcAt_num hS, integralPrices]

/-- Prices are certifying when both residual steps of every arc have nonnegative reduced cost. -/
theorem isCertifying_iff (f : J.groups ⊕ Fin n × Bool → ℝ) (q : List ℤ) :
    J.augmented.IsCertifying f (integralPrices n q) ↔
      ∀ i, (f i < J.augmented.capacity i → 0 ≤ redCost A q (num i)) ∧
        (0 < f i → redCost A q (num i) ≤ 0) := by
  constructor
  · intro h i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · have := h _ _ _ (.forward i hi)
      rw [← redCost_num hS q i] at this
      exact_mod_cast this
    · have h1 := h _ _ _ (.backward i hi)
      have h2 : (redCost A q (num i) : ℝ) ≤ 0 := by
        rw [redCost_num hS q i]
        push_cast at h1
        linarith
      exact_mod_cast h2
  · rintro h x x' κ (⟨i, hi⟩ | ⟨i, hi⟩)
    · rw [← redCost_num hS q i]
      exact_mod_cast (h i).1 hi
    · have h2 : (redCost A q (num i) : ℝ) ≤ 0 := by exact_mod_cast (h i).2 hi
      rw [redCost_num hS q i] at h2
      push_cast
      linarith

theorem check_iff (f : List ℕ) (q : List ℤ) : check (A, f, q) = true ↔
    J.augmented.IsFeasible (flowVector num f) ∧
      J.augmented.IsCertifying (flowVector num f) (integralPrices n q) := by
  have hnet : ∀ v, ((net A (ints f)).getD (vertexNumber v) 0 : ℝ) =
      (incidence J.augmented.graph *ᵥ flowVector num f) v := fun v => by
    rw [net_vertexNumber hS]
    simp only [getD_ints, Int.cast_natCast]
    rfl
  have h1 : ((List.range (A.n + 1)).all fun v =>
      decide ((net A (ints f)).getD v 0 = inflowAt A v)) = true ↔
      incidence J.augmented.graph *ᵥ flowVector num f = fun v => (J.augmented.inflow v : ℝ) := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h
      funext v
      rw [← hnet, h _ (by rw [hS.n_eq]; exact Nat.lt_succ_of_le (vertexNumber_le v)),
        inflowAt_vertexNumber hS]
    · intro h t ht
      rw [hS.n_eq] at ht
      obtain ⟨v, rfl⟩ := exists_vertexNumber ht
      have := (hnet v).trans (congrFun h v)
      rw [inflowAt_vertexNumber hS]
      exact_mod_cast this
  have h2 : ((List.range A.k).all fun i => arcOk A f q i) = true ↔
      (∀ i, flowVector num f i ≤ J.augmented.capacity i) ∧
        ∀ i, (flowVector num f i < J.augmented.capacity i → 0 ≤ redCost A q (num i)) ∧
          (0 < flowVector num f i → redCost A q (num i) ≤ 0) := by
    simp only [List.all_eq_true, List.mem_range, arcOk_iff, flowVector, Nat.cast_le, Nat.cast_lt,
      Nat.cast_pos]
    constructor
    · intro h
      have h' := fun i => h (num i) (num i).2
      simp only [arcAt_num hS] at h'
      exact ⟨fun i => (h' i).1, fun i => (h' i).2⟩
    · intro h t ht
      obtain ⟨i, rfl⟩ := exists_num num ht
      simp only [arcAt_num hS]
      exact ⟨h.1 i, h.2 i⟩
  rw [check, Bool.and_eq_true, h1, h2, isCertifying_iff hS]
  exact ⟨fun h => ⟨⟨h.1, fun _ => Nat.cast_nonneg _, h.2.1⟩, h.2.2⟩,
    fun h => ⟨h.1.netInflow, h.1.le_capacity, h.2⟩⟩

end Correct

/-! ### The program -/

/-- The input of the check. -/
abbrev In : Type := StoredInstance × List ℕ × List ℤ

/-- How the input is stored. -/
abbrev inL : Layout In := StoredInstance.layout.prod (Layout.nat.list.prod Layout.int.list)

/-- The inputs of the check. -/
def InDom (x : In) : Prop := Good x.1 ∧ x.1.IsPair x.2.1 x.2.2

variable {X : Type*} {L : Layout X} {a : X → StoredInstance} {dom : X → Prop} {h T : X → ℕ}

/-- The reduced cost of an arc. -/
theorem Env.redCost (E : Env L a dom h T) {q : X → List ℤ} {i : X → ℕ}
    (hq : Computes L Layout.int.list q dom h T) (hlen : ∀ x, dom x → (q x).length = (a x).n + 1)
    (hi : Computes L .nat i dom h T) (hlt : ∀ x, dom x → i x < (a x).k) (c : ℕ)
    (hc : ∀ x, dom x → ∀ z ∈ q x, Nat.size z.natAbs ≤ c * (h x + 1)) :
    Num L dom h T fun x => CheckProgram.redCost (a x) (q x) (i x) :=
  ((E.cost hi hlt).sub (Num.get hq (E.tgt hi hlt) (fun x hx => by
      rw [hlen x hx]; exact Nat.lt_succ_of_le ((E.good x hx).tgt_le _ (hlt x hx))) c hc)).add
    (Num.get hq (E.src hi hlt) (fun x hx => by
      rw [hlen x hx]; exact Nat.lt_succ_of_le ((E.good x hx).src_le _ (hlt x hx))) c hc)

theorem computes_not {c : X → Bool} (hc : Computes L .bool c dom h T) :
    Computes L .bool (fun x => !c x) dom h T :=
  BoxProgram.congr (BoxProgram.ite hc
    (BoxProgram.mono (TreeFast.boolConst false) (fun _ h => h) 0 fun _ _ => by omega)
    (BoxProgram.mono (TreeFast.boolConst true) (fun _ h => h) 0 fun _ _ => by omega))
    fun x _ => by cases c x <;> rfl

/-- The conditions on one arc take constant time. -/
theorem computes_arcOk : Computes (inL.prod .nat) .bool (fun y => arcOk y.1.1 y.1.2.1 y.1.2.2 y.2)
    (fun y => InDom y.1 ∧ y.2 < y.1.1.k) (fun y => y.1.1.h) (fun _ => 0) := by
  have h0 := ident (inL.prod .nat) (fun y => InDom y.1 ∧ y.2 < y.1.1.k) (fun y => y.1.1.h) (fun _ => 0)
  have E : Env (inL.prod .nat) (fun y => y.1.1) (fun y => InDom y.1 ∧ y.2 < y.1.1.k)
      (fun y => y.1.1.h) (fun _ => 0) := ⟨fst (fst h0), fun _ h => h.1.1, fun _ _ => rfl⟩
  have hi := snd h0
  have hlt : ∀ y : In × ℕ, InDom y.1 ∧ y.2 < y.1.1.k → y.2 < y.1.1.k := fun _ h => h.2
  have hf : Num (inL.prod .nat) (fun y => InDom y.1 ∧ y.2 < y.1.1.k) (fun y => y.1.1.h) (fun _ => 0)
      fun y => ((y.1.2.1.getD y.2 0 : ℕ) : ℤ) := by
    have hlt' : ∀ y : In × ℕ, InDom y.1 ∧ y.2 < y.1.1.k → y.2 < y.1.2.1.length := fun y hy => by
      rw [hy.1.2.f_length]; exact hy.2
    refine Num.ofNat (entry 0 (fst (snd (fst h0))) hi hlt') 33 fun y hy => size_of_le (c := 32) ?_
    rw [List.getD_eq_getElem _ _ (hlt' y hy)]
    exact hy.1.2.f_le _ (List.getElem_mem _)
  have hr := E.redCost (snd (snd (fst h0))) (fun y hy => hy.1.2.q_length) hi hlt 33
    fun y hy z hz => size_of_le (c := 32) (by
      have := hy.1.2.q_le z hz
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this)
  have hu := E.capNum hi hlt
  exact and (BoxProgram.ite (lt hf hu) (computes_not (isNeg hr)) (computes_not (lt hu hf)))
    (BoxProgram.ite (lt Num.zero hf) (computes_not (lt Num.zero hr)) (TreeFast.boolConst true))

theorem computes_check : Computes inL .bool check InDom (fun x => x.1.h) (fun x => x.1.k) := by
  have h0 := ident inL InDom (fun x => x.1.h) (fun x => x.1.k)
  have E : Env inL (fun x => x.1) InDom (fun x => x.1.h) (fun x => x.1.k) :=
    ⟨fst h0, fun _ h => h.1, fun _ _ => rfl⟩
  have hn1 : ∀ x, InDom x → x.1.n + 1 ≤ 2 * (x.1.k + 1) := fun x hx => by
    have := hx.1.n_le_k; omega
  -- the amounts as integers
  have hf : Num (inL.prod .nat) (fun y => InDom y.1 ∧ y.2 < y.1.2.1.length) (fun y => y.1.1.h)
      (fun _ => 0) fun y => ((y.1.2.1.getD y.2 0 : ℕ) : ℤ) := by
    have g0 := ident (inL.prod .nat) (fun y => InDom y.1 ∧ y.2 < y.1.2.1.length) (fun y => y.1.1.h)
      (fun _ => 0)
    refine Num.ofNat (entry 0 (fst (snd (fst g0))) (snd g0) fun _ h => h.2) 33
      fun y hy => size_of_le (c := 32) ?_
    rw [List.getD_eq_getElem _ _ hy.2]
    exact hy.1.2.f_le _ (List.getElem_mem _)
  have hlen : Computes inL .nat (fun x => x.2.1.length) InDom (fun x => x.1.h) (fun x => x.1.k) :=
    BoxProgram.congr E.k fun x hx => hx.2.f_length
  have hF : Computes inL Layout.int.list (fun x => ints x.2.1) InDom (fun x => x.1.h)
      (fun x => x.1.k) :=
    tabulate hlen hf.1 (fun _ => 0) (fun _ _ _ => le_rfl) 1 fun x hx => by
      have := hx.2.f_length; omega
  have hFsize : ∀ x, InDom x → ∀ z ∈ ints x.2.1, Nat.size z.natAbs ≤ 33 * (x.1.h + 1) := by
    intro x hx z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    have hi := List.mem_range.1 hi
    refine size_of_le (c := 32) ?_
    rw [List.getD_eq_getElem _ _ hi]
    exact hx.2.f_le _ (List.getElem_mem _)
  have hFlen : ∀ x, InDom x → (ints x.2.1).length = x.1.k := fun x hx => by
    simp [ints, hx.2.f_length]
  have hN := E.net hF hFlen 33 hFsize 1 fun x _ => by omega
  -- the net inflows of all vertices
  let D : In × List ℤ → Prop := fun y => InDom y.1 ∧ y.2 = net y.1.1 (ints y.1.2.1)
  have g0 := ident ((inL.prod Layout.int.list).prod .nat) (fun y => D y.1 ∧ y.2 < y.1.1.1.n + 1)
    (fun y => y.1.1.1.h) (fun _ => 0)
  have E₂ : Env ((inL.prod Layout.int.list).prod .nat) (fun y => y.1.1.1)
      (fun y => D y.1 ∧ y.2 < y.1.1.1.n + 1) (fun y => y.1.1.1.h) (fun _ => 0) :=
    ⟨fst (fst (fst g0)), fun _ h => h.1.1.1, fun _ _ => rfl⟩
  have hv := Num.get (snd (fst g0)) (snd g0) (fun y hy => by
      rw [hy.1.2, net, length_scat]; exact hy.2) 138 fun y hy z hz =>
    size_net hy.1.1.1 (hFlen _ hy.1.1) (hFsize _ hy.1.1) z (hy.1.2 ▸ hz)
  have E₃ : Env (inL.prod Layout.int.list) (fun y => y.1.1) D (fun y => y.1.1.h) (fun y => y.1.1.k) :=
    ⟨fst (fst (ident _ _ _ _)), fun _ h => h.1.1, fun _ _ => rfl⟩
  have h1 := allBelow (E₃.succ_n 1 (by omega)) (eq hv (E₂.inflow (snd g0))) 2 fun y hy => hn1 _ hy.1
  have h2 := comp h1 (pair h0 hN) 1 (fun x hx => ⟨hx, rfl⟩)
    (fun _ _ => by dsimp only; omega) fun _ _ => by dsimp only; omega
  exact and h2 (allBelow E.k computes_arcOk 1 fun x _ => by omega)

end CheckProgram

open Classical in
/-- **The check in Algorithm 2.** One program decides whether `f` is feasible in the augmented instance and
`q` are certifying prices for it, in `O(k)` word operations. -/
theorem check_program : ∃ F : StoredInstance × List ℕ × List ℤ → Bool,
    (∀ (n m : ℕ) (J : FlowInstance (Fin n) (Fin m)) (A : StoredInstance)
      (num : J.groups ⊕ Fin n × Bool ≃ Fin A.k), 1 ≤ n → ∑ v, J.inflow v = 0 → A.Stores J num →
      ∀ f q, A.IsPair f q → (F (A, f, q) = true ↔ J.augmented.IsFeasible (flowVector num f) ∧
        J.augmented.IsCertifying (flowVector num f) (integralPrices n q))) ∧
    Computes (StoredInstance.layout.prod (Layout.nat.list.prod Layout.int.list)) .bool F
      (fun x => x.1.IsStored ∧ x.1.IsPair x.2.1 x.2.2) (fun x => x.1.h) (fun x => x.1.k) :=
  ⟨CheckProgram.check, fun _ _ _ _ _ _ _ hS f q _ => CheckProgram.check_iff hS f q,
    BoxProgram.mono CheckProgram.computes_check
      (fun _ h => ⟨CheckProgram.good_of_isStored h.1, h.2⟩) 1 fun _ _ => by omega⟩

end MinCostFlowRandomizedNearLinear
