module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Bucket

/-!
# Lemma 5.3: loops that use results that were computed before

The body of a loop cannot compute the lists that it reads again in every pass. So the rules here first
compute an object `ctx x` and give it to the body.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

variable {X Y Z W : Type*} {A : Layout X} {B : Layout Y} {C : Layout Z} {D : Layout W}
  {dom : X → Prop} {size T : X → ℕ} {ctx : X → W} {l : X → List Y} {t : (X × W) × Y → ℕ}

/-! ## Sums -/

theorem sum_map_le {l : List Y} {f : Y → ℕ} {c : ℕ} (h : ∀ y ∈ l, f y ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have h1 := h y (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem sum_map_add_one (l : List Y) (f : Y → ℕ) :
    (l.map fun y => f y + 1).sum = (l.map f).sum + l.length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

theorem sum_map_mono {l : List Y} {f g : Y → ℕ} (h : ∀ y ∈ l, f y ≤ g y) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have h1 := h y (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_mul (l : List Y) (f : Y → ℕ) (c : ℕ) : (l.map fun y => f y * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem length_flatMap_eq (l : List Y) (f : Y → List Z) :
    (l.flatMap f).length = (l.map fun y => (f y).length).sum := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [List.flatMap_cons, ih]

/-! ## Loops -/

theorem mapCtx {f : (X × W) × Y → Z} (hc : Computes A D ctx dom size T) (hl : Computes A B.list l dom size T)
    (hf : Computes ((A.prod D).prod B) C f (fun y => (dom y.1.1 ∧ y.1.2 = ctx y.1.1) ∧ y.2 ∈ l y.1.1)
      (fun y => size y.1.1) t) (K : ℕ)
    (h : ∀ x, dom x → ((l x).map fun y => t ((x, ctx x), y) + 1).sum ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (l x).map fun y => f ((x, ctx x), y)) dom size T :=
  bind hc (G := fun z : X × W => (l z.1).map fun y => f (z, y))
    (map (l := fun z : X × W => l z.1) (lift hl fun _ h => h.1) hf K fun z hz => by
      obtain ⟨x, w⟩ := z
      obtain ⟨hx, hw⟩ := hz
      change w = ctx x at hw
      subst hw
      exact h x hx)

theorem filterMapCtx {f : (X × W) × Y → Option Z} (hc : Computes A D ctx dom size T)
    (hl : Computes A B.list l dom size T)
    (hf : Computes ((A.prod D).prod B) C.option f
      (fun y => (dom y.1.1 ∧ y.1.2 = ctx y.1.1) ∧ y.2 ∈ l y.1.1) (fun y => size y.1.1) t) (K : ℕ)
    (h : ∀ x, dom x → ((l x).map fun y => t ((x, ctx x), y) + 1).sum ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (l x).filterMap fun y => f ((x, ctx x), y)) dom size T :=
  bind hc (G := fun z : X × W => (l z.1).filterMap fun y => f (z, y))
    (filterMap (l := fun z : X × W => l z.1) (lift hl fun _ h => h.1) hf K fun z hz => by
      obtain ⟨x, w⟩ := z
      obtain ⟨hx, hw⟩ := hz
      change w = ctx x at hw
      subst hw
      exact h x hx)

theorem flatMapCtx {f : (X × W) × Y → List Z} (hc : Computes A D ctx dom size T)
    (hl : Computes A B.list l dom size T)
    (hf : Computes ((A.prod D).prod B) C.list f
      (fun y => (dom y.1.1 ∧ y.1.2 = ctx y.1.1) ∧ y.2 ∈ l y.1.1) (fun y => size y.1.1) t) (K : ℕ)
    (h : ∀ x, dom x → ((l x).map fun y => t ((x, ctx x), y) + 1).sum ≤ K * (T x + 1))
    (h' : ∀ x, dom x → ((l x).map fun y => (f ((x, ctx x), y)).length).sum ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (l x).flatMap fun y => f ((x, ctx x), y)) dom size T :=
  bind hc (G := fun z : X × W => (l z.1).flatMap fun y => f (z, y))
    (flatMap (l := fun z : X × W => l z.1) (lift hl fun _ h => h.1) hf K (fun z hz => by
      obtain ⟨x, w⟩ := z
      obtain ⟨hx, hw⟩ := hz
      change w = ctx x at hw
      subst hw
      exact h x hx) fun z hz => by
      obtain ⟨x, w⟩ := z
      obtain ⟨hx, hw⟩ := hz
      change w = ctx x at hw
      subst hw
      exact h' x hx)

/-- Entry `i x` of a list, or a fixed object if there is no such entry. -/
theorem getDSafe {i : X → ℕ} {y₀ : Y} (hl : Computes A B.list l dom size T)
    (hi : Computes A .nat i dom size T) (h₀ : ∀ dom, Computes A B (fun _ => y₀) dom size T) :
    Computes A B (fun x => (l x).getD (i x) y₀) dom size T :=
  congr (branch (lt hi (length hl)) (getElem y₀ (sub hl fun _ h => h.1) (sub hi fun _ h => h.1)
    fun x hx => of_decide_eq_true hx.2) (h₀ _)) (fun _ h => h) fun x _ => by
      by_cases h : i x < (l x).length
      · simp [h]
      · simp [h, List.getD_eq_getElem?_getD]

/-- A list with one entry. -/
theorem single {F : X → Y} (hF : Computes A B F dom size T) :
    Computes A B.list (fun x => [F x]) dom size T :=
  finish (app₀ (F := fun x => (F x, [])) (G := fun y : Y × List Y => y.1 :: y.2) (.push B _)
    (pair hF (fast (.nilChain _ _ _ _))) fun _ _ => trivial) 1 fun x _ => by simp

/-- A list with two entries. -/
theorem double {F F' : X → Y} (hF : Computes A B F dom size T) (hF' : Computes A B F' dom size T) :
    Computes A B.list (fun x => [F x, F' x]) dom size T :=
  append (single hF) (single hF') 2 fun x _ => by simp

/-- Whether a number is in a list. -/
theorem computes_mem : Computes (Layout.nat.list.prod .nat) .bool (fun x => decide (x.2 ∈ x.1))
    (fun _ => True) (fun _ => 0) (fun x => x.1.length) := by
  have h : ∀ (l : List ℕ) (k : ℕ) (b : Bool),
      l.foldl (fun b y => if b then true else decide (y = k)) b = (b || decide (k ∈ l)) := by
    intro l k
    induction l with
    | nil => simp
    | cons y l ih =>
      intro b
      rw [List.foldl_cons, ih]
      cases b
      · simp [eq_comm]
      · simp
  refine congr (foldl (S := .bool) (l := fun x : List ℕ × ℕ => x.1) (s₀ := fun _ => false)
    (f := fun y : (List ℕ × ℕ) × Bool × ℕ => if y.2.1 then true else decide (y.2.2 = y.1.2))
    (t := fun _ => 0) (fst self) (fast (TreeFast.boolConst _)) (fun _ _ _ => True) (fun _ _ l => l.length)
    (branch (fst (snd self)) (fast (TreeFast.boolConst _)) (eq (snd (snd self)) (snd (fst self))))
    (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => by simp; omega) 1
    fun x _ => by omega) (fun _ h => h) fun x _ => ?_
  exact ((h x.1 x.2 false).trans (Bool.false_or _)).symm

/-- The entries of one list that are not in another list. -/
theorem computes_diff : Computes (Layout.nat.list.prod Layout.nat.list) Layout.nat.list
    (fun x => x.1.filter fun j => decide (j ∉ x.2)) (fun _ => True) (fun _ => 0)
    (fun x => x.1.length * (x.2.length + 1)) := by
  refine congr (filterMap (l := fun x : List ℕ × List ℕ => x.1)
    (f := fun y : (List ℕ × List ℕ) × ℕ => if decide (y.2 ∈ y.1.2) then none else some y.2)
    (t := fun y => y.1.2.length) (fst self) (branch (app (F := fun y : (List ℕ × List ℕ) × ℕ => (y.1.2, y.2))
      (G := fun x => decide (x.2 ∈ x.1)) computes_mem (pair (snd (fst self)) (snd self)) 1 fun y _ =>
        ⟨trivial, by omega, by dsimp only; omega⟩) noneConst (toSome (snd self))) 1 fun x _ => ?_)
    (fun _ h => h) fun x _ => ?_
  · exact (sum_map_le (c := x.2.length + 1) fun _ _ => le_rfl).trans (by omega)
  · rw [← List.filterMap_eq_filter]
    refine List.filterMap_congr fun j _ => ?_
    by_cases h : j ∈ x.2 <;> simp [h, Option.guard]

/-- The lists of a grouping have together at most as many entries as the grouped list. -/
theorem flatten_bucket_le (n : ℕ) (l : List (ℕ × Y)) : (bucket n l).flatten.length ≤ l.length := by
  rw [List.length_flatten, bucket, List.map_map]
  exact sum_values_le l n

end TestProgram

end MinCostFlowRandomizedNearLinear
