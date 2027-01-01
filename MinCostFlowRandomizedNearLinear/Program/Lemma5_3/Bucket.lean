module

public import MinCostFlowRandomizedNearLinear.Program.Lemma5_3.Tools

/-!
# Lemma 5.3: grouping by keys

`bucket n l` is a list of `n` lists. List `k` has the values of the key `k` in `l`, in their order. The
program puts the values into a search tree.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TestProgram

variable {X Y V : Type*}

/-! ## Sorted lists of keys -/

theorem isKeyed_insert {l : List (ℕ × V)} (h : IsKeyed l) (k : ℕ) (v : V) :
    IsKeyed (keyedInsert l k v) := by
  unfold IsKeyed keyedInsert
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨fun a ha => ?_, h.filter _⟩, fun a ha b hb => ?_⟩
  · simpa using (List.mem_filter.1 ha).2
  · have h1 : a.1 < k := by simpa using (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · have h2 : k < b.1 := by simpa using (List.mem_filter.1 hb).2
      exact h1.trans h2

theorem length_insert_le (l : List (ℕ × V)) (k : ℕ) (v : V) :
    (keyedInsert l k v).length ≤ l.length + 1 := by
  have h : ∀ l : List (ℕ × V), (l.filter fun a => a.1 < k).length +
      (l.filter fun a => k < a.1).length ≤ l.length := by
    intro l
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.length_cons, decide_eq_true_eq]
      split_ifs <;> (try simp only [List.length_cons]) <;> omega
  have := h l
  simp only [keyedInsert, List.length_append, List.length_cons]
  omega

theorem find_insert (l : List (ℕ × V)) (k : ℕ) (v : V) (k' : ℕ) :
    keyedFind (keyedInsert l k v) k' = if k' = k then some v else keyedFind l k' := by
  have h1 : ∀ p : ℕ × V → Bool, (∀ a : ℕ × V, a.1 = k' → p a = false) →
      (l.filter p).find? (fun a => a.1 == k') = none := fun p hp => by
    rw [List.find?_eq_none]
    intro a ha hk
    have := (List.mem_filter.1 ha).2
    rw [hp a (by simpa using hk)] at this
    cases this
  have h2 : ∀ p : ℕ × V → Bool, (∀ a : ℕ × V, a.1 = k' → p a = true) →
      (l.filter p).find? (fun a => a.1 == k') = l.find? fun a => a.1 == k' := fun p hp => by
    rw [List.find?_filter]
    refine congrArg (fun q => List.find? q l) (funext fun a => ?_)
    by_cases h : a.1 = k'
    · simp [h, hp a h]
    · simp [h]
  unfold keyedFind keyedInsert
  rw [List.find?_append, List.find?_cons]
  by_cases hk : k' = k
  · rw [h1 _ fun a ha => by simp [ha, hk]]
    simp [hk]
  · have hk' : (k == k') = false := by simpa using Ne.symm hk
    simp only [hk', ite_eq_right hk]
    rcases lt_or_gt_of_ne hk with h | h
    · rw [h2 _ fun a ha => by simp [ha, h], h1 _ fun a ha => by simp [ha, h.le]]
      simp
    · rw [h1 _ fun a ha => by simp [ha, h.le], h2 _ fun a ha => by simp [ha, h]]
      simp

/-! ## Grouping -/

/-- The values of the key `k`. -/
def values (l : List (ℕ × Y)) (k : ℕ) : List Y :=
  l.filterMap fun a => if a.1 = k then some a.2 else none

/-- For every `k < n` the values of the key `k`. -/
def bucket (n : ℕ) (l : List (ℕ × Y)) : List (List Y) :=
  (List.range n).map (values l)

theorem mem_values {l : List (ℕ × Y)} {k : ℕ} {y : Y} : y ∈ values l k ↔ (k, y) ∈ l := by
  simp only [values, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨_, h, rfl, rfl⟩

@[simp] theorem length_bucket (n : ℕ) (l : List (ℕ × Y)) : (bucket n l).length = n := by
  simp [bucket]

theorem getD_bucket {n : ℕ} (l : List (ℕ × Y)) {k : ℕ} (hk : k < n) :
    (bucket n l).getD k [] = values l k := by
  simp [bucket, List.getD_eq_getElem?_getD, hk]

theorem sum_values_le (l : List (ℕ × Y)) (n : ℕ) :
    ((List.range n).map fun k => (values l k).length).sum ≤ l.length := by
  induction l with
  | nil => simp [values]
  | cons a l ih =>
    have h : ∀ k, (values (a :: l) k).length = (values l k).length + if a.1 = k then 1 else 0 := by
      intro k
      unfold values
      rw [List.filterMap_cons]
      by_cases h : a.1 = k <;> simp [h]
    have h' : ((List.range n).map fun k => if a.1 = k then 1 else 0).sum ≤ 1 := by
      clear ih h
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        by_cases h : a.1 = n
        · have : ((List.range n).map fun k => if a.1 = k then 1 else 0).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro x hx
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
            have := List.mem_range.1 hk
            rw [ite_eq_right (by omega)]
          rw [this]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          split_ifs
          omega
        · simpa [h] using ih
    simp only [h, List.length_cons, List.sum_map_add]
    omega

/-- One step of the grouping. -/
def groupStep (s : List (ℕ × List Y)) (a : ℕ × Y) : List (ℕ × List Y) :=
  keyedInsert s a.1 (a.2 :: (keyedFind s a.1).getD [])

theorem find_group (l : List (ℕ × Y)) (s : List (ℕ × List Y)) (k : ℕ) :
    (keyedFind (l.foldl groupStep s) k).getD [] = (values l k).reverse ++ (keyedFind s k).getD [] := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have h1 : values (a :: l) k = if a.1 = k then a.2 :: values l k else values l k := by
      unfold values
      rw [List.filterMap_cons]
      by_cases h : a.1 = k <;> simp [h]
    rw [List.foldl_cons, ih, groupStep, find_insert, h1]
    by_cases h : a.1 = k
    · subst h
      simp
    · simp [h, Ne.symm h]

theorem isKeyed_group (l : List (ℕ × Y)) {s : List (ℕ × List Y)} (h : IsKeyed s) :
    IsKeyed (l.foldl groupStep s) ∧ (l.foldl groupStep s).length ≤ s.length + l.length := by
  induction l generalizing s with
  | nil => exact ⟨h, le_rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (s := groupStep s a) (isKeyed_insert h _ _)
    refine ⟨h1, h2.trans ?_⟩
    have := length_insert_le s a.1 (a.2 :: (keyedFind s a.1).getD [])
    simp only [List.length_cons]
    unfold groupStep
    omega

/-- Grouping `q` pairs with keys below `n` takes `O((n + q) log q)` word operations. -/
theorem computes_bucket (B : Layout Y) :
    Computes (.prod .nat (Layout.prod .nat B).list) B.list.list (fun x => bucket x.1 x.2) (fun _ => True)
      (fun x => Nat.size x.2.length) (fun x => (x.1 + x.2.length) * (Nat.size x.2.length + 1)) := by
  obtain ⟨D, h₀, hfind, hins, -, -, -⟩ := exists_searchTree B.chain
  let A := Layout.prod .nat (Layout.prod .nat B).list
  let sz : ℕ × List (ℕ × Y) → ℕ := fun x => Nat.size x.2.length
  let T : ℕ × List (ℕ × Y) → ℕ := fun x => (x.1 + x.2.length) * (Nat.size x.2.length + 1)
  have hself : ∀ T', Computes A A (fun x => x) (fun _ => True) sz T' := fun _ => self
  have hnil : ∀ {Z : Type _} {E : Layout Z} {dom : Z → Prop} {size T : Z → ℕ},
      Computes E B.chain (fun _ => []) dom size T := fast (.nilChain _ B _ _)
  -- the tree
  have hstep : Computes (A.prod (D.prod (Layout.prod .nat B))) D (fun y => groupStep y.2.1 y.2.2)
      (fun y => True ∧ ∃ l, IsKeyed y.2.1 ∧ y.2.1.length + (y.2.2 :: l).length ≤ y.1.2.length)
      (fun y => sz y.1) (fun y => sz y.1) := by
    have hs := fst (snd (self (A := A.prod (D.prod (Layout.prod .nat B)))
      (dom := fun y => True ∧ ∃ l, IsKeyed y.2.1 ∧ y.2.1.length + (y.2.2 :: l).length ≤ y.1.2.length)
      (size := fun y => sz y.1) (T := fun y => sz y.1)))
    have ha := snd (snd (self (A := A.prod (D.prod (Layout.prod .nat B)))
      (dom := fun y => True ∧ ∃ l, IsKeyed y.2.1 ∧ y.2.1.length + (y.2.2 :: l).length ≤ y.1.2.length)
      (size := fun y => sz y.1) (T := fun y => sz y.1)))
    have hb : ∀ y : (ℕ × List (ℕ × Y)) × List (ℕ × List Y) × ℕ × Y,
        (True ∧ ∃ l, IsKeyed y.2.1 ∧ y.2.1.length + (y.2.2 :: l).length ≤ y.1.2.length) →
        IsKeyed y.2.1 ∧ keyBits y.2.1 ≤ 1 * (sz y.1 + 1) := by
      rintro y ⟨-, l, h1, h2⟩
      refine ⟨h1, ?_⟩
      have : keyBits y.2.1 ≤ sz y.1 := Nat.size_le_size (by omega)
      omega
    have hf := getD (app hfind (pair hs (fst ha)) 1 fun y hy => ⟨(hb y hy).1, (hb y hy).2, (hb y hy).2⟩)
      fun _ => hnil
    exact app hins (pair hs (pair (fst ha) (app₀ (.push B _) (pair (snd ha) hf) fun _ _ => trivial))) 1
      fun y hy => ⟨(hb y hy).1, (hb y hy).2, (hb y hy).2⟩
  have htree : Computes A D (fun x => x.2.foldl groupStep []) (fun _ => True) sz T := by
    refine foldl (f := fun y => groupStep y.2.1 y.2.2) (s₀ := fun _ => []) (snd (hself T))
      (app₀ (F := fun _ => ()) h₀ (fast (.const () (fun i => i.elim0) (fun _ => trivial) _ _))
        fun _ _ => trivial)
      (fun x s l => IsKeyed s ∧ s.length + l.length ≤ x.2.length)
      (fun x _ l => l.length * (sz x + 1)) hstep (fun x _ => ⟨List.Pairwise.nil, by simp⟩) ?_ ?_ 1 ?_
    · rintro x s y l - ⟨h1, h2⟩
      refine ⟨isKeyed_insert h1 _ _, ?_⟩
      have := length_insert_le s y.1 (y.2 :: (keyedFind s y.1).getD [])
      simp only [List.length_cons] at h2
      unfold groupStep
      dsimp only
      omega
    · intro x s y l _ _
      dsimp only
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    · intro x _
      dsimp only [T, sz]
      rw [Nat.add_mul]
      omega
  have hbucket : ∀ x : ℕ × List (ℕ × Y), IsKeyed (x.2.foldl groupStep []) ∧
      keyBits (x.2.foldl groupStep []) ≤ sz x := fun x => by
    obtain ⟨h1, h2⟩ := isKeyed_group x.2 (s := []) List.Pairwise.nil
    exact ⟨h1, Nat.size_le_size (by simpa using h2)⟩
  -- the lists
  refine congr (bind htree (G := fun y => (List.range y.1.1).map fun k =>
    ((keyedFind y.2 k).getD []).reverse) ?_) (fun _ h => h) fun x _ => ?_
  · refine map (B := .nat) (l := fun y => List.range y.1.1)
      (f := fun z : ((ℕ × List (ℕ × Y)) × List (ℕ × List Y)) × ℕ => ((keyedFind z.1.2 z.2).getD []).reverse)
      (t := fun z => sz z.1.1 + (values z.1.1.2 z.2).length)
      (range (n := fun y : (ℕ × List (ℕ × Y)) × List (ℕ × List Y) => y.1.1) (fst (fst self)) 1
        fun y _ => ?_) ?_ 1 fun y hy => ?_
    · have := Nat.le_mul_of_pos_right (y.1.1 + y.1.2.length) (Nat.succ_pos (Nat.size y.1.2.length))
      simp only [Nat.succ_eq_add_one] at this
      omega
    · refine finish (getD (app (F := fun z : ((ℕ × List (ℕ × Y)) × List (ℕ × List Y)) × ℕ => (z.1.2, z.2))
        (G := fun x => keyedFind x.1 x.2) hfind
        (pair (snd (fst self)) (snd self)) 1 fun z hz => ?_) fun _ => hnil)
        1 fun z hz => ?_
      · obtain ⟨⟨-, h2⟩, -⟩ := hz
        dsimp only
        rw [h2]
        obtain ⟨g1, g2⟩ := hbucket z.1.1
        dsimp only [sz] at g2 ⊢
        exact ⟨g1, by omega, by omega⟩
      · obtain ⟨⟨-, h2⟩, -⟩ := hz
        rw [h2, find_group]
        simp [keyedFind]
        omega
    · dsimp only [T]
      have h1 := sum_values_le y.1.2 y.1.1
      have h2 : ∀ n c, ((List.range n).map fun k => c + (values y.1.2 k).length + 1).sum =
          n * (c + 1) + ((List.range n).map fun k => (values y.1.2 k).length).sum := fun n c => by
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil]
          ring
      rw [h2]
      have h3 := Nat.le_mul_of_pos_right y.1.2.length (Nat.succ_pos (Nat.size y.1.2.length))
      simp only [Nat.succ_eq_add_one] at h3
      rw [Nat.add_mul]
      dsimp only [sz]
      omega
  · refine List.map_congr_left fun k _ => ?_
    dsimp only
    rw [find_group]
    simp [keyedFind]

end TestProgram

end MinCostFlowRandomizedNearLinear
