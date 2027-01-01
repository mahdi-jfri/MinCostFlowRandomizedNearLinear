module

public import Mathlib.Data.List.Sort
public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeSums

/-!
# Helpers for Lemma 8.29: random numbers and partners

A random number is a list of bits, the lowest one first. The partner of a vertex is the first entry of its row at
which the partial sum exceeds a bound. The rows have only the nonzero entries. This makes no difference,
because a zero entry does not change the partial sum.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## Random numbers -/

/-- The number with the given bits, the lowest one first. -/
def number (l : List Bool) : ℕ := l.foldr (fun b a => a + a + b.toNat) 0

theorem number_lt (l : List Bool) : number l < 2 ^ l.length := by
  induction l with
  | nil => simp [number]
  | cons b l ih =>
    have h : number (b :: l) = number l + number l + b.toNat := rfl
    have := Bool.toNat_le b
    rw [h, List.length_cons, pow_succ]
    omega

theorem number_eq (l : List Bool) : number l = Nat.ofBits fun i : Fin l.length => l.getD i false := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h : number (b :: l) = number l + number l + b.toNat := rfl
    rw [h, ih]
    refine Eq.trans ?_ (Nat.ofBits_succ (n := l.length) fun i => (b :: l).getD i false).symm
    have h2 : ((fun i : Fin (l.length + 1) => (b :: l).getD i false) ∘ Fin.succ) =
        fun i : Fin l.length => l.getD i false := by
      funext i
      simp
    rw [h2]
    simp only [Fin.val_zero, List.getD_cons_zero]
    omega

/-- The bits from position `p` on. -/
theorem number_take (β : List Bool) (p k : ℕ) (h : p + k ≤ β.length) :
    number ((β.drop p).take k) = Nat.ofBits fun b : Fin k => β.getD (p + b) false := by
  have hl : ((β.drop p).take k).length = k := by
    rw [List.length_take, List.length_drop]
    omega
  rw [number_eq]
  generalize hm : ((β.drop p).take k).length = m at *
  subst hl
  congr 1
  funext i
  have := i.2
  simp [List.getD_eq_getElem?_getD, this]

theorem computes_number : Computes Layout.bool.list .nat number (fun _ => True) List.length List.length := by
  have h := fold (A := Layout.bool.list) (B := .bool) (S := .nat) (dom := fun _ => True) (size := List.length)
    (T := List.length) (l := List.reverse) (i := fun _ => 0) (u := fun _ => 0)
    (f := fun p : List Bool × ℕ × Bool => p.2.1 + p.2.1 + p.2.2.toNat)
    (d := fun p => p.2.1 < 2 ^ p.1.length) 1 (reverse 1 self fun _ _ => by omega) (natConst 0) ?_ ?_
    fun l _ => by simp
  · refine congr h (fun _ h => h) fun l _ => ?_
    rw [List.foldl_reverse]
    rfl
  · have hb : ∀ p : List Bool × ℕ × Bool, p.2.1 < 2 ^ p.1.length → ∀ a, a ≤ p.2.1 + p.2.1 + 1 →
        a < 2 ^ (2 * (p.1.length + 1)) := fun p hp a ha => by
      have h1 : 2 ^ (p.1.length + 1) ≤ 2 ^ (2 * (p.1.length + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h1
      omega
    have h1 : Computes (Layout.bool.list.prod (Layout.nat.prod .bool)) .nat
      (fun p : List Bool × ℕ × Bool => p.2.1) (fun p => p.2.1 < 2 ^ p.1.length) (fun p => p.1.length)
      fun _ => 0 := fst (snd self)
    refine add 2 (add 2 h1 h1 (fun p hp => hb p hp _ (by omega)) fun p hp => hb p hp _ (by omega))
      (toNat (snd (snd self))) (fun p hp => hb p hp _ (by omega)) fun p hp => hb p hp _ ?_
    have := Bool.toNat_le p.2.2
    omega
  · intro l _ l₁ y l₂ h
    have h2 : l = l₂.reverse ++ y :: l₁.reverse := by
      have := congrArg List.reverse h
      simpa using this
    have h3 := number_lt l₁.reverse
    have h4 : l₁.foldl (fun a b => a + a + b.toNat) 0 = number l₁.reverse := by
      rw [number, List.foldr_reverse]
    change l₁.foldl (fun a b => a + a + b.toNat) 0 < 2 ^ l.length
    rw [h4]
    refine h3.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [h2]
    simp only [List.length_append, List.length_reverse, List.length_cons]
    omega

/-! ## Partners -/

/-- The first entry at which the partial sum, which starts with `a`, satisfies `p`. -/
def pick {α : Type*} (p : ℕ → Bool) (amt : α → ℕ) : ℕ → List α → Option α
  | _, [] => none
  | a, u :: l => if p (a + amt u) then some u else pick p amt (a + amt u) l

theorem pick_eq_findIdx {α : Type*} [BEq α] [LawfulBEq α] (p : ℕ → Bool) (amt : α → ℕ) (l : List α)
    (hl : l.Nodup) (a : ℕ) :
    l[l.findIdx fun u => p (a + ((l.take (l.idxOf u + 1)).map amt).sum)]? = pick p amt a l := by
  induction l generalizing a with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨hu, hl⟩ := List.nodup_cons.mp hl
    rw [List.findIdx_cons, pick]
    simp only [List.idxOf_cons_self, Nat.zero_add, List.take_succ_cons, List.take_zero, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases h : p (a + amt u) = true
    · simp [h]
    · rw [Bool.not_eq_true] at h
      simp only [h, List.getElem?_cons_succ, Bool.false_eq_true, ite_false]
      rw [← ih hl]
      congr 1
      have : ∀ l' : List α, (∀ v ∈ l', v ∈ l) →
          l'.findIdx (fun v => p (a + (amt u + ((l.take ((u :: l).idxOf v)).map amt).sum))) =
          l'.findIdx fun v => p (a + amt u + ((l.take (l.idxOf v + 1)).map amt).sum) := by
        intro l' h'
        induction l' with
        | nil => rfl
        | cons v l' ih' =>
          have hv := h' v List.mem_cons_self
          have hne : u ≠ v := fun h => hu (h ▸ hv)
          rw [List.findIdx_cons, List.findIdx_cons, ih' fun v hv => h' v (List.mem_cons_of_mem _ hv),
            List.idxOf_cons_ne _ hne, Nat.add_assoc a]
      exact this l fun _ h => h

/-- Entries that are zero can be left out. -/
theorem pick_filter {α : Type*} (p : ℕ → Bool) (amt : α → ℕ) (l : List α) (a : ℕ) (ha : p a = false) :
    pick p amt a (l.filter fun u => decide (amt u ≠ 0)) = pick p amt a l := by
  induction l generalizing a with
  | nil => rfl
  | cons u l ih =>
    by_cases h : amt u = 0
    · rw [List.filter_cons_of_neg (by simpa using h), ih a ha, pick, h, Nat.add_zero, ha]
      simp
    · rw [List.filter_cons_of_pos (by simpa using h), pick, pick]
      split_ifs with h'
      · rfl
      · exact ih _ (by simpa using h')

theorem pick_map {α γ : Type*} (p : ℕ → Bool) (g : γ → α) (amt : α → ℕ) (l : List γ) (a : ℕ) :
    pick p amt a (l.map g) = (pick p (fun u => amt (g u)) a l).map g := by
  induction l generalizing a with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons, pick, pick]
    split_ifs
    · rfl
    · exact ih _

/-- One pass of the search in a row. The state tells whether the entry was found, the entry, and the partial
sum. The sum has to exceed `t / 2^q`. -/
def scanStep (t q : ℕ) (s : Bool × ℕ × ℕ) (a : ℕ × ℕ) : Bool × ℕ × ℕ :=
  if s.1 then s else
    if decide (t < (s.2.2 + a.2) * 2 ^ q) then (true, a.1, s.2.2 + a.2) else (false, s.2.1, s.2.2 + a.2)

/-- The first entry of a row at which the partial sum exceeds `t / 2^q`, or `v` if there is none. -/
def scan (row : List (ℕ × ℕ)) (t q v : ℕ) : ℕ := (row.foldl (scanStep t q) (false, v, 0)).2.1

theorem scan_found (row : List (ℕ × ℕ)) (t q u a : ℕ) :
    row.foldl (scanStep t q) (true, u, a) = (true, u, a) := by
  induction row with
  | nil => rfl
  | cons b row ih => rw [List.foldl_cons, scanStep, ite_eq_left rfl, ih]

theorem scan_eq (row : List (ℕ × ℕ)) (t q v a : ℕ) :
    (row.foldl (scanStep t q) (false, v, a)).2.1 =
      ((pick (fun a => decide (t < a * 2 ^ q)) Prod.snd a row).map Prod.fst).getD v := by
  induction row generalizing a with
  | nil => rfl
  | cons b row ih =>
    rw [List.foldl_cons, scanStep, ite_eq_right (by simp), pick]
    by_cases h : decide (t < (a + b.2) * 2 ^ q) = true
    · rw [ite_eq_left h, ite_eq_left h, scan_found]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, ih]

theorem scan_sum_le (row : List (ℕ × ℕ)) (t q v : ℕ) :
    (row.foldl (scanStep t q) (false, v, 0)).2.2 ≤ (row.map Prod.snd).sum := by
  induction row using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton row b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h : ∀ s : Bool × ℕ × ℕ, (scanStep t q s b).2.2 ≤ s.2.2 + b.2 := fun s => by
      unfold scanStep
      split_ifs
      · exact Nat.le_add_right _ _
      · exact le_rfl
      · exact le_rfl
    exact (h _).trans (Nat.add_le_add_right ih _)

/-- A row is the list of its nonzero entries. -/
theorem row_eq {n : ℕ} {row : List (ℕ × ℕ)} (h1 : (row.map Prod.fst).Pairwise (· < ·))
    (h2 : ∀ a ∈ row, a.1 < n ∧ 0 < a.2) :
    row = ((List.finRange n).filter fun u : Fin n => decide (weightAt row u ≠ 0)).map
      fun u : Fin n => ((u : ℕ), weightAt row u) := by
  have h1' : row.Pairwise fun a b => a.1 < b.1 := List.pairwise_map.mp h1
  -- Every entry is the only one with its key.
  have hkey : ∀ a ∈ row, weightAt row a.1 = a.2 := by
    clear h2 h1
    induction row with
    | nil => intro a ha; simp at ha
    | cons b row ih =>
      obtain ⟨hb, hrow⟩ := List.pairwise_cons.mp h1'
      have hzero : ∀ k, (∀ c ∈ row, c.1 ≠ k) → weightAt row k = 0 := fun k hk => by
        have : row.filter (fun a => decide (a.1 = k)) = [] :=
          List.filter_eq_nil_iff.mpr fun c hc => by simpa using hk c hc
        simp [weightAt, this]
      have hcons : ∀ k, weightAt (b :: row) k = (if b.1 = k then b.2 else 0) + weightAt row k := fun k => by
        have := weightAt_append [b] row k
        rw [List.singleton_append] at this
        rw [this]
        congr 1
        by_cases h : b.1 = k <;> simp [weightAt, h]
      intro a ha
      rw [hcons]
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [ite_eq_left rfl, hzero _ fun c hc => (hb c hc).ne', Nat.add_zero]
      · rw [ite_eq_right (hb a ha).ne, Nat.zero_add]
        exact ih hrow a ha
  have hne : ∀ k, weightAt row k ≠ 0 → ∃ a ∈ row, a.1 = k := fun k hk => by
    by_contra h
    push Not at h
    have : row.filter (fun a => decide (a.1 = k)) = [] :=
      List.filter_eq_nil_iff.mpr fun c hc => by simpa using h c hc
    exact hk (by simp [weightAt, this])
  have : Std.Irrefl fun a b : ℕ × ℕ => a.1 < b.1 := ⟨fun a => lt_irrefl a.1⟩
  have : Std.Asymm fun a b : ℕ × ℕ => a.1 < b.1 := ⟨fun a b => lt_asymm⟩
  refine h1'.eq_of_mem_iff ?_ fun a => ?_
  · refine List.pairwise_map.mpr (List.Pairwise.filter _ ?_)
    exact (List.pairwise_lt_finRange n).imp fun h => h
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · intro ha
      refine ⟨⟨a.1, (h2 a ha).1⟩, ?_, ?_⟩
      · dsimp only
        rw [hkey a ha]
        exact (h2 a ha).2.ne'
      · dsimp only
        rw [hkey a ha]
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨a, ha, hau⟩ := hne u hu
      rw [← hau, hkey a ha]
      exact ha

/-- A row with the entries that satisfy `m` first. -/
def markedFirst (m : ℕ → Bool) (row : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (row.filter fun a => m a.1) ++ row.filter fun a => !m a.1

/-- The search in a stored row finds the same entry as the search in the list of all vertices. -/
theorem scan_markedFirst {n : ℕ} [BEq (Fin n)] [LawfulBEq (Fin n)] {row : List (ℕ × ℕ)} (h1 : (row.map Prod.fst).Pairwise (· < ·))
    (h2 : ∀ a ∈ row, a.1 < n ∧ 0 < a.2) (m : ℕ → Bool) (t q : ℕ) (v : Fin n) :
    let all := ((List.finRange n).filter fun u : Fin n => m u) ++
      (List.finRange n).filter fun u : Fin n => !m u
    scan (markedFirst m row) t q v = (((all[all.findIdx fun u => decide (t <
      ((all.take (all.idxOf u + 1)).map fun u : Fin n => weightAt row u).sum * 2 ^ q)]?).getD v : Fin n) : ℕ) := by
  intro all
  have hnodup : all.Nodup := by
    refine List.Nodup.append ((List.nodup_finRange n).filter _) ((List.nodup_finRange n).filter _) ?_
    intro u hu hu'
    have h3 := (List.mem_filter.mp hu).2
    have h4 := (List.mem_filter.mp hu').2
    simp [h3] at h4
  have h3 := pick_eq_findIdx (fun a => decide (t < a * 2 ^ q)) (fun u : Fin n => weightAt row u) all hnodup 0
  simp only [Nat.zero_add] at h3
  rw [h3, ← pick_filter _ _ _ _ (by simp)]
  have h4 : markedFirst m row = (all.filter fun u : Fin n => decide (weightAt row u ≠ 0)).map
      fun u : Fin n => ((u : ℕ), weightAt row u) := by
    have h5 : ∀ m' : ℕ → Bool, row.filter (fun a => m' a.1) =
        (((List.finRange n).filter fun u : Fin n => m' u).filter fun u : Fin n =>
          decide (weightAt row u ≠ 0)).map fun u : Fin n => ((u : ℕ), weightAt row u) := fun m' => by
      conv_lhs => rw [row_eq h1 h2]
      rw [List.filter_map, List.filter_filter, List.filter_filter]
      congr 1
      refine List.filter_congr fun u _ => ?_
      exact Bool.and_comm _ _
    rw [markedFirst, h5 m, h5 fun a => !m a, List.filter_append, List.map_append]
  rw [scan, scan_eq, h4, pick_map]
  cases pick (fun a => decide (t < a * 2 ^ q)) (fun u : Fin n => weightAt row u) 0
    (all.filter fun u : Fin n => decide (weightAt row u ≠ 0)) <;> rfl

theorem computes_scan : Computes ((Layout.nat.prod .nat).list.prod (Layout.nat.prod (Layout.nat.prod .nat)))
    .nat (fun x : List (ℕ × ℕ) × ℕ × ℕ × ℕ => scan x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => True)
    (fun x => x.2.2.1 + Nat.size (x.1.map Prod.snd).sum) fun x => x.1.length := by
  let d : (List (ℕ × ℕ) × ℕ × ℕ × ℕ) × (Bool × ℕ × ℕ) × (ℕ × ℕ) → Prop := fun p =>
    p.2.1.2.2 + p.2.2.2 ≤ (p.1.1.map Prod.snd).sum
  refine fst (snd (fold (S := Layout.bool.prod (Layout.nat.prod .nat)) (B := Layout.nat.prod .nat)
    (l := fun x : List (ℕ × ℕ) × ℕ × ℕ × ℕ => x.1) (i := fun x => (false, x.2.2.2, 0))
    (f := fun p => scanStep p.1.2.1 p.1.2.2.1 p.2.1 p.2.2) (d := d) (u := fun _ => 0) 1 (fst self)
    (pair (boolConst false) (pair (snd (snd (snd self))) (natConst 0))) ?_ ?_ fun x _ => by simp))
  · have hs := fst (snd (self (A := ((Layout.nat.prod .nat).list.prod (Layout.nat.prod (Layout.nat.prod .nat))).prod
      ((Layout.bool.prod (Layout.nat.prod .nat)).prod (Layout.nat.prod .nat))) (dom := d)
      (size := fun p => p.1.2.2.1 + Nat.size (p.1.1.map Prod.snd).sum) (T := fun _ => 0)))
    have hx := fst (self (A := ((Layout.nat.prod .nat).list.prod (Layout.nat.prod (Layout.nat.prod .nat))).prod
      ((Layout.bool.prod (Layout.nat.prod .nat)).prod (Layout.nat.prod .nat))) (dom := d)
      (size := fun p => p.1.2.2.1 + Nat.size (p.1.1.map Prod.snd).sum) (T := fun _ => 0))
    have ha := snd (snd (self (A := ((Layout.nat.prod .nat).list.prod (Layout.nat.prod (Layout.nat.prod .nat))).prod
      ((Layout.bool.prod (Layout.nat.prod .nat)).prod (Layout.nat.prod .nat))) (dom := d)
      (size := fun p => p.1.2.2.1 + Nat.size (p.1.1.map Prod.snd).sum) (T := fun _ => 0)))
    have hb : ∀ p, d p → ∀ a, a ≤ p.2.1.2.2 + p.2.2.2 →
        a < 2 ^ (1 * (p.1.2.2.1 + Nat.size (p.1.1.map Prod.snd).sum + 1)) := fun p hp a h =>
      Nat.size_le.1 ((Nat.size_le_size (h.trans hp)).trans (by omega))
    have hsum := add 1 (snd (snd hs)) (snd ha) (fun p hp => hb p hp _ (Nat.le_add_right _ _))
      fun p hp => hb p hp _ (Nat.le_add_left _ _)
    exact ite' (fst hs) hs (ite' (lt (fst (snd hx)) (shl 1 hsum (fst (snd (snd hx)))
      (fun p hp => hb p hp _ le_rfl) fun p _ => by omega)) (pair (boolConst true) (pair (fst ha) hsum))
      (pair (boolConst false) (pair (fst (snd hs)) hsum)))
  · intro x _ l₁ y l₂ h
    have h1 := scan_sum_le l₁ x.2.1 x.2.2.1 x.2.2.2
    change (l₁.foldl (scanStep x.2.1 x.2.2.1) (false, x.2.2.2, 0)).2.2 + y.2 ≤ (x.1.map Prod.snd).sum
    rw [h]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega

end TreeProgram

end MinCostFlowRandomizedNearLinear
