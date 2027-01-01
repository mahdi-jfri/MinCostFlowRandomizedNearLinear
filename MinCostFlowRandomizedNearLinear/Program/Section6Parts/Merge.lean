module

public import MinCostFlowRandomizedNearLinear.Paper.Section6.Lemma6_3
public import MinCostFlowRandomizedNearLinear.Program.Data
public import MinCostFlowRandomizedNearLinear.Program.SearchTree

/-!
# The program for the column trees: the function and its arithmetic

One heap holds the nodes without a parent of all columns. The key of a node consists of its column, its
mass and its number, from the highest to the lowest bits. So the two least keys belong to the first column
that is not finished. If both nodes are in this column, they have the least masses, and they get a common
parent. If not, the first node is a root. The entries of the output are collected in a second search tree,
whose keys are the numbers of the nodes.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace ColumnTrees

/-- A node without a parent: its column, its mass in multiples of `2^(-128 h)`, its number, and the row if
the node is a leaf. -/
abbrev Item : Type := ℕ × ℕ × ℕ × Option ℕ

/-- An entry of the output: the column, the parent, the row and the exponent. -/
abbrev Rec : Type := ℕ × Option ℕ × Option ℕ × ℕ

/-- The heap, the finished entries of the output with their numbers, and the next number. -/
abbrev State : Type := List (ℕ × Item) × List (ℕ × Rec) × ℕ

/-- The key of a node in the heap. The number of the node is in the lowest bits. -/
def key (h : ℕ) (a : Item) : ℕ := (a.1 * 2 ^ (128 * h) + a.2.1) * 2 ^ (4 * h) + a.2.2.1

/-- The exponent `e` of `p_x = 2^-e` for the mass `m / 2^(128 h)`. -/
def expo (h m : ℕ) : ℕ := 64 * h - (Nat.size (m - 1) + 1) / 2

/-- The entry of the output for a node with the parent `par`. -/
def record (h : ℕ) (a : Item) (par : Option ℕ) : Rec := (a.1, par, a.2.2.2, expo h a.2.1)

/-- The least key of a heap with its node. -/
def top (H : List (ℕ × Item)) : ℕ × Item := H.head?.getD (0, 0, 0, 0, none)

/-- The heap without its least key. -/
def rest (H : List (ℕ × Item)) : List (ℕ × Item) := keyedErase H (top H).1

/-- The two nodes with the least keys exist and are in the same column. -/
def same (H : List (ℕ × Item)) : Bool :=
  (rest H).head?.isSome && decide ((top (rest H)).2.1 = (top H).2.1)

/-- The common parent with the number `c` of the two nodes with the least keys. -/
def parent (H : List (ℕ × Item)) (c : ℕ) : Item :=
  ((top H).2.1, (top H).2.2.1 + (top (rest H)).2.2.1, c, none)

/-- Give the two nodes with the least keys a common parent. -/
def mergeTop (h : ℕ) (s : State) : State :=
  (keyedInsert (rest (rest s.1)) (key h (parent s.1 s.2.2)) (parent s.1 s.2.2),
    keyedInsert (keyedInsert s.2.1 (top s.1).2.2.2.1 (record h (top s.1).2 (some s.2.2)))
      (top (rest s.1)).2.2.2.1 (record h (top (rest s.1)).2 (some s.2.2)),
    s.2.2 + 1)

/-- The node with the least key is a root. -/
def popRoot (h : ℕ) (s : State) : State :=
  (rest s.1, keyedInsert s.2.1 (top s.1).2.2.2.1 (record h (top s.1).2 none), s.2.2)

/-- One step. -/
def step (h : ℕ) (s : State) : State := if same s.1 then mergeTop h s else popRoot h s

/-- A nonzero entry `±2^-e` of the matrix: its column, the exponent `e`, and its row. -/
abbrev Entry : Type := ℕ × ℕ × ℕ

/-- The leaf of an entry, with the number `c`. -/
def leafItem (h : ℕ) (x : Entry) (c : ℕ) : Item := (x.1, 2 ^ (128 * h - 2 * x.2.1), c, some x.2.2)

/-- Put the leaf of an entry into the heap. -/
def leafStep (h : ℕ) (s : List (ℕ × Item) × ℕ) (x : Entry) : List (ℕ × Item) × ℕ :=
  (keyedInsert s.1 (key h (leafItem h x s.2)) (leafItem h x s.2), s.2 + 1)

/-- The heap with all leaves. -/
def leafRun (h : ℕ) (E : List Entry) : List (ℕ × Item) × ℕ := E.foldl (leafStep h) ([], 0)

/-- The state after all steps. Every step makes the heap smaller by one node, so there is one step for
every entry. -/
def run (h : ℕ) (E : List Entry) : State :=
  E.foldl (fun s _ => step h s) ((leafRun h E).1, [], (leafRun h E).2)

/-- The nonzero entries of row `i`. -/
def rowEntries (M : SparseRows) (i : ℕ) : List Entry :=
  (M[i]?.getD []).map fun a => (a.1, a.2.2, i)

/-- The nonzero entries of the matrix. -/
def entries (M : SparseRows) : List Entry := ((List.range M.length).map (rowEntries M)).flatten

/-- The output. If `h = 0` or `L = 0`, then the matrix is zero. -/
def out (x : ℕ × ℕ × SparseRows × ℕ) : List Rec :=
  if x.1 = 0 ∨ x.2.1 = 0 then [] else (run x.1 (entries x.2.2.1)).2.1.map Prod.snd

/-! ## Sorted lists -/

section Keyed

variable {V : Type*}

theorem keyed_tail {p : ℕ × V} {l : List (ℕ × V)} (h : IsKeyed (p :: l)) : IsKeyed l :=
  (List.pairwise_cons.1 h).2

theorem keyedErase_cons {p : ℕ × V} {l : List (ℕ × V)} (h : IsKeyed (p :: l)) :
    keyedErase (p :: l) p.1 = l := by
  unfold keyedErase
  rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
  intro a ha
  have := (List.pairwise_cons.1 h).1 a ha
  exact decide_eq_true (by omega)

theorem mem_insert {l : List (ℕ × V)} {k : ℕ} {v : V} {a : ℕ × V} :
    a ∈ keyedInsert l k v ↔ a = (k, v) ∨ a ∈ l ∧ a.1 ≠ k := by
  simp only [keyedInsert, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩)
    · exact .inr ⟨h1, by omega⟩
    · exact .inl h
    · exact .inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .inr (.inl h)
    · rcases Nat.lt_or_gt_of_ne h2 with h2 | h2
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inr ⟨h1, h2⟩)

theorem keyed_insert {l : List (ℕ × V)} (h : IsKeyed l) (k : ℕ) (v : V) :
    IsKeyed (keyedInsert l k v) := by
  unfold keyedInsert IsKeyed
  rw [List.pairwise_append]
  refine ⟨h.filter _, List.pairwise_cons.2 ⟨fun a ha => ?_, h.filter _⟩, fun a ha b hb => ?_⟩
  · simpa using (List.mem_filter.1 ha).2
  · have h1 : a.1 < k := by simpa using (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · have h2 : k < b.1 := by simpa using (List.mem_filter.1 hb).2
      omega

theorem insert_perm {l : List (ℕ × V)} {k : ℕ} (v : V) (h : ∀ a ∈ l, a.1 ≠ k) :
    (keyedInsert l k v).Perm ((k, v) :: l) := by
  unfold keyedInsert
  refine List.perm_middle.trans (.cons _ ?_)
  have h1 : (l.filter fun a => k < a.1) = l.filter fun a => !decide (a.1 < k) := by
    refine List.filter_congr fun a ha => ?_
    have := h a ha
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  rw [h1]
  exact List.filter_append_perm _ _

theorem length_insert {l : List (ℕ × V)} {k : ℕ} (v : V) (h : ∀ a ∈ l, a.1 ≠ k) :
    (keyedInsert l k v).length = l.length + 1 :=
  (insert_perm v h).length_eq

/-- A sorted list of `n` numbers below `n` is `0, …, n - 1`. -/
theorem keys_eq {l : List (ℕ × V)} (h : IsKeyed l) (hl : ∀ a ∈ l, a.1 < l.length) (n : ℕ)
    (hn : n < l.length) : l[n].1 = n := by
  have h1 : l.map Prod.fst = List.range l.length := by
    have hs : (l.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.2 h
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h h'.asymm) hs
      List.pairwise_lt_range ?_
    have hnd : (l.map Prod.fst).Nodup := hs.imp fun h => Nat.ne_of_lt h
    refine (List.subperm_of_subset hnd fun x hx => ?_).perm_of_length_le (by simp)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (hl a ha)
  have h2 : (l.map Prod.fst)[n]'(by simpa using hn) = n := by simp [h1]
  simpa using h2

end Keyed

/-! ## Keys -/

/-- The mass and the number of the node fit into their parts of the key. -/
structure Small (h : ℕ) (a : Item) : Prop where
  mass : a.2.1 < 2 ^ (128 * h)
  num : a.2.2.1 < 2 ^ (4 * h)

theorem digit_le {P a b m m' : ℕ} (hm' : m' < P) (h : a * P + m ≤ b * P + m') : a ≤ b := by
  by_contra hc
  have h1 := Nat.mul_le_mul_right P (Nat.succ_le_of_lt (not_le.1 hc))
  rw [Nat.succ_mul] at h1
  omega

/-- Keys are compared by the column first. -/
theorem col_le {h : ℕ} {a b : Item} (hb : Small h b) (hab : key h a ≤ key h b) : a.1 ≤ b.1 :=
  digit_le hb.mass (digit_le hb.num hab)

/-- In one column, keys are compared by the mass first. -/
theorem mass_le {h : ℕ} {a b : Item} (hb : Small h b) (hab : key h a ≤ key h b) (hc : a.1 = b.1) :
    a.2.1 ≤ b.2.1 := by
  have h1 := digit_le hb.num hab
  rw [hc] at h1
  omega

/-- Different numbers give different keys. -/
theorem num_eq {h : ℕ} {a b : Item} (ha : a.2.2.1 < 2 ^ (4 * h)) (hb : b.2.2.1 < 2 ^ (4 * h))
    (hab : key h a = key h b) :
    a.2.2.1 = b.2.2.1 := by
  have h1 := digit_le hb hab.le
  have h2 := digit_le ha hab.ge
  have h3 := le_antisymm h1 h2
  unfold key at hab
  rw [h3] at hab
  omega

/-! ## The exponent -/

/-- `m ≤ 4^e` holds exactly if `e` is at least half the number of binary digits of `m - 1`. -/
theorem le_four_pow {m e : ℕ} (hm : 0 < m) : m ≤ 4 ^ e ↔ (Nat.size (m - 1) + 1) / 2 ≤ e := by
  have h1 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by rw [pow_mul]; norm_num
  have h2 : m ≤ 2 ^ (2 * e) ↔ m - 1 < 2 ^ (2 * e) := by
    have : 0 < 2 ^ (2 * e) := by positivity
    omega
  rw [h1, h2, ← Nat.size_le]
  omega

/-- The exponent of `p_x`, by a comparison of the mass with powers of four. -/
theorem up_sqrt_eq {h m : ℕ} {x : ℝ} (hm : 0 < m) (hm' : m < 2 ^ (128 * h))
    (hx : (m : ℝ) = x * 2 ^ (128 * h)) : up √x = (2 ^ expo h m)⁻¹ := by
  set e := (Nat.size (m - 1) + 1) / 2 with he
  have hP : (2 : ℝ) ^ (128 * h) = (2 ^ (64 * h)) ^ 2 := by rw [← pow_mul]; congr 1; ring
  have heh : e ≤ 64 * h := (le_four_pow hm).1 (by
    refine hm'.le.trans (le_of_eq ?_)
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    congr 1
    ring)
  have hx0 : 0 < x := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    rw [hx] at this
    exact pos_of_mul_pos_left this (by positivity)
  have hval : ((2 : ℝ) ^ expo h m)⁻¹ = 2 ^ e / 2 ^ (64 * h) := by
    unfold expo
    rw [← he, pow_sub₀ _ two_ne_zero heh]
    field_simp
  -- `x ≤ (2^a / 2^(64 h))²` means `m ≤ 4^a`
  have hiff : ∀ a : ℕ, x ≤ (2 ^ a / 2 ^ (64 * h)) ^ 2 ↔ m ≤ 4 ^ a := by
    intro a
    rw [div_pow, ← hP, le_div_iff₀ (by positivity), ← hx, ← pow_mul, mul_comm a, pow_mul]
    norm_num
    exact_mod_cast Iff.rfl
  rw [hval]
  refine le_antisymm (Lemma6_3.up_le ⟨(e : ℤ) - (64 * h : ℕ), ?_⟩ ?_) ?_
  · rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  · exact Real.sqrt_le_iff.2 ⟨by positivity, (hiff e).2 ((le_four_pow hm).2 le_rfl)⟩
  · by_contra hlt
    have hlt := not_le.1 hlt
    have hs : 0 < √x := Real.sqrt_pos.2 hx0
    have hup : up √x = 2 ^ Int.clog 2 √x := ite_eq_right (not_le.2 hs)
    set k := Int.clog 2 √x
    have hxk : x ≤ ((2 : ℝ) ^ k) ^ 2 := by
      have h1 := Lemma6_3.le_up √x
      rw [hup] at h1
      exact (Real.sqrt_le_left (by positivity)).1 h1
    rw [hup, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero,
      zpow_lt_zpow_iff_right₀ one_lt_two] at hlt
    -- the next smaller power is too small
    have hpos : 0 < e := by
      by_contra h0
      have h0 : e = 0 := by omega
      have h1 : (2 : ℝ) ^ k ≤ 2 ^ (-((64 * h : ℕ) : ℤ) - 1) := by
        refine zpow_le_zpow_right₀ one_le_two ?_
        rw [h0] at hlt
        push_cast at hlt ⊢
        omega
      have h2 : x ≤ (2 ^ 0 / 2 ^ (64 * h)) ^ 2 / 4 := by
        refine hxk.trans ((pow_le_pow_left₀ (by positivity) h1 2).trans (le_of_eq ?_))
        rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast]
        ring
      have h3 : (m : ℝ) ≤ 1 / 4 := by
        rw [hx]
        refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
        rw [hP]
        field_simp
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ (e - 1) / 2 ^ (64 * h) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero]
      refine zpow_le_zpow_right₀ one_le_two ?_
      push_cast [Nat.cast_sub (Nat.succ_le_of_lt hpos)] at hlt ⊢
      omega
    have h2 := (le_four_pow hm).1 ((hiff (e - 1)).1
      (hxk.trans (pow_le_pow_left₀ (by positivity) h1 2)))
    omega

end ColumnTrees

end MinCostFlowRandomizedNearLinear
