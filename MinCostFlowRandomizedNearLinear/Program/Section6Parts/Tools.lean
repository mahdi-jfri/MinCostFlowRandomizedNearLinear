module

public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.Trees

/-!
# The program for the column trees: tools for programs with `O(h)` word operations
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace ColumnTrees

variable {X Y Z V : Type*} {A : Layout X} {B : Layout Y} {C : Layout Z} {dom : X → Prop} {size : X → ℕ}

/-! ## Building programs with `O(size)` word operations -/

theorem size_le_of_le {n a : ℕ} (h : n ≤ 2 ^ a) : Nat.size n ≤ a + 1 :=
  Nat.size_le.2 (h.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self a)))

theorem le_mul_add_one (K n : ℕ) : K * n ≤ K * (n + 1) := Nat.mul_le_mul_left K (Nat.le_succ n)

/-- Use the result of `F` in a program for `G`, when size and time are linear in `size`. -/
theorem log_op {F : X → Y} {G : Y → Z} {dom' : Y → Prop} {sz tm : Y → ℕ}
    (hG : Computes B C G dom' sz tm) (hF : TreeLog A B F dom size) (hdom : ∀ x, dom x → dom' (F x))
    (K : ℕ) (hsz : ∀ x, dom x → sz (F x) ≤ K * (size x + 1))
    (htm : ∀ x, dom x → tm (F x) ≤ K * (size x + 1)) :
    TreeLog A C (fun x => G (F x)) dom size := by
  have h1 : ∀ n, n ≤ (K + 1) * (n + 1) := fun n =>
    (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
  have h2 : ∀ n, K * (n + 1) + (n + 1) = (K + 1) * (n + 1) := fun n => by ring
  have h3 : TreeLog A B F dom size := hF
  have h4 := Computes.comp hG (h3.weaken (size' := fun x => (K + 1) * (size x + 1))
    (time' := size) 1 (fun _ h => h) (fun _ _ => rfl) (fun x _ => by have := h1 (size x); omega)
    fun _ _ => by omega) hdom fun x hx => by have := hsz x hx; have := h2 (size x); omega
  refine h4.weaken (K + 1) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_rfl) fun x hx => ?_
  have := htm x hx
  have := h2 (size x)
  omega

theorem log_pair {F : X → Y} {G : X → Z} (hF : TreeLog A B F dom size) (hG : TreeLog A C G dom size) :
    TreeLog A (B.prod C) (fun x => (F x, G x)) dom size :=
  (Computes.pair hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

/-- A program with `O(1)` word operations after another program. -/
theorem log_fast {F : X → Y} {G : Y → Z} {dom' : Y → Prop} (hG : TreeFast B C G dom' fun _ => 0)
    (hF : TreeLog A B F dom size) (hdom : ∀ x, dom x → dom' (F x)) :
    TreeLog A C (fun x => G (F x)) dom size :=
  log_op hG hF hdom 0 (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem log_fst {F : X → Y × Z} (hF : TreeLog A (B.prod C) F dom size) :
    TreeLog A B (fun x => (F x).1) dom size :=
  log_fast (TreeFast.id (B.prod C) (fun _ => True) fun _ => 0).fst hF fun _ _ => trivial

theorem log_snd {F : X → Y × Z} (hF : TreeLog A (B.prod C) F dom size) :
    TreeLog A C (fun x => (F x).2) dom size :=
  log_fast (TreeFast.id (B.prod C) (fun _ => True) fun _ => 0).snd hF fun _ _ => trivial

theorem log_ite {c : X → Bool} {F G : X → Y} (hc : TreeLog A .bool c dom size)
    (hF : TreeLog A B F (fun x => dom x ∧ c x = true) size)
    (hG : TreeLog A B G (fun x => dom x ∧ c x = false) size) :
    TreeLog A B (fun x => if c x then F x else G x) dom size :=
  (Computes.ite hc hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

theorem log_sub {F : X → Y} {dom' : X → Prop} (hF : TreeLog A B F dom size)
    (h : ∀ x, dom' x → dom x) : TreeLog A B F dom' size :=
  hF.mono h fun _ _ => rfl

theorem log_some {F : X → Y} (hF : TreeLog A B F dom size) :
    TreeLog A B.option (fun x => some (F x)) dom size :=
  log_fast (TreeFast.id B (fun _ => True) fun _ => 0).some hF fun _ _ => trivial

theorem log_isSome {F : X → Option Y} (hF : TreeLog A B.option F dom size) :
    TreeLog A .bool (fun x => (F x).isSome) dom size :=
  log_fast (B := B.option) (C := .bool) (G := Option.isSome) (dom' := fun _ => True)
    (Computes.rewire _ (fun _ => Fin.last B.words) fun x v s _ hs => by
      have h1 : v (Fin.last B.words) = if x.isSome then 1 else 0 := hs.1
      change v (Fin.last B.words) = x.isSome.toNat
      rw [h1]
      cases x <;> rfl) hF fun _ _ => trivial

theorem log_getD {F : X → Option Y} (y : Y) (hF : TreeLog A B.option F dom size)
    (h : ∀ x, dom x → F x ≠ none) : TreeLog A B (fun x => (F x).getD y) dom size :=
  log_fast (B := B.option) (C := B) (G := fun o => o.getD y) (dom' := fun o => o ≠ none)
    (Computes.rewire _ (fun i => i.castSucc) fun x v s hx hs => by
      cases x with
      | none => exact absurd rfl hx
      | some z => exact hs.2 z rfl) hF h

/-! ## Numbers with `O(size)` bits -/

/-- The number `F` can be computed in `O(size)` word operations and has at most `K (size + 1)` bits. -/
structure Num (A : Layout X) (F : X → ℕ) (dom : X → Prop) (size : X → ℕ) (K : ℕ) : Prop where
  prog : TreeLog A .nat F dom size
  le : ∀ x, dom x → F x ≤ 2 ^ (K * (size x + 1))

namespace Num

variable {F G : X → ℕ} {K K' : ℕ}

theorem size_le (hF : Num A F dom size K) {x : X} (hx : dom x) :
    Nat.size (F x) ≤ (K + 1) * (size x + 1) := by
  have h1 := size_le_of_le (hF.le x hx)
  have h2 : (K + 1) * (size x + 1) = K * (size x + 1) + (size x + 1) := by ring
  omega

theorem const (n : ℕ) : Num A (fun _ => n) dom size n where
  prog := (TreeFast.natConst n).log
  le _ _ := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right Nat.two_pos
    (Nat.le_mul_of_pos_right n (Nat.succ_pos _)))

theorem congr (hF : Num A F dom size K) (h : ∀ x, dom x → G x = F x) : Num A G dom size K :=
  ⟨hF.prog.mono (fun _ h => h) h, fun x hx => h x hx ▸ hF.le x hx⟩

/-- Two numbers together have `O(size)` bits. -/
theorem pair_size (hF : Num A F dom size K) (hG : Num A G dom size K') {x : X} (hx : dom x) :
    Nat.size (F x) + Nat.size (G x) ≤ (K + K' + 2) * (size x + 1) := by
  have h1 := hF.size_le hx
  have h2 := hG.size_le hx
  have h3 : (K + K' + 2) * (size x + 1) = (K + 1) * (size x + 1) + (K' + 1) * (size x + 1) := by ring
  omega

theorem add (hF : Num A F dom size K) (hG : Num A G dom size K') :
    Num A (fun x => F x + G x) dom size (K + K' + 1) where
  prog := log_op (F := fun x => (F x, G x)) computes_add (log_pair hF.prog hG.prog) (fun _ _ => trivial)
    (K + K' + 2) (fun x hx => hF.pair_size hG hx) fun _ _ => Nat.zero_le _
  le x hx := by
    have h1 := (hF.le x hx).trans (Nat.pow_le_pow_right Nat.two_pos
      (Nat.mul_le_mul_right (size x + 1) (Nat.le_add_right K K')))
    have h2 := (hG.le x hx).trans (Nat.pow_le_pow_right Nat.two_pos
      (Nat.mul_le_mul_right (size x + 1) (Nat.le_add_left K' K)))
    have h3 : 2 ^ ((K + K') * (size x + 1) + 1) ≤ 2 ^ ((K + K' + 1) * (size x + 1)) := by
      refine Nat.pow_le_pow_right Nat.two_pos ?_
      have : (K + K' + 1) * (size x + 1) = (K + K') * (size x + 1) + (size x + 1) := by ring
      omega
    rw [pow_succ] at h3
    omega

theorem sub (hF : Num A F dom size K) (hG : Num A G dom size K') :
    Num A (fun x => F x - G x) dom size K where
  prog := log_op (F := fun x => (F x, G x)) computes_sub (log_pair hF.prog hG.prog) (fun _ _ => trivial)
    (K + K' + 2) (fun _ hx => hF.pair_size hG hx) fun _ _ => Nat.zero_le _
  le x hx := (Nat.sub_le _ _).trans (hF.le x hx)

/-- A shift by a number that is linear in `size`. -/
theorem shl (hF : Num A F dom size K) (hG : Num A G dom size K') (J : ℕ)
    (hJ : ∀ x, dom x → G x ≤ J * (size x + 1)) : Num A (fun x => F x * 2 ^ G x) dom size (K + J) where
  prog := log_op (F := fun x => (F x, G x)) computes_shiftLeft (log_pair hF.prog hG.prog)
    (fun _ _ => trivial) (K + J + 1) (fun x hx => by
      have h1 := hF.size_le hx
      have h2 := hJ x hx
      have h3 : (K + J + 1) * (size x + 1) = (K + 1) * (size x + 1) + J * (size x + 1) := by ring
      dsimp only
      omega) fun _ _ => Nat.zero_le _
  le x hx := by
    rw [Nat.add_mul, pow_add]
    exact Nat.mul_le_mul (hF.le x hx) (Nat.pow_le_pow_right Nat.two_pos (hJ x hx))

theorem half (hF : Num A F dom size K) : Num A (fun x => F x / 2) dom size K where
  prog := (log_op (F := fun x => (F x, 1)) computes_shiftRight
    (log_pair hF.prog (const (dom := dom) (size := size) 1).prog) (fun _ _ => trivial) (K + 1 + 2)
    (fun x hx => hF.pair_size (const 1) hx) fun _ _ => Nat.zero_le _).mono (fun _ h => h)
    fun _ _ => by simp
  le x hx := (Nat.div_le_self _ _).trans (hF.le x hx)

theorem bits (hF : Num A F dom size K) : Num A (fun x => Nat.size (F x)) dom size K where
  prog := log_op computes_size hF.prog (fun _ _ => trivial) (K + 1) (fun _ hx => hF.size_le hx)
    fun _ hx => hF.size_le hx
  le x hx := (Nat.size_le.2 Nat.lt_two_pow_self).trans (hF.le x hx)

/-- A multiple of `size` by a power of two. -/
theorem mulPow (hF : TreeLog A .nat size dom size) (a : ℕ) :
    Num A (fun x => 2 ^ a * size x) dom size (a + 1) := by
  have h1 : Num A size dom size 1 := ⟨hF, fun x _ => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right Nat.two_pos (by omega))⟩
  have h2 := h1.shl (const (A := A) (dom := dom) (size := size) a) a fun x _ =>
    Nat.le_mul_of_pos_right a (Nat.succ_pos _)
  rw [Nat.add_comm a 1]
  exact h2.congr fun x _ => Nat.mul_comm _ _

theorem mono (hF : Num A F dom size K) {dom' : X → Prop} (h : ∀ x, dom' x → dom x) :
    Num A F dom' size K :=
  ⟨log_sub hF.prog h, fun x hx => hF.le x (h x hx)⟩

end Num

/-! ## Keys, exponents and entries -/

/-- How a node of the heap is stored. -/
abbrev itemLayout : Layout Item := Layout.nat.prod (Layout.nat.prod (Layout.nat.prod Layout.nat.option))

/-- How an entry of the output is stored. -/
abbrev recLayout : Layout Rec := Layout.nat.prod (Layout.nat.option.prod (Layout.nat.option.prod .nat))

theorem log_key {j m n : X → ℕ} {r : X → Option ℕ} {K₁ K₂ K₃ : ℕ} (hh : TreeLog A .nat size dom size)
    (hj : Num A j dom size K₁) (hm : Num A m dom size K₂) (hn : Num A n dom size K₃) :
    TreeLog A .nat (fun x => key (size x) (j x, m x, n x, r x)) dom size := by
  have h1 := (((hj.shl (Num.mulPow hh 7) 128 fun x _ => by omega).add hm).shl (Num.mulPow hh 2) 4
    fun x _ => by omega).add hn
  exact h1.prog.mono (fun _ h => h) fun x _ => rfl

theorem num_expo {m : X → ℕ} {K : ℕ} (hh : TreeLog A .nat size dom size) (hm : Num A m dom size K) :
    TreeLog A .nat (fun x => expo (size x) (m x)) dom size :=
  ((Num.mulPow hh 6).sub (((hm.sub (.const 1)).bits.add (.const 1)).half)).prog.mono
    (fun _ h => h) fun _ _ => rfl

/-- The entry of the output for a node. -/
theorem log_record {a : X → Item} {par : X → Option ℕ} {K : ℕ} (hh : TreeLog A .nat size dom size)
    (ha : TreeLog A itemLayout a dom size) (hm : ∀ x, dom x → (a x).2.1 ≤ 2 ^ (K * (size x + 1)))
    (hp : TreeLog A Layout.nat.option par dom size) :
    TreeLog A recLayout (fun x => record (size x) (a x) (par x)) dom size :=
  log_pair (log_fst ha) (log_pair hp (log_pair (log_snd (log_snd (log_snd ha)))
    (num_expo hh ⟨log_fst (log_snd ha), hm⟩)))

/-! ## The heap -/

theorem length_insert_le (l : List (ℕ × V)) (k : ℕ) (v : V) :
    (keyedInsert l k v).length ≤ l.length + 1 := by
  have h1 : (l.filter fun a => a.1 < k).length + (l.filter fun a => k < a.1).length ≤ l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.length_cons]
      split_ifs with h2 h3 h3
      · simp only [decide_eq_true_eq] at h2 h3
        omega
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
      · omega
  unfold keyedInsert
  rw [List.length_append, List.length_cons]
  omega

theorem keyBits_le {l : List (ℕ × V)} {a : ℕ} (h : l.length ≤ 2 ^ a) : keyBits l ≤ a + 1 :=
  size_le_of_le h

theorem keyed_erase {l : List (ℕ × V)} (h : IsKeyed l) (k : ℕ) : IsKeyed (keyedErase l k) :=
  h.filter _

theorem length_erase_le (l : List (ℕ × V)) (k : ℕ) : (keyedErase l k).length ≤ l.length :=
  List.length_filter_le _ _

section Heap

variable {W : Layout V} {D : Layout (List (ℕ × V))} {l : X → List (ℕ × V)} {k : X → ℕ} {v : X → V}

theorem log_insert (hins : Computes (D.prod (.prod .nat W)) D (fun x => keyedInsert x.1 x.2.1 x.2.2)
      (fun x => IsKeyed x.1) (fun x => keyBits x.1) (fun x => keyBits x.1))
    (hl : TreeLog A D l dom size) (hk : TreeLog A .nat k dom size) (hv : TreeLog A W v dom size)
    (h1 : ∀ x, dom x → IsKeyed (l x)) (h2 : ∀ x, dom x → keyBits (l x) ≤ 6 * (size x + 1)) :
    TreeLog A D (fun x => keyedInsert (l x) (k x) (v x)) dom size :=
  log_op (F := fun x => (l x, k x, v x)) hins (log_pair hl (log_pair hk hv)) h1 6 h2 h2

theorem log_erase (her : Computes (D.prod .nat) D (fun x => keyedErase x.1 x.2) (fun x => IsKeyed x.1)
      (fun x => keyBits x.1) (fun x => keyBits x.1))
    (hl : TreeLog A D l dom size) (hk : TreeLog A .nat k dom size)
    (h1 : ∀ x, dom x → IsKeyed (l x)) (h2 : ∀ x, dom x → keyBits (l x) ≤ 6 * (size x + 1)) :
    TreeLog A D (fun x => keyedErase (l x) (k x)) dom size :=
  log_op (F := fun x => (l x, k x)) her (log_pair hl hk) h1 6 h2 h2

theorem log_head (hhd : Computes D (Layout.prod .nat W).option List.head? IsKeyed keyBits keyBits)
    (hl : TreeLog A D l dom size) (h1 : ∀ x, dom x → IsKeyed (l x))
    (h2 : ∀ x, dom x → keyBits (l x) ≤ 6 * (size x + 1)) :
    TreeLog A (Layout.prod .nat W).option (fun x => (l x).head?) dom size :=
  log_op hhd hl h1 6 h2 h2

end Heap

/-! ## How states are stored -/

/-- How a state is stored. -/
abbrev stateLayout (D₁ : Layout (List (ℕ × Item))) (D₂ : Layout (List (ℕ × Rec))) : Layout State :=
  D₁.prod (D₂.prod .nat)

/-- How an entry of the matrix is stored. -/
abbrev entryLayout : Layout Entry := Layout.nat.prod (Layout.nat.prod .nat)

/-- The operations of a search tree. -/
structure Ops (W : Layout V) (D : Layout (List (ℕ × V))) : Prop where
  empty : Computes .unit D (fun _ => []) (fun _ => True) (fun _ => 0) (fun _ => 0)
  insert : Computes (D.prod (.prod .nat W)) D (fun x => keyedInsert x.1 x.2.1 x.2.2)
    (fun x => IsKeyed x.1) (fun x => keyBits x.1) (fun x => keyBits x.1)
  erase : Computes (D.prod .nat) D (fun x => keyedErase x.1 x.2) (fun x => IsKeyed x.1)
    (fun x => keyBits x.1) (fun x => keyBits x.1)
  head : Computes D (Layout.prod .nat W).option List.head? IsKeyed keyBits keyBits
  list : Computes D (Layout.prod .nat W).list (fun l => l) IsKeyed keyBits List.length

theorem exists_ops (W : Layout V) : ∃ D : Layout (List (ℕ × V)), Ops W D := by
  obtain ⟨D, h1, -, h3, h4, h5, h6⟩ := exists_searchTree W
  exact ⟨D, h1, h3, h4, h5, h6⟩

end ColumnTrees

end MinCostFlowRandomizedNearLinear
