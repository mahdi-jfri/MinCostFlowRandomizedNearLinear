module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Fast
public import MinCostFlowRandomizedNearLinear.Program.Section7.Scatter

/-!
# Tools for the check of Algorithm 2 and for Proposition 4.19

Loops over the numbers `0, …, n - 1`, shifts to the right, and sums. They complete the rules for numbers
with `O(h)` bits in `Program/Section7/Num.lean`.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CheckProgram

open Cslib.WordRAM BoxProgram

variable {X Y Z σ : Type*} {A : Layout X} {dom : X → Prop} {h T : X → ℕ}

/-! ### Loops -/

/-- A program on `x` as a program on `x` and a number. -/
theorem lift {S : Layout σ} {B : Layout Y} {F : X → Y} (hF : Computes A B F dom h T)
    {D : X × σ → Prop} (hD : ∀ y, D y → dom y.1) :
    Computes (A.prod S) B (fun y => F y.1) D (fun y => h y.1) (fun y => T y.1) :=
  comp hF (fst (ident (A.prod S) D (fun y => h y.1) fun y => T y.1)) 1 hD (fun _ _ => by omega)
    fun _ _ => by omega

/-- A list that is computed entry by entry. -/
theorem tabulate {C : Layout Z} {g : X × ℕ → Z} {n : X → ℕ} {t : X × ℕ → ℕ}
    (hn : Computes A .nat n dom h T)
    (hg : Computes (A.prod .nat) C g (fun y => dom y.1 ∧ y.2 < n y.1) (fun y => h y.1) t)
    (t' : X → ℕ) (ht : ∀ y, dom y.1 → y.2 < n y.1 → t y ≤ t' y.1)
    (K : ℕ) (hK : ∀ x, dom x → n x * (t' x + 1) ≤ K * (T x + 1)) :
    Computes A C.list (fun x => (List.range (n x)).map fun i => g (x, i)) dom h T := by
  have hn' : ∀ x, dom x → n x ≤ K * (T x + 1) := fun x hx =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hK x hx)
  have hr : Computes A Layout.nat.list (fun x => List.range (n x)) dom h T :=
    comp (Computes.range fun _ => 0) hn K (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) hn'
  have hg' : Computes (A.prod .nat) C g (fun y => dom y.1 ∧ y.2 < n y.1) (fun y => h y.1)
      (fun y => t' y.1) := BoxProgram.mono hg (fun _ h => h) 1 fun y hy => by
    have := ht y hy.1 hy.2; omega
  refine comp (hg'.map (fun y => h y.1) fun _ _ _ _ => le_rfl)
    (pair (ident A dom h T) hr) (K + 1) ?_ ?_ ?_
  · exact fun x hx i hi => ⟨hx, List.mem_range.1 hi⟩
  · exact fun x _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · intro x hx
    simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    exact (hK x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

/-- A loop over `0, …, n - 1` with a state in registers or in memory. -/
theorem foldRange {S : Layout σ} {f : X × σ × ℕ → σ} {s₀ : X → σ} {n : X → ℕ}
    (hn : Computes A .nat n dom h T) (hs : Computes A S s₀ dom h T)
    (hf : Computes (A.prod (S.prod .nat)) S f (fun y => dom y.1 ∧ y.2.2 < n y.1) (fun y => h y.1)
      fun _ => 0) (K : ℕ) (hK : ∀ x, dom x → n x ≤ K * (T x + 1)) :
    Computes A S (fun x => (List.range (n x)).foldl (fun s i => f (x, s, i)) (s₀ x)) dom h T := by
  have hr : Computes A Layout.nat.list (fun x => List.range (n x)) dom h T :=
    comp (Computes.range fun _ => 0) hn K (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) hK
  refine comp (Computes.fold_of hf (fun x _ l => dom x ∧ ∀ i ∈ l, i < n x) (fun _ _ l => l.length)
    (fun x s i l hx => ⟨⟨hx.1, hx.2 i (by simp)⟩, hx.1, fun j hj => hx.2 j (by simp [hj])⟩)
    fun _ _ _ _ _ => by simp; omega) (pair (ident A dom h T) (pair hs hr)) (K + 1)
    (fun x hx => ⟨hx, fun i hi => List.mem_range.1 hi⟩) ?_ ?_
  · exact fun x _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · intro x hx
    simp only [List.length_range]
    exact (hK x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

theorem foldl_and (c : ℕ → Bool) : ∀ (l : List ℕ) (b : Bool),
    l.foldl (fun s i => if s then c i else false) b = (b && l.all c)
  | [], b => by simp
  | i :: l, b => by
    rw [List.foldl_cons, foldl_and c l]
    cases b <;> simp

/-- Whether a condition holds for all numbers below `n`. -/
theorem allBelow {c : X × ℕ → Bool} {n : X → ℕ} (hn : Computes A .nat n dom h T)
    (hc : Computes (A.prod .nat) .bool c (fun y => dom y.1 ∧ y.2 < n y.1) (fun y => h y.1)
      fun _ => 0) (K : ℕ) (hK : ∀ x, dom x → n x ≤ K * (T x + 1)) :
    Computes A .bool (fun x => (List.range (n x)).all fun i => c (x, i)) dom h T := by
  have h0 := ident (A.prod (Layout.bool.prod .nat)) (fun y => dom y.1 ∧ y.2.2 < n y.1)
    (fun y => h y.1) (fun _ => 0)
  have h1 : Computes (A.prod (Layout.bool.prod .nat)) .bool (fun y => c (y.1, y.2.2))
      (fun y => dom y.1 ∧ y.2.2 < n y.1) (fun y => h y.1) (fun _ => 0) :=
    comp (F := fun y : X × Bool × ℕ => (y.1, y.2.2)) hc (pair (fst h0) (snd (snd h0))) 1
      (fun _ h => h) (fun _ _ => by dsimp only; omega) fun _ _ => by omega
  have h2 := foldRange (S := .bool) (s₀ := fun _ => true) hn
    (BoxProgram.mono (TreeFast.boolConst true) (fun _ h => h) 0 fun _ _ => by omega)
    (BoxProgram.ite (fst (snd h0)) h1 (TreeFast.boolConst false)) K hK
  exact BoxProgram.congr h2 fun x _ => by rw [foldl_and fun i => c (x, i)]; simp

/-! ### Numbers -/

/-- A shift to the right rounds down. -/
theorem Num.shr {f : X → ℤ} {e : X → ℕ} (hf : Num A dom h T f) (he : Amt A dom h T e) :
    Num A dom h T fun x => f x / 2 ^ e x := by
  obtain ⟨hf, k, hk⟩ := hf
  obtain ⟨he, l, hl⟩ := he
  refine ⟨comp computes_int_shiftRight (pair hf he) (k + l) (fun _ _ => trivial) (fun x hx => ?_)
    (fun _ _ => Nat.zero_le _), k, fun x hx => ?_⟩
  · have := hk x hx; have := hl x hx
    simp only [Nat.add_mul]; omega
  · exact (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans (hk x hx)

/-- The absolute value of a number, as a natural number. -/
theorem natAbs {f : X → ℤ} (hf : Num A dom h T f) :
    Computes A .nat (fun x => (f x).natAbs) dom h T := by
  obtain ⟨hf, k, hk⟩ := hf
  exact comp computes_natAbs hf k (fun _ _ => trivial) hk fun _ _ => Nat.zero_le _

theorem Num.abs {f : X → ℤ} (hf : Num A dom h T f) : Num A dom h T fun x => |f x| :=
  (Num.ofNat (natAbs hf) hf.2.choose fun x hx => hf.2.choose_spec x hx).congr fun x _ => by simp

/-- Two numbers are equal. -/
theorem eq {f g : X → ℤ} (hf : Num A dom h T f) (hg : Num A dom h T g) :
    Computes A .bool (fun x => decide (f x = g x)) dom h T :=
  BoxProgram.congr (BoxProgram.ite (lt hf hg)
    (BoxProgram.mono (TreeFast.boolConst false) (fun _ h => h) 0 fun _ _ => by omega)
    (BoxProgram.ite (lt hg hf)
      (BoxProgram.mono (TreeFast.boolConst false) (fun _ h => h) 0 fun _ _ => by omega)
      (BoxProgram.mono (TreeFast.boolConst true) (fun _ h => h) 0 fun _ _ => by omega)))
    fun x _ => by
      simp only [decide_eq_true_eq]
      split_ifs <;> simp <;> omega

/-- Both conditions hold. -/
theorem and {c d : X → Bool} (hc : Computes A .bool c dom h T) (hd : Computes A .bool d dom h T) :
    Computes A .bool (fun x => c x && d x) dom h T :=
  BoxProgram.congr (BoxProgram.ite hc hd
    (BoxProgram.mono (TreeFast.boolConst false) (fun _ h => h) 0 fun _ _ => by omega))
    fun x _ => by cases c x <;> simp

/-- An entry of a stored list. -/
theorem entry {B : Layout Y} {l : X → List Y} {i : X → ℕ} (y₀ : Y)
    (hl : Computes A B.list l dom h T) (hi : Computes A .nat i dom h T)
    (hlt : ∀ x, dom x → i x < (l x).length) : Computes A B (fun x => (l x).getD (i x) y₀) dom h T :=
  BoxProgram.congr (comp (Computes.get B y₀ fun _ => 0) (pair hl hi) 0 hlt
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _) fun x _ => by
      simp [List.getD_eq_getElem?_getD]

/-! ### Products with a sparse matrix, and sums -/

/-- The rule for `scat`. The entries lie in the matrix, and all numbers have `O(h)` bits. -/
theorem scatter {n : X → ℕ} {l : X → List Ent} {u : X → List ℤ} (hh : Computes A .nat h dom h T)
    (hn : Computes A .nat n dom h T) (hl : Computes A entL.list l dom h T)
    (hu : Computes A Layout.int.list u dom h T) (k : ℕ)
    (hD : ∀ x, dom x → ScatDom k (h x, n x, l x, u x))
    (K : ℕ) (hK : ∀ x, dom x → n x + (l x).length ≤ K * (T x + 1)) :
    Computes A Layout.int.list (fun x => scat (64 * h x) (n x) (l x) (u x)) dom h T :=
  comp (computes_scat k) (pair hh (pair hn (pair hl hu))) (K + 1) hD
    (fun _ _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    fun x hx => (hK x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

/-- A sum over a range, with one entry for each number. -/
theorem psum_map_range (E n t : ℕ) (r s : ℕ → ℕ) (b : Bool) (u : List ℤ) :
    psum E ((List.range n).map fun i => (r i, s i, b, E)) u t =
      ∑ i ∈ Finset.range n, if r i = t then (if b then -u.getD (s i) 0 else u.getD (s i) 0) else 0 := by
  induction n with
  | zero => simp [psum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, List.range_succ, List.map_append]
    unfold psum
    rw [List.filter_append, List.map_append, List.sum_append]
    congr 1
    by_cases hr : r n = t
    · simp [hr, term]
    · simp [hr]

theorem psum_append (E : ℕ) (l l' : List Ent) (u : List ℤ) (t : ℕ) :
    psum E (l ++ l') u t = psum E l u t + psum E l' u t := by
  simp [psum]

theorem getD_scat {E n t : ℕ} (ht : t < n) (l : List Ent) (u : List ℤ) :
    (scat E n l u).getD t 0 = psum E l u t := by
  rw [List.getD_eq_getElem _ _ (by rwa [length_scat])]
  simp [scat]

/-- A sum of `n` numbers with `O(h)` bits. -/
theorem sumBelow {n : X → ℕ} {f : X × ℕ → ℤ} (hh : Computes A .nat h dom h T)
    (hn : Computes A .nat n dom h T)
    (hf : Num (A.prod .nat) (fun y => dom y.1 ∧ y.2 < n y.1) (fun y => h y.1) (fun _ => 0) f)
    (c : ℕ) (hc : ∀ x, dom x → Nat.size (n x) ≤ c * (h x + 1))
    (K : ℕ) (hK : ∀ x, dom x → n x ≤ K * (T x + 1)) :
    Num A dom h T fun x => ∑ i ∈ Finset.range (n x), f (x, i) := by
  obtain ⟨hf, k, hk⟩ := hf
  have hu := tabulate hn hf (fun _ => 0) (fun _ _ _ => le_rfl) K fun x hx => by
    simpa using hK x hx
  have h0 := ident (A.prod .nat) (fun y => dom y.1 ∧ y.2 < n y.1) (fun y => h y.1) (fun _ => 0)
  have hh' : Amt A dom h T h := ⟨hh, 1, fun _ _ => by omega⟩
  have hE := (hh'.cmul 64).1
  have hdat : Computes A (A.prod .nat) (fun x => (x, 64 * h x)) dom h T := pair (ident A dom h T) hE
  -- the entries of a matrix with one row of ones
  have hl : Computes A entL.list
      (fun x => (List.range (n x)).map fun i => ((0, i, false, 64 * h x) : Ent)) dom h T := by
    have hr : Computes A Layout.nat.list (fun x => List.range (n x)) dom h T :=
      comp (Computes.range fun _ => 0) hn K (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) hK
    have h1 := ident (Layout.nat.prod .nat) (fun _ => True) (fun _ => 0) (fun _ => 0)
    have h2 : Computes (Layout.nat.prod .nat) entL (fun y => ((0, y.2, false, y.1) : Ent))
        (fun _ => True) (fun _ => 0) (fun _ => 0) :=
      pair (natConst 0 _ _ _) (pair (snd h1) (pair (TreeFast.boolConst false) (fst h1)))
    refine comp (h2.map (fun _ => 0) fun _ _ _ _ => le_rfl) (pair hE hr) K
      (fun _ _ _ _ => trivial) (fun _ _ => Nat.zero_le _) fun x hx => ?_
    simpa using hK x hx
  have hs := scatter hh (natConst 1 dom h T) hl hu (c + k) (fun x hx => ⟨?_, ?_, ?_, ?_⟩) (K + 1)
    fun x hx => ?_
  · have h3 := entry 0 hs (natConst 0 dom h T) fun x _ => by rw [length_scat]; omega
    have e : ∀ x, (scat (64 * h x) 1 ((List.range (n x)).map fun i => ((0, i, false, 64 * h x) : Ent))
        ((List.range (n x)).map fun i => f (x, i))).getD 0 0 =
        ∑ i ∈ Finset.range (n x), f (x, i) := fun x => by
      rw [getD_scat Nat.one_pos, psum_map_range _ _ _ (fun _ => 0) fun i => i]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    refine ⟨BoxProgram.congr h3 fun x _ => (e x).symm, c + k, fun x hx => ?_⟩
    have h4 : (∑ i ∈ Finset.range (n x), f (x, i)).natAbs ≤ n x * 2 ^ (k * (h x + 1)) := by
      refine (Int.natAbs_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 ^ (k * (h x + 1))) fun i hi => ?_).trans (by simp)
      exact (Nat.size_le.1 (hk (x, i) ⟨hx, by simpa using hi⟩)).le
    have h5 := Nat.size_le_size h4
    have h6 := size_shift_le (n x) (k * (h x + 1))
    have h7 := hc x hx
    dsimp only
    rw [Nat.add_mul]
    omega
  · simp only [List.mem_map, List.mem_range]
    rintro a ⟨i, hi, rfl⟩
    simpa using hi
  · simp only [List.mem_map, List.mem_range]
    rintro a ⟨i, hi, rfl⟩
    exact le_rfl
  · simp only [List.mem_map, List.mem_range]
    rintro z ⟨i, hi, rfl⟩
    refine (hk (x, i) ⟨hx, hi⟩).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · simp only [List.length_map, List.length_range]
    exact (hc x hx).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · simp only [List.length_map, List.length_range]
    have := hK x hx
    rw [Nat.add_mul]
    omega

end CheckProgram

end MinCostFlowRandomizedNearLinear
