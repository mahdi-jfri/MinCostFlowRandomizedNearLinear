module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_13
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_14.Bits
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_14.Error
public import MinCostFlowRandomizedNearLinear.Program.Theorem1_1.Tools

/-!
# Lemma 4.14: the program

Algorithm 1 as a function, and one program that computes it.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Lemma4_14

open Theorem1_1 (comp' le_ fst snd num bindOption some_ none_ mul_ num_ kappa_program kappa_le
  size_mul_le size_le_self)

/-- The data of a call of Lemma 4.13: the instance, the number of the scale, the prices and the bits. -/
abbrev Call : Type := (StoredInstance × ℕ × List ℤ) × List Bool

/-- The inputs that Lemma 4.13 allows. -/
def IsCall (x : Call) : Prop :=
  x.1.1.IsStored ∧ x.1.2.1 ≤ 18 * x.1.1.h ∧ x.1.1.IsPrices x.1.2.2 ∧ x.2.length = testBits x.1.1.h

/-- What Lemma 4.13 says about all prices that its algorithm returns. -/
def Returns (F : Call → Option (List ℤ)) : Prop :=
  ∀ A j p β, A.IsStored → j ≤ 18 * A.h → A.IsPrices p → β.length = testBits A.h →
    ∀ p', F ((A, j, p), β) = some p' → p'.length = A.n + 1 + A.k ∧ p'.getD A.n 0 = 0 ∧
      ∀ a ∈ p', |a| ≤ 2 ^ (100000 * A.h)

/-- Whether all prices in the list are at most `N^31` in magnitude. They are stored in multiples of
`N^-12`. -/
def small (h : ℕ) (p : List ℤ) : Bool := p.all fun a => !decide (1 * 2 ^ (h * 43) < a.natAbs)

theorem small_iff (h : ℕ) (p : List ℤ) : small h p = true ↔ ∀ a ∈ p, |a| ≤ 2 ^ (43 * h) := by
  rw [small, List.all_eq_true]
  refine forall₂_congr fun a _ => ?_
  rw [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, one_mul, Nat.mul_comm h 43,
    Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

/-- The test in the loop. -/
def test (h : ℕ) (p : List ℤ) : Option (List ℤ) := if small h p then some p else none

/-- One pass of the loop, with the random bits `β` of this scale. No prices means failure. -/
def pass (F : Call → Option (List ℤ)) (A : StoredInstance) (j : ℕ) (o : Option (List ℤ))
    (β : List Bool) : Option (List ℤ) :=
  o.bind fun p => (F ((A, j, p), β)).bind fun p' => test A.h p'

/-- Algorithm 1. -/
def loop (F : Call → Option (List ℤ)) (x : StoredInstance × List Bool) : Option (List ℤ) :=
  ((List.range (18 * x.1.h + 1)).foldl (round (testBits x.1.h) (pass F x.1))
    (some (zeros x.1), x.2)).1

/-! ## What the loop keeps -/

theorem pass_isPrices {F : Call → Option (List ℤ)} (hF : Returns F) {A : StoredInstance}
    (hA : A.IsStored) {j : ℕ} (hj : j ≤ 18 * A.h) {o : Option (List ℤ)}
    (ho : ∀ p, o = some p → A.IsPrices p) {β : List Bool} (hβ : β.length = testBits A.h) :
    ∀ p, pass F A j o β = some p → A.IsPrices p := by
  intro p hp
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨p', hp', hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨h1, h2, -⟩ := hF A j q β hA hj (ho q hq) hβ p' hp'
  unfold test at hp
  split_ifs at hp with h
  obtain rfl : p' = p := by simpa using hp
  exact ⟨⟨h1, (small_iff _ _).1 h⟩, h2⟩

/-- The state before the passes for the scales in the list `l`: the prices are good, and there are bits
for all these passes. -/
def Before (x : StoredInstance × ℕ) (s : Option (List ℤ) × List Bool) (l : List ℕ) : Prop :=
  x.1.IsStored ∧ x.2 = testBits x.1.h ∧ (∀ p, s.1 = some p → x.1.IsPrices p) ∧
    s.2.length = l.length * x.2 ∧ ∀ j ∈ l, j ≤ 18 * x.1.h

/-- The state before one pass. -/
def Ready (y : (StoredInstance × ℕ) × (Option (List ℤ) × List Bool) × ℕ) : Prop :=
  y.1.1.IsStored ∧ y.1.2 = testBits y.1.1.h ∧ (∀ p, y.2.1.1 = some p → y.1.1.IsPrices p) ∧
    y.1.2 ≤ y.2.1.2.length ∧ y.2.2 ≤ 18 * y.1.1.h

theorem Before.ready {x : StoredInstance × ℕ} {s : Option (List ℤ) × List Bool} {j : ℕ} {l : List ℕ}
    (h : Before x s (j :: l)) : Ready (x, s, j) :=
  ⟨h.1, h.2.1, h.2.2.1, by
    have h1 := h.2.2.2.1
    rw [List.length_cons, Nat.succ_mul] at h1
    change x.2 ≤ s.2.length
    omega, h.2.2.2.2 j (by simp)⟩

theorem Before.next {F : Call → Option (List ℤ)} (hF : Returns F) {x : StoredInstance × ℕ}
    {s : Option (List ℤ) × List Bool} {j : ℕ} {l : List ℕ} (h : Before x s (j :: l)) :
    Before x (round x.2 (pass F x.1) s j) l := by
  have hr := h.ready
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, pass_isPrices hF h1 hr.2.2.2.2 h3 ?_, ?_, fun i hi => h5 i (by simp [hi])⟩
  · rw [List.length_take, ← h2]
    exact Nat.min_eq_left hr.2.2.2.1
  · rw [List.length_cons, Nat.succ_mul] at h4
    simp only [round, List.length_drop]
    omega

theorem isPrices_foldl {F : Call → Option (List ℤ)} (hF : Returns F) {x : StoredInstance × ℕ} :
    ∀ (l : List ℕ) (s : Option (List ℤ) × List Bool), Before x s l →
      ∀ p, (l.foldl (round x.2 (pass F x.1)) s).1 = some p → x.1.IsPrices p
  | [], _, h => h.2.2.1
  | _ :: l, _, h => isPrices_foldl hF l _ (h.next hF)

theorem before_start {A : StoredInstance} {β : List Bool} (hA : A.IsStored)
    (hβ : β.length = loopBits A.h) :
    Before (A, testBits A.h) (some (zeros A), β) (List.range (18 * A.h + 1)) :=
  ⟨hA, rfl, fun p hp => by
    obtain rfl : zeros A = p := by simpa using hp
    exact isPrices_zeros, by rw [List.length_range]; exact hβ, fun j hj => by
    have := List.mem_range.1 hj
    change j ≤ 18 * A.h
    omega⟩

/-- All prices that the loop returns are grounded and at most `N^31` in magnitude. -/
theorem loop_isPrices {F : Call → Option (List ℤ)} (hF : Returns F) {A : StoredInstance}
    {β : List Bool} (hA : A.IsStored) (hβ : β.length = loopBits A.h) :
    ∀ p, loop F (A, β) = some p → A.IsPrices p :=
  isPrices_foldl hF _ _ (before_start hA hβ)

/-! ## Small programs -/

theorem prog_h (dom : StoredInstance → Prop) (size : StoredInstance → ℕ) :
    Computes StoredInstance.layout .nat (fun A => A.h) dom size (fun _ => 0) :=
  .rewire _ (fun _ => (1 : Fin 6)) fun _ _ _ _ h => h.2.1

theorem prog_n (dom : StoredInstance → Prop) (size : StoredInstance → ℕ) :
    Computes StoredInstance.layout .nat (fun A => A.n) dom size (fun _ => 0) :=
  .rewire _ (fun _ => (0 : Fin 6)) fun _ _ _ _ h => h.1

theorem prog_k (dom : StoredInstance → Prop) (size : StoredInstance → ℕ) :
    Computes StoredInstance.layout .nat (fun A => A.k) dom size (fun _ => 0) :=
  .rewire _ (fun _ => (3 : Fin 6)) fun _ _ _ _ h => h.2.2.1.1

/-- The number of bits of one scale. -/
theorem prog_testBits : Computes .nat .nat testBits (fun _ => True) id id := by
  have hκ : ∀ h, Nat.size (kappa h) ≤ 512 * (h + 1) := fun h => (size_le_self _).trans (kappa_le h)
  have h₁ := mul_ kappa_program kappa_program 1024 fun h => by have := hκ h; omega
  have hs₁ : ∀ h, Nat.size (kappa h * kappa h) ≤ 1024 * (h + 1) := fun h => by
    have := size_mul_le (kappa h) (kappa h)
    have := hκ h
    omega
  have h₂ := mul_ kappa_program h₁ 1536 fun h => by have := hκ h; have := hs₁ h; omega
  have hs₂ : ∀ h, Nat.size (kappa h * (kappa h * kappa h)) ≤ 1536 * (h + 1) := fun h => by
    have := size_mul_le (kappa h) (kappa h * kappa h)
    have := hκ h
    have := hs₁ h
    omega
  refine (mul_ (num_ 8192) h₂ 9728 fun h => by
    have := hs₂ h; have := size_le_self 8192; omega).weaken 1
    (fun _ h => h) (fun h _ => ?_) (fun _ _ => by omega) fun _ _ => by omega
  unfold testBits
  ring

/-- The number of scales. -/
theorem prog_scales : Computes .nat .nat (fun h => 18 * h + 1) (fun _ => True) id id := by
  have h₁ : Computes .nat .nat (fun h => 18 * h) (fun _ => True) id id :=
    mul_ (num_ 18) (le_ (Computes.self .nat _ _) fun _ _ => Nat.zero_le _) 18 fun h => by
      have := size_le_self 18; have := size_le_self h; omega
  have h := comp' (t := id) computes_add (h₁.pair (num_ 1)) 40 (fun _ _ => trivial)
    (fun h _ => by
      have := size_le_self (18 * h)
      have := size_le_self 1
      dsimp only [id, bits₂]
      omega) fun h _ => by dsimp only [id]; omega
  exact h

/-- The zero prices. -/
theorem prog_zeros : Computes StoredInstance.layout Layout.int.list zeros StoredInstance.IsStored
    (fun A => A.h) (fun A => A.k) := by
  have hs : ∀ A : StoredInstance, A.IsStored → ∀ a ≤ A.n + 1 + A.k, Nat.size a ≤ A.h + 1 :=
    fun A hA a ha => Nat.size_le.2 <| (ha.trans (sizes hA).lt_pow).trans_lt
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have h₁ : Computes StoredInstance.layout .nat (fun A => A.n + 1) StoredInstance.IsStored
      (fun A => A.h) (fun _ => 0) := by
    have h := comp' (t := fun _ => 0) computes_add ((prog_n StoredInstance.IsStored (fun A => A.h)).pair
      (num _ 1 _ _)) 2 (fun _ _ => trivial) (fun A hA => by
        have := hs A hA A.n (by omega)
        have := size_le_self 1
        dsimp only [bits₂]
        omega) fun _ _ => by omega
    exact h
  have h₂ : Computes StoredInstance.layout .nat (fun A => A.n + 1 + A.k) StoredInstance.IsStored
      (fun A => A.h) (fun _ => 0) :=
    comp' computes_add (h₁.pair (prog_k _ _)) 2 (fun _ _ => trivial) (fun A hA => by
      have := hs A hA (A.n + 1) (by omega)
      have := hs A hA A.k (by omega)
      dsimp only [bits₂]
      omega) fun _ _ => by omega
  have h₃ : Computes StoredInstance.layout Layout.nat.list (fun A => List.range (A.n + 1 + A.k))
      StoredInstance.IsStored (fun A => A.h) (fun A => A.k) :=
    comp' (Computes.range fun _ => 0) h₂ 2 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
      fun A hA => by have := (sizes hA).n_le; omega
  have h₄ : Computes (Layout.unit.prod .nat) .int (fun _ => (0 : ℤ)) (fun _ => True) (fun _ => 0)
      (fun _ => 0) := .const (B := .int) 0 (fun _ => 0) (fun _ => rfl) _ _
  have h₅ := h₄.map (fun _ => 0) fun _ _ _ _ => le_rfl
  have h₆ : Computes StoredInstance.layout .unit (fun _ => ()) StoredInstance.IsStored
      (fun A => A.h) (fun _ => 0) := .const () (fun i => i.elim0) (fun _ => trivial) _ _
  refine (comp' (t := fun A => A.k) h₅ (h₆.pair h₃) 4 (fun _ _ _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun A hA => ?_).weaken 1 (fun _ h => h) (fun A _ => ?_)
    (fun _ _ => by omega) fun _ _ => by omega
  · have := (sizes hA).n_le
    simp only [Nat.zero_add, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    omega
  · simp [zeros]

/-- The magnitude test reads every price once. -/
theorem prog_small : Computes (Layout.nat.prod Layout.int.list) .bool (fun x => small x.1 x.2)
    (fun x => ∀ a ∈ x.2, |a| ≤ 2 ^ (100000 * x.1)) (fun x => x.1) (fun x => x.2.length) := by
  let L := Layout.nat.prod (Layout.bool.prod .int)
  let D : ℕ × Bool × ℤ → Prop := fun x => |x.2.2| ≤ 2 ^ (100000 * x.1)
  have hh : Computes L .nat (fun x => x.1) D (fun x => x.1) (fun _ => 0) := fst _ _ _ _
  have hz : Computes L .int (fun x => x.2.2) D (fun x => x.1) (fun _ => 0) :=
    .rewire _ (fun _ => (2 : Fin 3)) fun _ _ _ _ h => h.2.2
  have hsz : ∀ x, D x → Nat.size x.2.2.natAbs ≤ 100000 * x.1 + 1 := fun x hx => by
    refine Nat.size_le.2 (lt_of_le_of_lt (b := 2 ^ (100000 * x.1)) ?_
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
    have h : |x.2.2| ≤ 2 ^ (100000 * x.1) := hx
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have h₁ : Computes L .nat (fun x => x.1 * 43) D (fun x => x.1) (fun _ => 0) :=
    comp' computes_mul (hh.pair (num _ 43 _ _)) 43 (fun _ _ => trivial) (fun x _ => by
      have := size_le_self x.1
      have := size_le_self 43
      dsimp only [bits₂]
      omega) fun _ _ => by have := size_le_self 43; dsimp only; omega
  have h₂ : Computes L .nat (fun x => 1 * 2 ^ (x.1 * 43)) D (fun x => x.1) (fun _ => 0) := by
    have h := comp' (t := fun _ => 0) computes_shiftLeft ((num _ 1 _ _).pair h₁) 43
      (fun _ _ => trivial) (fun x _ => by
        have := size_le_self 1
        dsimp only
        omega) fun _ _ => by omega
    exact h
  have h₃ : Computes L .nat (fun x => x.2.2.natAbs) D (fun x => x.1) (fun _ => 0) :=
    comp' computes_natAbs hz 100000 (fun _ _ => trivial) (fun x hx => by
      have := hsz x hx
      omega) fun _ _ => by omega
  have h₄ : Computes L .bool (fun x => decide (1 * 2 ^ (x.1 * 43) < x.2.2.natAbs)) D (fun x => x.1)
      (fun _ => 0) :=
    comp' computes_lt (h₂.pair h₃) 100043 (fun _ _ => trivial) (fun x hx => by
      have h1 := hsz x hx
      have h2 := size_mul_le 1 (2 ^ (x.1 * 43))
      have h3 : Nat.size (2 ^ (x.1 * 43)) = x.1 * 43 + 1 := Nat.size_pow
      have h4 := size_le_self 1
      dsimp only [bits₂]
      omega) fun _ _ => by omega
  have hs : Computes L .bool (fun x => x.2.1)
      (fun x => D x ∧ decide (1 * 2 ^ (x.1 * 43) < x.2.2.natAbs) = false) (fun x => x.1)
      (fun _ => 0) := .rewire _ (fun _ => (1 : Fin 3)) fun _ _ _ _ h => h.2.1
  have hstep := h₄.ite (.const (B := .bool) false (fun _ => 0) (fun _ => rfl) _ _) hs
  have hfold := Computes.fold_of (size := fun h => h) hstep
    (fun h _ l => ∀ a ∈ l, |a| ≤ 2 ^ (100000 * h)) (fun _ _ l => l.length)
    (fun h s a l hl => ⟨hl a (by simp), fun b hb => hl b (by simp [hb])⟩)
    fun _ _ _ _ _ => by simp; omega
  have hin : Computes (Layout.nat.prod Layout.int.list) (Layout.nat.prod (Layout.bool.prod Layout.int.list))
      (fun x => (x.1, (true, x.2))) (fun x => ∀ a ∈ x.2, |a| ≤ 2 ^ (100000 * x.1)) (fun x => x.1)
      (fun _ => 0) :=
    (fst _ _ _ _).pair₀ ((Computes.const (B := .bool) true (fun _ => 1) (fun _ => rfl) _ _).pair₀
      (snd _ _ _ _))
  refine (hfold.comp hin (fun _ h => h) fun _ _ => le_rfl).weaken 1 (fun _ h => h)
    (fun x _ => ?_) (fun _ _ => by omega) fun _ _ => by dsimp only; omega
  have h : ∀ (l : List ℤ) (b : Bool),
      l.foldl (fun s a => if decide (1 * 2 ^ (x.1 * 43) < a.natAbs) then false else s) b =
        (b && small x.1 l) := by
    intro l
    induction l with
    | nil => simp [small]
    | cons a l ih =>
      intro b
      rw [List.foldl_cons, ih, small, small, List.all_cons]
      cases decide (1 * 2 ^ (x.1 * 43) < a.natAbs) <;> simp
  exact ((h x.2 true).trans (Bool.true_and _)).symm

/-! ## The loop -/

/-- How the state and the fixed data of a pass are stored. -/
abbrev passLayout : Layout ((StoredInstance × ℕ) × (Option (List ℤ) × List Bool) × ℕ) :=
  (StoredInstance.layout.prod .nat).prod ((Layout.int.list.option.prod .bits).prod .nat)

/-- One pass takes the time of Lemma 4.13. The test is faster. -/
theorem prog_pass {F : Call → Option (List ℤ)} (hF : Returns F)
    (hprog : Computes ((StoredInstance.layout.prod (Layout.nat.prod Layout.int.list)).prod .bits)
      Layout.int.list.option F IsCall (fun x => x.1.1.h) (fun x => x.1.1.k * x.1.1.h ^ 9)) :
    Computes passLayout (Layout.int.list.option.prod .bits)
      (fun y => round y.1.2 (pass F y.1.1) y.2.1 y.2.2) Ready (fun y => y.1.1.h)
      (fun y => y.1.1.k * y.1.1.h ^ 9) := by
  let T : (StoredInstance × ℕ) × (Option (List ℤ) × List Bool) × ℕ → ℕ :=
    fun y => y.1.1.k * y.1.1.h ^ 9
  have hbits : Computes passLayout .bits (fun y => y.2.1.2) Ready (fun y => y.1.1.h) (fun _ => 0) :=
    (snd _ _ (fun _ => True) (fun _ => 0)).comp ((fst _ _ (fun _ => True) (fun _ => 0)).comp
      (snd _ _ Ready _) (fun _ _ => trivial) fun _ _ => Nat.zero_le _) (fun _ _ => trivial)
      fun _ _ => Nat.zero_le _
  have ht : Computes passLayout .nat (fun y => y.1.2) Ready (fun y => y.1.1.h) (fun _ => 0) :=
    (snd _ _ (fun _ => True) (fun _ => 0)).comp (fst _ _ Ready _) (fun _ _ => trivial)
      fun _ _ => Nat.zero_le _
  have hA : Computes passLayout StoredInstance.layout (fun y => y.1.1) Ready (fun y => y.1.1.h)
      (fun _ => 0) :=
    (fst _ _ (fun _ => True) (fun _ => 0)).comp (fst _ _ Ready _) (fun _ _ => trivial)
      fun _ _ => Nat.zero_le _
  have hj : Computes passLayout .nat (fun y => y.2.2) Ready (fun y => y.1.1.h) (fun _ => 0) :=
    (snd _ _ (fun _ => True) (fun _ => 0)).comp (snd _ _ Ready _) (fun _ _ => trivial)
      fun _ _ => Nat.zero_le _
  have ho : Computes passLayout Layout.int.list.option (fun y => y.2.1.1) Ready (fun y => y.1.1.h)
      (fun _ => 0) :=
    (fst _ _ (fun _ => True) (fun _ => 0)).comp ((fst _ _ (fun _ => True) (fun _ => 0)).comp
      (snd _ _ Ready _) (fun _ _ => trivial) fun _ _ => Nat.zero_le _) (fun _ _ => trivial)
      fun _ _ => Nat.zero_le _
  have htake : Computes passLayout .bits (fun y => y.2.1.2.take y.1.2) Ready (fun y => y.1.1.h)
      (fun _ => 0) :=
    (Computes.take .bool (fun _ => 0)).comp (hbits.pair₀ ht) (fun _ h => h.2.2.2.1)
      fun _ _ => Nat.zero_le _
  have hdrop : Computes passLayout .bits (fun y => y.2.1.2.drop y.1.2) Ready (fun y => y.1.1.h)
      (fun _ => 0) :=
    (Computes.drop .bool (fun _ => 0)).comp (hbits.pair₀ ht) (fun _ h => h.2.2.2.1)
      fun _ _ => Nat.zero_le _
  -- the call of Lemma 4.13 on the stored prices
  let D₁ : ((StoredInstance × ℕ) × (Option (List ℤ) × List Bool) × ℕ) × List ℤ → Prop :=
    fun z => Ready z.1 ∧ z.1.2.1.1 = some z.2
  have hfst : Computes (passLayout.prod Layout.int.list) passLayout (fun z => z.1) D₁
      (fun z => z.1.1.1.h) (fun _ => 0) := fst _ _ _ _
  have hcallIn : Computes (passLayout.prod Layout.int.list)
      ((StoredInstance.layout.prod (Layout.nat.prod Layout.int.list)).prod .bits)
      (fun z => (((z.1.1.1, z.1.2.2, z.2), z.1.2.1.2.take z.1.1.2) : Call)) D₁
      (fun z => z.1.1.1.h) (fun _ => 0) :=
    ((hA.comp hfst (fun _ h => h.1) fun _ _ => le_rfl).pair₀
      ((hj.comp hfst (fun _ h => h.1) fun _ _ => le_rfl).pair₀ (snd _ _ _ _))).pair₀
      (htake.comp hfst (fun _ h => h.1) fun _ _ => le_rfl)
  have hisCall : ∀ z, D₁ z →
      IsCall ((z.1.1.1, z.1.2.2, z.2), z.1.2.1.2.take z.1.1.2) := fun z hz => by
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hz
    refine ⟨h1, h5, h3 _ h6, ?_⟩
    rw [List.length_take, Nat.min_eq_left h4, h2]
  have hcall : Computes (passLayout.prod Layout.int.list) Layout.int.list.option
      (fun z => F ((z.1.1.1, z.1.2.2, z.2), z.1.2.1.2.take z.1.1.2)) D₁ (fun z => z.1.1.1.h)
      (fun z => T z.1) :=
    comp' hprog hcallIn 1 hisCall (fun _ _ => by dsimp only; omega) fun _ _ => by
      dsimp only [T]; omega
  -- the test
  let D₂ : (((StoredInstance × ℕ) × (Option (List ℤ) × List Bool) × ℕ) × List ℤ) × List ℤ → Prop :=
    fun u => Ready u.1.1 ∧ u.2.length = u.1.1.1.1.n + 1 + u.1.1.1.1.k ∧
      ∀ a ∈ u.2, |a| ≤ 2 ^ (100000 * u.1.1.1.1.h)
  have hh : Computes ((passLayout.prod Layout.int.list).prod Layout.int.list) .nat
      (fun u => u.1.1.1.1.h) D₂ (fun u => u.1.1.1.1.h) (fun _ => 0) :=
    (prog_h (fun _ => True) (fun A => A.h)).comp (hA.comp ((fst _ _ (fun z => Ready z.1)
      (fun z => z.1.1.1.h)).comp (fst _ _ D₂ _) (fun _ h => h.1) fun _ _ => le_rfl) (fun _ h => h.1)
      fun _ _ => le_rfl) (fun _ _ => trivial) fun _ _ => le_rfl
  have hsmall : Computes ((passLayout.prod Layout.int.list).prod Layout.int.list) .bool
      (fun u => small u.1.1.1.1.h u.2) D₂ (fun u => u.1.1.1.1.h) (fun u => T u.1.1) :=
    comp' prog_small (hh.pair₀ (snd _ _ _ _)) 3 (fun _ h => h.2.2) (fun _ _ => by dsimp only; omega)
      fun u hu => by
        have h1 := sizes hu.1.1
        have h2 : u.1.1.1.1.k ≤ T u.1.1 := Nat.le_mul_of_pos_right _ (pow_pos h1.h_pos _)
        have h3 := h1.n_le
        have h4 := hu.2.1
        dsimp only
        omega
  have htest : Computes ((passLayout.prod Layout.int.list).prod Layout.int.list)
      Layout.int.list.option (fun u => test u.1.1.1.1.h u.2) D₂ (fun u => u.1.1.1.1.h)
      (fun u => T u.1.1) :=
    (hsmall.ite (time' := fun _ => 0) (some_ (snd _ _ _ _)) (none_ _ _ _ _)).weaken 1
      (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega
  let S₁ : ((StoredInstance × ℕ) × (Option (List ℤ) × List Bool) × ℕ) × List ℤ → ℕ := fun z => z.1.1.1.h
  let T₁ : ((StoredInstance × ℕ) × (Option (List ℤ) × List Bool) × ℕ) × List ℤ → ℕ := fun z => T z.1
  have hinner := bindOption (dom := D₁) (dom' := D₂) (size := S₁) (t := T₁) hcall htest
    fun z hz p' hp' => by
      obtain ⟨h1, h2, h3, h4⟩ := hisCall z hz
      obtain ⟨g1, -, g3⟩ := hF _ _ _ _ h1 h2 h3 h4 p' hp'
      exact ⟨hz.1, g1, g3⟩
  have hpass := bindOption (dom := Ready) (dom' := D₁) (t := fun y => T y + T y) ho hinner
    fun y hy p hp => ⟨hy, hp⟩
  exact (hpass.pair hdrop).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by dsimp only [T]; omega

/-- The loop makes `18 h + 1` passes, so it takes `O(k h^10)` word operations. -/
theorem prog_loop {F : Call → Option (List ℤ)} (hF : Returns F)
    (hprog : Computes ((StoredInstance.layout.prod (Layout.nat.prod Layout.int.list)).prod .bits)
      Layout.int.list.option F IsCall (fun x => x.1.1.h) (fun x => x.1.1.k * x.1.1.h ^ 9)) :
    Computes (StoredInstance.layout.prod .bits) Layout.int.list.option (loop F)
      (fun x => x.1.IsStored ∧ x.2.length = loopBits x.1.h) (fun x => x.1.h)
      (fun x => x.1.k * x.1.h ^ 10) := by
  let D : StoredInstance × List Bool → Prop := fun x => x.1.IsStored ∧ x.2.length = loopBits x.1.h
  let T : StoredInstance × List Bool → ℕ := fun x => x.1.k * x.1.h ^ 10
  have hkT : ∀ x, D x → x.1.k ≤ T x := fun x hx =>
    Nat.le_mul_of_pos_right _ (pow_pos (sizes hx.1).h_pos _)
  have hhT : ∀ x, D x → x.1.h ≤ T x := fun x hx =>
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (sizes hx.1).k_pos)
  have hfold := Computes.fold_of (size := fun x : StoredInstance × ℕ => x.1.h) (prog_pass hF hprog)
    Before (fun x _ l => l.length * (x.1.k * x.1.h ^ 9 + 1))
    (fun _ _ _ _ h => ⟨h.ready, h.next hF⟩) fun x _ _ l _ => by
      rw [List.length_cons, Nat.succ_mul]; dsimp only; omega
  have hA : Computes (StoredInstance.layout.prod .bits) StoredInstance.layout (fun x => x.1) D
      (fun x => x.1.h) (fun _ => 0) := fst _ _ _ _
  have hh : Computes (StoredInstance.layout.prod .bits) .nat (fun x => x.1.h) D (fun x => x.1.h)
      (fun _ => 0) :=
    (prog_h (fun _ => True) (fun A => A.h)).comp hA (fun _ _ => trivial) fun _ _ => le_rfl
  have ht : Computes (StoredInstance.layout.prod .bits) .nat (fun x => testBits x.1.h) D
      (fun x => x.1.h) T :=
    comp' prog_testBits hh 1 (fun _ _ => trivial) (fun _ _ => by dsimp only [id]; omega)
      fun x hx => by have := hhT x hx; dsimp only [id]; omega
  have hz : Computes (StoredInstance.layout.prod .bits) Layout.int.list (fun x => zeros x.1) D
      (fun x => x.1.h) T :=
    comp' prog_zeros hA 1 (fun _ h => h.1) (fun _ _ => by omega)
      fun x hx => by have := hkT x hx; omega
  have hn : Computes (StoredInstance.layout.prod .bits) .nat (fun x => 18 * x.1.h + 1) D
      (fun x => x.1.h) T := by
    have h := comp' (t := T) prog_scales hh 1 (fun _ _ => trivial)
      (fun _ _ => by simp only [id]; omega) fun x hx => by
        have := hhT x hx; simp only [id]; omega
    exact h
  have hr : Computes (StoredInstance.layout.prod .bits) Layout.nat.list
      (fun x => List.range (18 * x.1.h + 1)) D (fun x => x.1.h) T :=
    comp' (Computes.range fun _ => 0) hn 19 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
      fun x hx => by have := hhT x hx; omega
  have hin := (hA.pair ht).pair (((some_ hz).pair (snd _ _ D _)).pair hr)
  have hrun := comp' (t := T) hfold hin 50 (fun x hx => before_start hx.1 hx.2)
    (fun _ _ => by dsimp only; omega) fun x hx => by
      have h1 := (sizes hx.1).h_pos
      have h2 := hkT x hx
      have h3 : 1 ≤ x.1.k * x.1.h ^ 9 := Nat.mul_pos (sizes hx.1).k_pos (pow_pos h1 _)
      have h4 : (18 * x.1.h + 1) * (x.1.k * x.1.h ^ 9 + 1) ≤
          (19 * x.1.h) * (2 * (x.1.k * x.1.h ^ 9)) := Nat.mul_le_mul (by omega) (by omega)
      have h5 : (19 * x.1.h) * (2 * (x.1.k * x.1.h ^ 9)) = 38 * T x := by dsimp only [T]; ring
      rw [h5] at h4
      simp only [List.length_range]
      omega
  exact (fst _ _ (fun _ => True) (fun _ => 0)).comp hrun (fun _ _ => trivial) fun _ _ => Nat.zero_le _

end Lemma4_14

end MinCostFlowRandomizedNearLinear
