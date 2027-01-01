module

public import MinCostFlowRandomizedNearLinear.Program.Arithmetic
public import MinCostFlowRandomizedNearLinear.Program.Attempts
public import MinCostFlowRandomizedNearLinear.Program.Section4Data

/-!
# Small programs for Algorithm 2

Rules for optional results, the conversion of a list into the form of an answer, and the program that
computes the number of random bits of an attempt.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace Theorem1_1

open Cslib.WordRAM Cslib.DataStructure

variable {X Y Z : Type*}

/-! ## Rules -/

/-- One function after another, with bounds up to a constant factor. -/
theorem comp' {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Y} {G : Y → Z}
    {dom : X → Prop} {dom' : Y → Prop} {size time t : X → ℕ} {size' time' : Y → ℕ}
    (hG : Computes B C G dom' size' time') (hF : Computes A B F dom size time) (c : ℕ)
    (hdom : ∀ x, dom x → dom' (F x)) (hsize : ∀ x, dom x → size' (F x) ≤ c * (size x + 1))
    (htime : ∀ x, dom x → time x + time' (F x) ≤ c * (t x + 1)) :
    Computes A C (fun x => G (F x)) dom size t := by
  have h₁ : Computes A B F dom (fun x => (c + 1) * (size x + 1)) time :=
    hF.weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun x _ => by
        have : size x + 1 ≤ (c + 1) * (size x + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
        omega) fun _ _ => by omega
  refine (hG.comp h₁ hdom fun x hx => ?_).weaken (c + 1) (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => le_rfl) fun x hx => ?_
  · exact (hsize x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
  · exact (htime x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))

/-- A larger bound on the time. -/
theorem le_ {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → Prop} {size time t : X → ℕ}
    (h : Computes A B F dom size time) (ht : ∀ x, dom x → time x ≤ t x) :
    Computes A B F dom size t :=
  h.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => by
    have := ht x hx
    omega

/-- The first part of a pair. -/
theorem fst (A : Layout X) (B : Layout Y) (dom : X × Y → Prop) (size : X × Y → ℕ) :
    Computes (A.prod B) A (fun x => x.1) dom size (fun _ => 0) :=
  .rewire _ (Fin.castAdd _) fun _ _ _ _ h => h.1

/-- The second part of a pair. -/
theorem snd (A : Layout X) (B : Layout Y) (dom : X × Y → Prop) (size : X × Y → ℕ) :
    Computes (A.prod B) B (fun x => x.2) dom size (fun _ => 0) :=
  .rewire _ (Fin.natAdd _) fun _ _ _ _ h => h.2

/-- A fixed number. -/
theorem num (A : Layout X) (c : ℕ) (dom : X → Prop) (size : X → ℕ) :
    Computes A .nat (fun _ => c) dom size (fun _ => 0) :=
  .const c (fun _ => c) (fun _ => rfl) _ _

/-- A result that is always there. -/
theorem some_ {A : Layout X} {B : Layout Y} {F : X → Y} {dom : X → Prop} {size time : X → ℕ}
    (h : Computes A B F dom size time) :
    Computes A B.option (fun x => some (F x)) dom size time := by
  have h₁ : Computes (B.prod .nat) B.option (fun x => some x.1) (fun x => x.2 = 1) (fun _ => 0)
      (fun _ => 0) := by
    refine .rewire _ id fun x v s hx h => ⟨?_, fun y hy => ?_⟩
    · exact h.2.trans hx
    · obtain rfl : x.1 = y := by simpa using hy
      exact h.1
  have h₂ := comp' (t := time) h₁ (h.pair (num A 1 dom size)) 1 (fun _ _ => rfl)
    (fun _ _ => Nat.zero_le _) fun _ _ => by omega
  exact h₂

/-- No result. -/
theorem none_ (A : Layout X) (B : Layout Y) (dom : X → Prop) (size : X → ℕ) :
    Computes A B.option (fun _ => none) dom size (fun _ => 0) :=
  .const (B := B.option) none (fun _ => (0 : ℕ)) (fun _ => ⟨rfl, fun _ h => by simp at h⟩) _ _

/-- Run a second program if the first one has a result. -/
theorem bindOption [Inhabited Y] {A : Layout X} {B : Layout Y} {C : Layout Z} {F : X → Option Y}
    {G : X × Y → Option Z} {dom : X → Prop} {dom' : X × Y → Prop} {size time t : X → ℕ}
    (hF : Computes A B.option F dom size time)
    (hG : Computes (A.prod B) C.option G dom' (fun x => size x.1) (fun x => t x.1))
    (hdom : ∀ x, dom x → ∀ y, F x = some y → dom' (x, y)) :
    Computes A C.option (fun x => (F x).bind fun y => G (x, y)) dom size
      (fun x => time x + t x) := by
  let dom₂ : X × Option Y → Prop := fun z => dom z.1 ∧ z.2 = F z.1
  have hc : Computes (A.prod B.option) .bool (fun z => z.2.isSome) dom₂ (fun z => size z.1)
      (fun _ => 0) := by
    refine .rewire _ (fun _ => Fin.natAdd _ (Fin.last B.words)) fun x v s _ h => ?_
    refine h.2.1.trans ?_
    cases x.2 <;> rfl
  have hy : Computes (A.prod B.option) B (fun z => z.2.getD default)
      (fun z => dom₂ z ∧ z.2.isSome = true) (fun z => size z.1) (fun _ => 0) := by
    refine .rewire _ (fun i => Fin.natAdd _ i.castSucc) fun x v s hx h => ?_
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx.2
    refine h.2.2 _ ?_
    rw [hy]
    rfl
  have h₁ := hG.comp ((fst A B.option (fun z => dom₂ z ∧ z.2.isSome = true) _).pair hy)
    (fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h3
      rw [hy]
      exact hdom _ h1 y (h2 ▸ hy)) fun _ _ => le_rfl
  have h₂ := hc.ite (le_ (t := fun z => t z.1) h₁ fun _ _ => by simp)
    (le_ (t := fun z => t z.1) (none_ (A.prod B.option) C _ _) fun _ _ => Nat.zero_le _)
  refine (hF.bind h₂ fun _ hx => ⟨hx, rfl⟩).weaken 1 (fun _ h => h) (fun x _ => ?_)
    (fun _ _ => by omega) fun _ _ => by dsimp only; omega
  dsimp only
  cases F x <;> rfl

/-! ## Lists -/

/-- The words that store the entries of a list, when an entry is stored in one register. -/
theorem words_ {B : Layout Y} (hB : B.words = 1) (e : Y → ℕ)
    (he : ∀ y v s, B.Holds y v s → ∀ i, v i = e y) (dom : List Y → Prop) (size : List Y → ℕ) :
    Computes B.list Layout.nat.list (fun l => l.map e) dom size (fun _ => 0) := by
  refine .rewire _ id fun l v s _ h => ⟨?_, ?_, fun i hi => ?_⟩
  · exact h.1.trans (List.length_map e).symm
  · have h2 := h.2.1
    rw [hB] at h2
    change v (0 : Fin 2) + (l.map e).length * 1 ≤ s.frontier
    rw [List.length_map]
    exact h2
  · have hi' : i < l.length := by simpa using hi
    have h3 : s.mem (v (0 : Fin 2) + i * B.words + 0) = e l[i] :=
      he _ _ _ (h.2.2 i hi') ⟨0, by omega⟩
    have h4 : i * B.words = i * 1 := by rw [hB]
    rw [h4] at h3
    change s.mem (v (0 : Fin 2) + i * 1 + 0) = (l.map e)[i]
    rw [List.getElem_map]
    exact h3

/-- The words of a list of integers. -/
theorem intWords (dom : List ℤ → Prop) (size : List ℤ → ℕ) :
    Computes Layout.int.list Layout.nat.list (fun l => l.map Signed.encode) dom size (fun _ => 0) :=
  words_ rfl _ (fun _ _ _ h i => by
    have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [this]; exact h) _ _

/-- The words of a list of truth values. -/
theorem boolWords (dom : List Bool → Prop) (size : List Bool → ℕ) :
    Computes Layout.bool.list Layout.nat.list (fun l => l.map Bool.toNat) dom size (fun _ => 0) :=
  words_ rfl _ (fun _ _ _ h i => by
    have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [this]; exact h) _ _

/-- A list with one entry. -/
theorem single {A : Layout X} {F : X → ℕ} {dom : X → Prop} {size time : X → ℕ}
    (h : Computes A .nat F dom size time) :
    Computes A Layout.nat.list (fun x => [F x]) dom size time := by
  have h₁ := (Computes.push .nat (fun _ => 0)).comp (h.pair (.nilChain A .nat dom size))
    (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  have h₂ := (Computes.finish .nat (fun _ => 0)).comp h₁ (fun _ _ => trivial) fun _ _ => Nat.zero_le _
  exact h₂.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by simp only [List.length_cons, List.length_nil]; omega

/-- Two lists, one after the other. -/
theorem append_ {A : Layout X} {F G : X → List ℕ} {dom : X → Prop} {size time : X → ℕ}
    (hF : Computes A Layout.nat.list F dom size time) (hG : Computes A Layout.nat.list G dom size time)
    (hlen : ∀ x, dom x → (F x).length + (G x).length ≤ time x + 2) :
    Computes A Layout.nat.list (fun x => F x ++ G x) dom size time :=
  comp' (Computes.append .nat (fun _ => 0)) (hF.pair hG) 4 (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun x hx => by have := hlen x hx; dsimp only; omega

/-- A list that starts with its length is an answer. -/
theorem output_ {A : Layout X} {F : X → List ℕ} {dom : X → Prop} {size time : X → ℕ}
    (hF : Computes A Layout.nat.list F dom size time) (hlen : ∀ x, dom x → (F x).length ≤ time x + 1) :
    Computes A (Layout.output id) F dom size time := by
  have h₁ : Computes Layout.nat.list (Layout.output id) List.tail (fun l => ∃ a, l = a.length :: a)
      (fun _ => 0) (fun _ => 0) := by
    refine .rewire _ (fun _ => (0 : Fin 2)) ?_
    rintro _ v s ⟨a, rfl⟩ ⟨h1, h2, h3⟩
    have h2 : v (0 : Fin 2) + (a.length + 1) * 1 ≤ s.frontier := h2
    have h4 : ∀ i (hi : i < a.length + 1), s.mem (v (0 : Fin 2) + i) = (a.length :: a)[i] :=
      fun i hi => by simpa [Layout.nat] using h3 i (by simpa using hi)
    have h0 : s.mem (v (0 : Fin 2)) = a.length := by simpa using h4 0 (by omega)
    refine ⟨?_, ?_⟩
    · change v (0 : Fin 2) + a.length + 1 ≤ s.frontier
      omega
    · change outputList s.mem (v (0 : Fin 2)) = a
      refine List.ext_getElem (by simp [h0]) fun i hi hi' => ?_
      rw [getElem_outputList, Nat.add_assoc, Nat.add_comm 1 i, h4 (i + 1) (by omega)]
      rfl
  have h₂ : Computes A .nat (fun x => (F x).length) dom size time :=
    comp' (Computes.length .nat (fun _ => 0)) hF 1 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
      fun _ _ => by omega
  have h₃ := append_ (single h₂) hF fun x hx => by
    have := hlen x hx
    simp only [List.length_cons, List.length_nil]
    omega
  have h₄ := comp' (t := time) h₁ h₃ 1 (fun x _ => ⟨F x, rfl⟩) (fun _ _ => Nat.zero_le _)
    fun _ _ => by omega
  exact h₄

/-- Whether all entries of a list are zero. -/
theorem allZero (size : List ℕ → ℕ) :
    Computes Layout.nat.list .bool (fun l => l.all fun y => decide (y = 0)) (fun _ => True) size
      List.length := by
  have hy : Computes (Layout.unit.prod (Layout.bool.prod .nat)) .nat (fun x => x.2.2) (fun _ => True)
      (fun _ => 0) (fun _ => 0) :=
    (snd .bool .nat (fun _ => True) (fun _ => 0)).comp (snd .unit _ _ _) (fun _ _ => trivial)
      fun _ _ => le_rfl
  have hs : Computes (Layout.unit.prod (Layout.bool.prod .nat)) .bool (fun x => x.2.1)
      (fun x => True ∧ decide (x.2.2 ≠ 0) = false) (fun _ => 0) (fun _ => 0) :=
    (fst .bool .nat (fun _ => True) (fun _ => 0)).comp (snd .unit _ _ _) (fun _ _ => trivial)
      fun _ _ => le_rfl
  have hstep := ((Computes.nonzero (fun _ => True) (fun _ => 0)).comp hy (fun _ _ => trivial)
    fun _ _ => le_rfl).ite
    (.const (B := .bool) false (fun _ => 0) (fun _ => rfl) _ _) hs
  have hfold := Computes.fold_of (size := fun _ => 0) hstep (fun _ _ _ => True)
    (fun _ _ l => l.length) (fun _ _ _ _ _ => ⟨trivial, trivial⟩) fun _ _ _ _ _ => by simp; omega
  have hin : Computes Layout.nat.list (Layout.unit.prod (Layout.bool.prod Layout.nat.list))
      (fun l => ((), (true, l))) (fun _ => True) size (fun _ => 0) :=
    Computes.pair₀ (.const () (fun i => i.elim0) (fun _ => trivial) _ _)
      (Computes.pair₀ (.const (B := .bool) true (fun _ => 1) (fun _ => rfl) _ _) (.self _ _ _))
  refine (hfold.comp hin (fun _ _ => trivial) fun _ _ => Nat.zero_le _).weaken 1 (fun _ h => h)
    (fun l _ => ?_) (fun _ _ => by omega) fun _ _ => by dsimp only; omega
  have h : ∀ (l : List ℕ) (b : Bool), l.foldl (fun s y => if decide (y ≠ 0) then false else s) b =
      (b && l.all fun y => decide (y = 0)) := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro b
      rw [List.foldl_cons, ih, List.all_cons]
      by_cases hy : y = 0 <;> simp [hy]
  exact ((h l true).trans (Bool.true_and _)).symm

/-! ## The number of random bits -/

theorem kappa_le (h : ℕ) : kappa h ≤ 512 * (h + 1) := by
  unfold kappa
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · have h1 := Nat.pow_pred_clog_lt_self 2 (x := 256 * h) (by omega)
    have h2 : 0 < Nat.clog 2 (256 * h) := Nat.clog_pos (by norm_num) (by omega)
    have h3 : 2 ^ Nat.clog 2 (256 * h) = 2 ^ (Nat.clog 2 (256 * h)).pred * 2 := by
      rw [← pow_succ]
      exact congrArg _ (Nat.succ_pred_eq_of_pos h2).symm
    omega

/-- An attempt draws `O(h⁴)` random bits. -/
theorem loopBits_le (h : ℕ) : loopBits h ≤ 18 * 8192 * 512 ^ 3 * (h + 1) ^ 4 := by
  have h1 : kappa h ^ 3 ≤ (512 * (h + 1)) ^ 3 := Nat.pow_le_pow_left (kappa_le h) 3
  calc loopBits h = (18 * h + 1) * (8192 * kappa h ^ 3) := by unfold loopBits testBits; ring
    _ ≤ (18 * (h + 1)) * (8192 * (512 * (h + 1)) ^ 3) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h1)
    _ = 18 * 8192 * 512 ^ 3 * (h + 1) ^ 4 := by ring

theorem loopBits_mono {h h' : ℕ} (hh : h ≤ h') : loopBits h ≤ loopBits h' := by
  have h1 : kappa h ≤ kappa h' :=
    Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ hh))
  have h2 : testBits h ≤ testBits h' :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)) (Nat.pow_le_pow_left h1 2)
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) 1) h2

theorem size_le_self (a : ℕ) : Nat.size a ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- The exponent of `κ` is a number of binary digits. -/
theorem clog_eq_size (a : ℕ) : Nat.clog 2 a = Nat.size (a - 1) := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
  have : 0 < 2 ^ c := by positivity
  omega

/-- A product of two numbers that are computed from `h` in time `O(h)`. -/
theorem mul_ {F G : ℕ → ℕ} (hF : Computes .nat .nat F (fun _ => True) id id)
    (hG : Computes .nat .nat G (fun _ => True) id id) (c : ℕ)
    (hc : ∀ h, Nat.size (F h) + Nat.size (G h) ≤ c * (h + 1)) :
    Computes .nat .nat (fun h => F h * G h) (fun _ => True) id id :=
  comp' computes_mul (hF.pair hG) (c + 2) (fun _ _ => trivial)
    (fun h _ => (hc h).trans (Nat.mul_le_mul_right _ (by omega))) fun h _ => by
      have h1 := hc h
      have h2 : (c + 2) * (h + 1) = c * (h + 1) + 2 * (h + 1) := by ring
      dsimp only [id]
      omega

/-- A fixed number, for `mul_`. -/
theorem num_ (c : ℕ) : Computes .nat .nat (fun _ => c) (fun _ => True) id id :=
  le_ (num .nat c _ _) fun _ _ => Nat.zero_le _

theorem kappa_program : Computes .nat .nat kappa (fun _ => True) id id := by
  have h₁ : Computes .nat .nat (fun h => h * 2 ^ 8) (fun _ => True) id id :=
    comp' computes_shiftLeft ((Computes.self .nat _ id).pair (num .nat 8 _ _)) 8 (fun _ _ => trivial)
      (fun h _ => by have := size_le_self h; dsimp only [id]; omega) fun _ _ => by omega
  have hsz : ∀ h : ℕ, Nat.size (h * 2 ^ 8) ≤ h + 9 := fun h => by
    have h1 := size_mul_le h (2 ^ 8)
    have h2 := size_le_self h
    have h3 : Nat.size (2 ^ 8) = 9 := Nat.size_pow
    omega
  have hs1 : Nat.size 1 = 1 := Nat.size_one
  have h₂ : Computes .nat .nat (fun h => h * 2 ^ 8 - 1) (fun _ => True) id id :=
    comp' computes_sub (h₁.pair (num .nat 1 _ _)) 10 (fun _ _ => trivial)
      (fun h _ => by have := hsz h; dsimp only [id, bits₂]; omega) fun _ _ => by dsimp only [id]; omega
  have hsz' : ∀ h : ℕ, Nat.size (h * 2 ^ 8 - 1) ≤ h + 9 := fun h =>
    (Nat.size_le_size (Nat.sub_le _ _)).trans (hsz h)
  have h₃ : Computes .nat .nat (fun h => Nat.size (h * 2 ^ 8 - 1)) (fun _ => True) id id :=
    comp' computes_size h₂ 10 (fun _ _ => trivial)
      (fun h _ => by have := hsz' h; dsimp only [id]; omega)
      fun h _ => by have := hsz' h; dsimp only [id]; omega
  refine (comp' (t := id) computes_shiftLeft ((num .nat 1 _ _).pair h₃) 10 (fun _ _ => trivial)
    (fun h _ => by have := hsz' h; dsimp only [id]; omega)
    fun h _ => by have := hsz' h; dsimp only [id]; omega).weaken 1 (fun _ h => h) (fun h _ => ?_)
      (fun _ _ => by omega) fun _ _ => by omega
  rw [kappa, clog_eq_size, one_mul, Nat.mul_comm 256 h]
  rfl

/-- The number of random bits of Algorithm 1 is computed in `O(h)` word operations. -/
theorem loopBits_program : Computes .nat .nat loopBits (fun _ => True) id id := by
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
  have hc : ∀ c, Nat.size c ≤ c := size_le_self
  have h₃ := mul_ (num_ 8192) h₂ 9728 fun h => by have := hs₂ h; have := hc 8192; omega
  have hs₃ : ∀ h, Nat.size (8192 * (kappa h * (kappa h * kappa h))) ≤ 9728 * (h + 1) := fun h => by
    have := size_mul_le 8192 (kappa h * (kappa h * kappa h))
    have := hs₂ h
    have := hc 8192
    omega
  have hself : Computes .nat .nat (fun h => h) (fun _ => True) id id :=
    le_ (Computes.self .nat _ _) fun _ _ => Nat.zero_le _
  have h₄ := mul_ (num_ 18) hself 18 fun h => by have := hc 18; have := hc h; omega
  have h₅ : Computes .nat .nat (fun h => 18 * h + 1) (fun _ => True) id id := by
    have h := comp' (t := id) computes_add (h₄.pair (num_ 1)) 40 (fun _ _ => trivial)
      (fun h _ => by
        have := hc (18 * h)
        have := hc 1
        dsimp only [id, bits₂]
        omega) fun h _ => by dsimp only [id]; omega
    exact h
  refine (mul_ h₅ h₃ 10000 fun h => by have := hc (18 * h + 1); have := hs₃ h; omega).weaken 1
    (fun _ h => h) (fun h _ => ?_) (fun _ _ => by omega) fun _ _ => by omega
  unfold loopBits testBits
  ring

end Theorem1_1

end MinCostFlowRandomizedNearLinear
