module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeRoundParts

/-!
# Helpers for Lemma 8.29: the program for the new names

"By Lemma 8.15 the matrix `J` takes `O(σ κ)` steps on numbers with `O(κ)` bits, and sampling takes linear time
in its number of entries."
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-- The input of `newNames`. -/
abbrev NamesIn : Type :=
  Ctx × ℕ × List ℕ × List Bool × List Bool × List (List (ℕ × ℕ)) × List ℕ

/-- How the input of `newNames` is stored. -/
def namesLayout : Layout NamesIn :=
  Ctx.layout.prod (Layout.nat.prod (Layout.nat.list.prod (Layout.bool.list.prod (Layout.bool.list.prod
    ((Layout.nat.prod .nat).list.list.prod Layout.nat.list)))))

/-- The inputs on which the program for `newNames` works. -/
structure NamesDom (C : ℕ) (x : NamesIn) : Prop where
  ok : x.1.Ok
  a_lt : x.2.1 < 2 ^ (128 * x.1.κ)
  d_length : x.2.2.1.length = x.1.n
  d_lt : ∀ k ∈ x.2.2.1, k < 2 ^ x.1.κ
  side_length : x.2.2.2.1.length = x.1.n
  low_length : x.1.n ≤ x.2.2.2.2.1.length
  rows_length : x.2.2.2.2.2.1.length = x.1.n
  rows_lt : ∀ row ∈ x.2.2.2.2.2.1, (∀ a ∈ row, a.1 < x.1.n) ∧ (row.map Prod.snd).sum < 2 ^ (200 * x.1.κ)
  rows_sum : (x.2.2.2.2.2.1.map List.length).sum ≤ C * (x.1.n + x.1.e)
  name_length : x.2.2.2.2.2.2.length = x.1.n

theorem scan_lt {row : List (ℕ × ℕ)} {t q v n : ℕ} (hv : v < n) (h : ∀ a ∈ row, a.1 < n) :
    scan row t q v < n := by
  have key : ∀ s : Bool × ℕ × ℕ, s.2.1 < n → (row.foldl (scanStep t q) s).2.1 < n := by
    induction row with
    | nil => intro s hs; exact hs
    | cons b row ih =>
      intro s hs
      refine ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _ ?_
      unfold scanStep
      split_ifs
      · exact hs
      · exact h b List.mem_cons_self
      · exact hs
  exact key _ hv

theorem mem_markedFirst {m : ℕ → Bool} {row : List (ℕ × ℕ)} {a : ℕ × ℕ} (h : a ∈ markedFirst m row) :
    a ∈ row := by
  rcases List.mem_append.mp h with h | h <;> exact (List.mem_filter.mp h).1

theorem sum_markedFirst (m : ℕ → Bool) (row : List (ℕ × ℕ)) :
    ((markedFirst m row).map Prod.snd).sum = (row.map Prod.snd).sum ∧
      (markedFirst m row).length = row.length := by
  induction row with
  | nil => exact ⟨rfl, rfl⟩
  | cons b row ih =>
    simp only [markedFirst, List.map_append, List.sum_append, List.length_append] at ih ⊢
    cases h : m b.1 <;> simp only [List.filter_cons, h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, List.map_cons, List.sum_cons, List.length_cons] <;> omega

theorem sum_range_getD {α : Type*} (rows : List (List α)) :
    ((List.range rows.length).map fun v => (rows.getD v []).length).sum = (rows.map List.length).sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < rows.length := by simpa using h1
  simp [List.getD_eq_getElem?_getD, this]

section Element

variable (C : ℕ)

/-- The inputs for one vertex. -/
def NameDom (p : NamesIn × ℕ) : Prop := NamesDom C p.1 ∧ p.2 ∈ List.range p.1.1.n

/-- The time for one vertex. -/
def nameTime (p : NamesIn × ℕ) : ℕ := p.1.1.κ + (p.1.2.2.2.2.2.1.getD p.2 []).length

variable {C}

theorem NameDom.lt {p : NamesIn × ℕ} (h : NameDom C p) : p.2 < p.1.1.n := List.mem_range.mp h.2

theorem NameDom.row {p : NamesIn × ℕ} (h : NameDom C p) :
    (∀ a ∈ p.1.2.2.2.2.2.1.getD p.2 [], a.1 < p.1.1.n) ∧
      ((p.1.2.2.2.2.2.1.getD p.2 []).map Prod.snd).sum < 2 ^ (200 * p.1.1.κ) := by
  rcases getD_mem_or p.1.2.2.2.2.2.1 p.2 with h' | h'
  · exact h.1.rows_lt _ h'
  · rw [h']
    exact ⟨by simp, by simp⟩

theorem computes_row : Computes (namesLayout.prod .nat) (Layout.nat.prod .nat).list
    (fun p : NamesIn × ℕ => markedFirst (fun u => p.1.2.2.2.2.1.getD u false == p.1.2.2.2.1.getD u false)
      (p.1.2.2.2.2.2.1.getD p.2 [])) (NameDom C) (fun p => p.1.1.κ) nameTime := by
  have hrow : Computes (namesLayout.prod .nat) (Layout.nat.prod .nat).list
      (fun p : NamesIn × ℕ => p.1.2.2.2.2.2.1.getD p.2 []) (NameDom C) (fun p => p.1.1.κ) nameTime :=
    get [] (fst (snd (snd (snd (snd (snd (fst self))))))) (snd self) fun p hp => by
      rw [hp.1.rows_length]
      exact hp.lt
  let dom : (NamesIn × ℕ) × (ℕ × ℕ) → Prop := fun q =>
    NameDom C q.1 ∧ q.2 ∈ q.1.1.2.2.2.2.2.1.getD q.1.2 []
  have hlow : Computes ((namesLayout.prod .nat).prod (Layout.nat.prod .nat)) .bool
      (fun q : (NamesIn × ℕ) × (ℕ × ℕ) => q.1.1.2.2.2.2.1.getD q.2.1 false) dom (fun q => q.1.1.1.κ)
      fun _ => 0 :=
    get false (fst (snd (snd (snd (snd (fst (fst self))))))) (fst (snd self)) fun q hq => (hq.1.row.1 _ hq.2).trans_le hq.1.1.low_length
  have hside : Computes ((namesLayout.prod .nat).prod (Layout.nat.prod .nat)) .bool
      (fun q : (NamesIn × ℕ) × (ℕ × ℕ) => q.1.1.2.2.2.1.getD q.2.1 false) dom (fun q => q.1.1.1.κ)
      fun _ => 0 :=
    get false (fst (snd (snd (snd (fst (fst self)))))) (fst (snd self)) fun q hq => by
      rw [hq.1.1.side_length]
      exact hq.1.row.1 _ hq.2
  have ht : ∀ p : NamesIn × ℕ, NameDom C p →
      (p.1.2.2.2.2.2.1.getD p.2 []).length * (0 + 1) ≤ 1 * (nameTime p + 1) := fun p _ => by
    unfold nameTime
    omega
  refine append 1 (filter (u := fun _ => 0) 1 hrow (beq hlow hside) ht)
    (filter (u := fun _ => 0) 1 hrow (not (beq hlow hside)) ht) fun p _ => ?_
  have := (sum_markedFirst (fun u => p.1.2.2.2.2.1.getD u false == p.1.2.2.2.1.getD u false)
    (p.1.2.2.2.2.2.1.getD p.2 [])).2
  rw [markedFirst, List.length_append] at this
  dsimp only
  rw [this]
  unfold nameTime
  omega

theorem computes_threshold : Computes (namesLayout.prod .nat) .nat
    (fun p : NamesIn × ℕ => p.1.2.1 * 2 ^ Nat.size (p.1.2.2.1.getD p.2 0 - 1) * scale p.1.1)
    (NameDom C) (fun p => p.1.1.κ) nameTime := by
  have hT : ∀ p : NamesIn × ℕ, p.1.1.κ ≤ 1 * (nameTime p + 1) := fun p => by
    unfold nameTime
    omega
  have hd : Computes (namesLayout.prod .nat) .nat (fun p : NamesIn × ℕ => p.1.2.2.1.getD p.2 0)
      (NameDom C) (fun p => p.1.1.κ) nameTime :=
    get 0 (fst (snd (snd (fst self)))) (snd self) fun p hp => by
      rw [hp.1.d_length]
      exact hp.lt
  have hdb : ∀ p : NamesIn × ℕ, NameDom C p → p.1.2.2.1.getD p.2 0 < 2 ^ p.1.1.κ := fun p hp =>
    getD_lt (Nat.two_pow_pos _) hp.1.d_lt _
  have hpred := sub 1 hd (natConst 1) (fun p hp => small_of_lt 1 1 le_rfl (by
      rw [Nat.one_mul]
      exact hdb p hp)) fun p _ => Nat.one_lt_two_pow (by omega)
  have hsz : ∀ p : NamesIn × ℕ, NameDom C p → Nat.size (p.1.2.2.1.getD p.2 0 - 1) ≤ p.1.1.κ := fun p hp =>
    Nat.size_le.2 ((Nat.sub_le _ _).trans_lt (hdb p hp))
  have hsize := app 1 computes_size hpred (fun _ _ => trivial)
    (fun p hp => by have := hsz p hp; omega) fun p hp => (hsz p hp).trans (hT p)
  have hsc : Computes (namesLayout.prod .nat) .nat (fun p : NamesIn × ℕ => scale p.1.1) (NameDom C)
      (fun p => p.1.1.κ) nameTime :=
    app (F := fun p : NamesIn × ℕ => p.1.1) (dom' := Ctx.Ok) (size' := fun c => c.κ) (time' := fun c => c.κ) 1
      (computes_scale (T := fun c => c.κ) fun c _ => by omega) (fst (fst self)) (fun p hp => hp.1.ok)
      (fun p _ => by omega) fun p _ => hT p
  have hshl := shl 129 (fst (snd (fst self))) hsize
    (fun p hp => small_of_lt 128 129 (by norm_num) hp.1.a_lt) fun p hp => by have := hsz p hp; omega
  refine mul 129 hshl hsc (fun p hp => ?_) (fun p hp => small_of_lt 128 129 (by norm_num) hp.1.ok.scale_lt)
    fun p _ => by have := hT p; omega
  refine small_of_lt 129 129 le_rfl ?_
  rw [show 129 * p.1.1.κ = 128 * p.1.1.κ + p.1.1.κ by omega, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le hp.1.a_lt (Nat.pow_le_pow_right (by norm_num) (hsz p hp))
    (Nat.two_pow_pos _)

theorem computes_name : Computes (namesLayout.prod .nat) .nat
    (fun p : NamesIn × ℕ => p.1.2.2.2.2.2.2.getD (partnerL p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
      p.1.2.2.2.2.2.1 p.2) 0) (NameDom C) (fun p => p.1.1.κ) nameTime := by
  have hq : Computes (namesLayout.prod .nat) .nat (fun p : NamesIn × ℕ => 128 * p.1.1.κ) (NameDom C)
      (fun p => p.1.1.κ) nameTime :=
    congr (F := fun p : NamesIn × ℕ => p.1.1.κ * 2 ^ 7)
      (shl 7 (ctx_κ (fst (fst self))) (natConst 7)
        (fun p _ => Nat.size_le.1 ((Arith.size_le_self _).trans (by omega))) fun p _ => by omega)
      (fun _ h => h) fun p _ => Nat.mul_comm _ _
  have hscan := app (F := fun p : NamesIn × ℕ =>
      (markedFirst (fun u => p.1.2.2.2.2.1.getD u false == p.1.2.2.2.1.getD u false)
        (p.1.2.2.2.2.2.1.getD p.2 []), p.1.2.1 * 2 ^ Nat.size (p.1.2.2.1.getD p.2 0 - 1) * scale p.1.1,
        128 * p.1.1.κ, p.2)) 328 computes_scan
    (pair (computes_row (C := C)) (pair computes_threshold (pair hq (snd self)))) (fun _ _ => trivial)
    (fun p hp => by
      have h1 := Nat.size_le.2 hp.row.2
      dsimp only
      rw [(sum_markedFirst _ _).1]
      omega) fun p _ => by
      dsimp only
      rw [(sum_markedFirst _ _).2]
      unfold nameTime
      omega
  refine get 0 (snd (snd (snd (snd (snd (snd (fst self))))))) hscan fun p hp => ?_
  rw [hp.1.name_length]
  exact scan_lt hp.lt fun a ha => hp.row.1 a (mem_markedFirst ha)

end Element

theorem computes_newNames (C : ℕ) : Computes namesLayout Layout.nat.list
    (fun x : NamesIn => newNames x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (NamesDom C) (fun x => x.1.κ) fun x => x.1.base := by
  have hr : Computes namesLayout Layout.nat.list (fun x : NamesIn => List.range x.1.n) (NamesDom C)
      (fun x => x.1.κ) fun x => x.1.base :=
    range 1 (ctx_n (fst self)) fun x hx => by have := hx.ok.n_le_base; omega
  refine map (t := nameTime) (C + 2) hr (computes_name (C := C)) fun x hx => ?_
  have h1 : ((List.range x.1.n).map fun v => nameTime (x, v) + 1).sum =
      (x.2.2.2.2.2.1.map List.length).sum + x.1.n * (x.1.κ + 1) := by
    rw [← sum_range_getD, hx.rows_length]
    unfold nameTime
    generalize x.1.n = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_mul,
        Nat.one_mul]
      omega
  rw [h1]
  have h2 := hx.ok.n_mul 1 (b := x.1.κ) (by omega)
  have h3 : (x.2.2.2.2.2.1.map List.length).sum ≤ C * (x.1.base + 1) :=
    hx.rows_sum.trans (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by
      have := hx.ok.κ_ge; omega))).trans (Nat.le_succ _)))
  rw [Nat.add_mul]
  omega

end TreeProgram

end MinCostFlowRandomizedNearLinear
