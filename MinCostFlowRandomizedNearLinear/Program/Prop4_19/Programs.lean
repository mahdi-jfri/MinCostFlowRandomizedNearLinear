module

public import MinCostFlowRandomizedNearLinear.Program.Check.Access
public import MinCostFlowRandomizedNearLinear.Program.Prop4_19.Defs
public import MinCostFlowRandomizedNearLinear.Program.SearchTree.Nodes

/-!
# Proposition 4.19: the programs

"The computation of `f` needs a shift and a comparison per arc, and the test of `‖B f - b‖₁` needs
`O(n + k)` additions. To find `θ`, compute `⌊(n + 2) φ⌋` for each fractional part `φ`, in `O(h)` word
operations each, and mark the intervals that occur."
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace RoundProgram

open Cslib.WordRAM BoxProgram CheckProgram

/-- The input. -/
abbrev In : Type := StoredInstance × List ℤ

/-- How the input is stored. -/
abbrev inL : Layout In := StoredInstance.layout.prod Layout.int.list

/-- What the programs need of the input. -/
def InDom (x : In) : Prop := Good x.1 ∧ x.1.IsPriceList x.2

/-- The time bound. -/
def time (x : In) : ℕ := x.1.k * x.1.h

theorem k_le_time {x : In} (hx : InDom x) : x.1.k ≤ 1 * (time x + 1) := by
  have := Nat.le_mul_of_pos_right x.1.k hx.1.h_pos
  unfold time
  omega

theorem n_le_time {x : In} (hx : InDom x) : x.1.n + 2 ≤ 3 * (time x + 1) := by
  have := k_le_time hx
  have := hx.1.n_le_k
  omega

/-- There is time for `O(h)` word operations at every vertex. -/
theorem vertices_time {x : In} (hx : InDom x) : (x.1.n + 1) * (x.1.h + 1) ≤ 4 * (time x + 1) := by
  have h1 := hx.1.n_le_k
  have h2 := hx.1.k_pos
  have h3 := hx.1.h_pos
  have h4 : (x.1.n + 1) * (x.1.h + 1) ≤ 2 * x.1.k * (2 * x.1.h) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : 2 * x.1.k * (2 * x.1.h) = 4 * time x := by unfold time; ring
  omega

theorem size_price {x : In} (hx : InDom x) : ∀ z ∈ x.2, Nat.size z.natAbs ≤ 44 * (x.1.h + 1) :=
  fun z hz => size_of_le (c := 43) (by
    have := hx.2.le z hz
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this)

section Entries

variable {X : Type*} {L : Layout X} {a : X → StoredInstance} {dom : X → Prop} {h T : X → ℕ}
  (E : Env L a dom h T) {p : X → List ℤ} (hp : Computes L Layout.int.list p dom h T)
  (hD : ∀ x, dom x → InDom (a x, p x))

include E hp hD

theorem price {v : X → ℕ} (hv : Computes L .nat v dom h T)
    (hlt : ∀ x, dom x → v x < (a x).n + 1 + (a x).k) : Num L dom h T fun x => (p x).getD (v x) 0 :=
  Num.get hp hv (fun x hx => by rw [(hD x hx).2.length_eq]; exact hlt x hx) 44 fun x hx => by
    have := size_price (hD x hx)
    rwa [E.h_eq x hx] at this

omit hp hD in
/-- Shift amounts are multiples of `h`. -/
theorem amt (c : ℕ) : Amt L dom h T fun x => c * (a x).h := by
  obtain ⟨h1, k, h2⟩ := E.amt.cmul c
  exact ⟨BoxProgram.congr h1 fun x hx => by rw [E.h_eq x hx], k, fun x hx => by
    simpa only [E.h_eq x hx] using h2 x hx⟩

/-- An amount of Lemma 4.16 takes constant time. -/
theorem num_trial {i : X → ℕ} (hi : Computes L .nat i dom h T) (hlt : ∀ x, dom x → i x < (a x).k) :
    Num L dom h T fun x => trial (a x) (p x) (i x) := by
  have hw := price E hp hD (E.tgt hi hlt) fun x hx => by
    have := (E.good x hx).tgt_le _ (hlt x hx); omega
  have hidx : Computes L .nat (fun x => (a x).n + 1 + i x) dom h T := by
    refine comp (F := fun x => ((a x).n + 1, i x)) computes_add (pair (E.succ_n 1 (by omega)) hi) 4
      (fun _ _ => trivial) (fun x hx => ?_) fun _ _ => Nat.zero_le _
    have h1 := E.size_n 1 (by omega) x hx
    have h2 := (Nat.size_le_size (hlt x hx).le).trans (E.size_k x hx)
    simp only [bits₂]
    omega
  have hpi := price E hp hD hidx fun x hx => by have := hlt x hx; omega
  have hs := (((E.cost hi hlt).shift (amt E 17)).sub hw).add hpi
  have ht := ((E.capNum hi hlt).shift (amt E 12)).min (Num.zero.max hs.neg)
  exact Num.shr (ht.add (Num.pow ((amt E 9).sub (Amt.const 1)))) (amt E 9)

theorem num_floor {v : X → ℕ} (hv : Computes L .nat v dom h T)
    (hlt : ∀ x, dom x → v x < (a x).n + 1) : Num L dom h T fun x => floorAt (a x) (p x) (v x) :=
  Num.shr (price E hp hD hv fun x hx => by have := hlt x hx; omega) (amt E 17)

/-- The number of the interval of a fractional part takes `O(h)` word operations, for one product. -/
theorem num_bucket {v : X → ℕ} (hv : Computes L .nat v dom h T)
    (hlt : ∀ x, dom x → v x < (a x).n + 1) (hT : ∀ x, dom x → h x ≤ T x) :
    Num L dom h T fun x => bucket (a x) (p x) (v x) := by
  have hr := (price E hp hD hv fun x hx => by have := hlt x hx; omega).sub
    ((num_floor E hp hD hv hlt).shift (amt E 17))
  have hn : Num L dom h T fun x => (((a x).n + 2 : ℕ) : ℤ) :=
    Num.ofNat (E.succ_n 2 le_rfl) 2 (E.size_n 2 le_rfl)
  exact Num.shr (hn.mul hr hT) (amt E 17)

theorem num_shifted {j v : X → ℕ} (hj : Computes L .nat j dom h T)
    (hjle : ∀ x, dom x → j x ≤ (a x).n + 2) (hv : Computes L .nat v dom h T)
    (hlt : ∀ x, dom x → v x < (a x).n + 1) (hT : ∀ x, dom x → h x ≤ T x) :
    Num L dom h T fun x => shifted (a x) (p x) (j x) (v x) := by
  have hz := num_floor E hp hD hv hlt
  have hj' : Num L dom h T fun x => (j x : ℤ) := Num.ofNat hj 2 fun x hx =>
    (Nat.size_le_size (hjle x hx)).trans (E.size_n 2 le_rfl x hx)
  exact Num.ite (lt (num_bucket E hp hD hv hlt hT) hj') (hz.sub Num.one) hz

end Entries

/-! ### The whole vectors -/

theorem env : Env inL Prod.fst InDom (fun x => x.1.h) time :=
  ⟨fst (ident _ _ _ _), fun _ h => h.1, fun _ _ => rfl⟩

theorem prices : Computes inL Layout.int.list Prod.snd InDom (fun x => x.1.h) time :=
  snd (ident _ _ _ _)

/-- The instance and the prices in a loop over numbers below `N`. -/
theorem env₂ (N : In → ℕ) (T : In × ℕ → ℕ) : Env (inL.prod .nat) (fun y => y.1.1)
    (fun y => InDom y.1 ∧ y.2 < N y.1) (fun y => y.1.1.h) T :=
  ⟨fst (fst (ident _ _ _ _)), fun _ h => h.1.1, fun _ _ => rfl⟩

theorem prices₂ (N : In → ℕ) (T : In × ℕ → ℕ) : Computes (inL.prod .nat) Layout.int.list
    (fun y => y.1.2) (fun y => InDom y.1 ∧ y.2 < N y.1) (fun y => y.1.1.h) T :=
  snd (fst (ident _ _ _ _))

theorem num_trial₂ : Num (inL.prod .nat) (fun y => InDom y.1 ∧ y.2 < y.1.1.k) (fun y => y.1.1.h)
    (fun _ => 0) fun y => trial y.1.1 y.1.2 y.2 :=
  num_trial (env₂ (fun x => x.1.k) _) (prices₂ (fun x => x.1.k) _) (fun _ h => h.1) (snd (ident _ _ _ _))
    fun _ h => h.2

theorem k_mul {x : In} (hx : InDom x) : x.1.k * (0 + 1) ≤ 1 * (time x + 1) := by
  have := k_le_time hx; omega

theorem computes_trials : Computes inL Layout.int.list (fun x => trials x.1 x.2) InDom
    (fun x => x.1.h) time :=
  tabulate env.k num_trial₂.1 (fun _ => 0) (fun _ _ _ => le_rfl) 1 fun _ hx => k_mul hx

theorem trials_length (x : In) : (trials x.1 x.2).length = x.1.k := by simp [trials]

/-- The input of Lemma 4.15 in memory. -/
theorem computes_eulerIn : Computes inL EulerInput.layout (fun x => eulerIn x.1 x.2) InDom
    (fun x => x.1.h) time := by
  have E := env₂ (fun x => x.1.k) fun _ => 0
  have hi : Computes (inL.prod .nat) .nat Prod.snd (fun y => InDom y.1 ∧ y.2 < y.1.1.k)
      (fun y => y.1.1.h) (fun _ => 0) := snd (ident _ _ _ _)
  have hG : Computes inL NetGraph.layout (fun x => graphOf x.1) InDom (fun x => x.1.h) time := by
    have h1 := tabulate env.k (pair (E.src hi fun _ h => h.2) (E.tgt hi fun _ h => h.2)) (fun _ => 0)
      (fun _ _ _ => le_rfl) 1 fun _ hx => k_mul hx
    refine tocomap _ (BoxProgram.congr (pair (env.succ_n 1 (by omega)) h1) fun x hx => ?_)
    refine Prod.ext rfl ?_
    change ((List.range x.1.k).map _).map _ = _
    refine (List.map_map (l := List.range x.1.k)).trans ?_
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    exact Prod.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hx.1.src_le i hi)))
      (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hx.1.tgt_le i hi)))
  have hu := tabulate env.k (E.cap hi fun _ h => h.2) (fun _ => 0) (fun _ _ _ => le_rfl) 1
    fun _ hx => k_mul hx
  have hb := tabulate (env.succ_n 1 (by omega))
    ((env₂ (fun x => x.1.n + 1) fun _ => 0).inflow (snd (ident _ _ _ _))).1 (fun _ => 0)
    (fun _ _ _ => le_rfl) 3 fun _ hx => by have := n_le_time hx; omega
  have hf := tabulate env.k (natAbs num_trial₂) (fun _ => 0) (fun _ _ _ => le_rfl) 1
    fun _ hx => k_mul hx
  exact tocomap (fun X : EulerInput => (X.G, X.u, X.b, X.l, X.f))
    (pair hG (pair hu (pair hb (pair (amt env 3).1 hf))))

/-- The test of `‖B f - b‖₁ < 1`. -/
theorem computes_near : Computes inL .bool (fun x => near x.1 x.2) InDom (fun x => x.1.h) time := by
  obtain ⟨c, hc⟩ := num_trial₂.2
  have hsize : ∀ x, InDom x → ∀ z ∈ trials x.1 x.2, Nat.size z.natAbs ≤ c * (x.1.h + 1) := by
    intro x hx z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    exact hc (x, i) ⟨hx, List.mem_range.1 hi⟩
  have hN := env.net computes_trials (fun x _ => trials_length x) c hsize 1 fun _ hx => k_le_time hx
  let D : In × List ℤ → Prop := fun y => InDom y.1 ∧ y.2 = net y.1.1 (trials y.1.1 y.1.2)
  have E₁ : Env (inL.prod Layout.int.list) (fun y => y.1.1) D (fun y => y.1.1.h) (fun y => time y.1) :=
    ⟨fst (fst (ident _ _ _ _)), fun _ h => h.1.1, fun _ _ => rfl⟩
  have g0 := ident ((inL.prod Layout.int.list).prod .nat) (fun y => D y.1 ∧ y.2 < y.1.1.1.n + 1)
    (fun y => y.1.1.1.h) (fun _ => 0)
  have E₂ : Env ((inL.prod Layout.int.list).prod .nat) (fun y => y.1.1.1)
      (fun y => D y.1 ∧ y.2 < y.1.1.1.n + 1) (fun y => y.1.1.1.h) (fun _ => 0) :=
    ⟨fst (fst (fst g0)), fun _ h => h.1.1.1, fun _ _ => rfl⟩
  have hv := Num.get (snd (fst g0)) (snd g0) (fun y hy => by
      rw [hy.1.2, net, length_scat]; exact hy.2) (2 * (c + 4) + 64) fun y hy z hz =>
    size_net hy.1.1.1 (trials_length _) (hsize _ hy.1.1) z (hy.1.2 ▸ hz)
  have he := Num.abs (hv.sub ((E₂.inflow (snd g0)).shift (E₂.amt.cmul 3)))
  have hsum := sumBelow E₁.hh (E₁.succ_n 1 (by omega)) he 2 (E₁.size_n 1 (by omega)) 3
    fun y hy => by have := n_le_time hy.1; omega
  exact comp (F := fun x : In => (x, net x.1 (trials x.1 x.2)))
    (lt hsum (Num.pow (E₁.amt.cmul 3))) (pair (ident _ _ _ _) hN) 1 (fun x hx => ⟨hx, rfl⟩)
    (fun _ _ => by dsimp only; omega) fun _ _ => by dsimp only; omega

/-- The marks of the intervals. -/
theorem computes_marks : Computes inL Layout.int.list (fun x => marks x.1 x.2) InDom
    (fun x => x.1.h) time := by
  have E := env₂ (fun x => x.1.n + 1) fun y => y.1.1.h
  have hb := num_bucket E (prices₂ (fun x => x.1.n + 1) _) (fun _ h => h.1) (snd (ident _ _ _ _)) (fun _ h => h.2)
    fun _ _ => le_rfl
  have hl := tabulate (C := entL) (env.succ_n 1 (by omega))
    (pair (natAbs hb) (pair (natConst 0 _ _ _)
      (pair (BoxProgram.mono (TreeFast.boolConst false) (fun _ h => h) 0 fun _ _ => by omega)
        (E.amt.cmul 64).1)))
    (fun x => x.1.h) (fun _ _ _ => le_rfl) 4 fun _ hx => vertices_time hx
  have hone : Computes inL Layout.int.list (fun _ => [1]) InDom (fun x => x.1.h) time :=
    BoxProgram.congr (tabulate (g := fun _ => (1 : ℤ)) (natConst 1 _ _ _)
      (Num.one (h := fun y : In × ℕ => y.1.1.h) (τ := fun _ => 0)).1 (fun _ => 0)
      (fun _ _ _ => le_rfl) 1 fun _ _ => by omega) fun _ _ => by simp
  refine scatter env.hh (env.succ_n 2 le_rfl) hl hone 2 (fun x hx => ⟨?_, ?_, ?_, ?_⟩) 6
    fun x hx => ?_
  · simp only [List.mem_map, List.mem_range]
    rintro e ⟨v, -, rfl⟩
    have h1 := bucket_nonneg x.1 x.2 v
    have h2 := bucket_lt x.1 x.2 v
    refine ⟨?_, by simp⟩
    dsimp only
    omega
  · simp only [List.mem_map, List.mem_range]
    rintro e ⟨v, -, rfl⟩
    exact le_rfl
  · intro z hz
    have hz : z = 1 := by simpa using hz
    subst hz
    simp
    omega
  · simp only [List.length_map, List.length_range]
    exact env.size_n 1 (by omega) x hx
  · simp only [List.length_map, List.length_range]
    have := n_le_time hx
    omega

theorem size_marks (x : In) (hx : InDom x) : ∀ z ∈ marks x.1 x.2,
    Nat.size z.natAbs ≤ 4 * (x.1.h + 1) := by
  intro z hz
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
  rw [psum_map_range _ _ _ (fun v => (bucket x.1 x.2 v).natAbs) fun _ => 0]
  have h1 : (∑ v ∈ Finset.range (x.1.n + 1), if (bucket x.1 x.2 v).natAbs = t then
      (if false = true then -([1] : List ℤ).getD 0 0 else ([1] : List ℤ).getD 0 0) else 0).natAbs ≤
      x.1.n + 1 := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simp)
    split_ifs <;> simp_all
  have h2 := env.size_n 1 (by omega) x hx
  have h3 := Nat.size_le_size h1
  omega

/-- The search for an interval that is not marked. -/
theorem computes_free : Computes inL .nat (fun x => freeOf x.1 (marks x.1 x.2)) InDom
    (fun x => x.1.h) time := by
  let D : In × List ℤ → Prop := fun y => InDom y.1 ∧ y.2 = marks y.1.1 y.1.2
  have E₁ : Env (inL.prod Layout.int.list) (fun y => y.1.1) D (fun y => y.1.1.h) (fun y => time y.1) :=
    ⟨fst (fst (ident _ _ _ _)), fun _ h => h.1.1, fun _ _ => rfl⟩
  have g0 := ident ((inL.prod Layout.int.list).prod (Layout.nat.prod .nat))
    (fun y => D y.1 ∧ y.2.2 < y.1.1.1.n + 2) (fun y => y.1.1.1.h) (fun _ => 0)
  have hv := Num.get (snd (fst g0)) (snd (snd g0)) (fun y hy => by
      rw [hy.1.2, marks, length_scat]; exact hy.2) 4 fun y hy z hz =>
    size_marks _ hy.1.1 z (hy.1.2 ▸ hz)
  have hs := foldRange (E₁.succ_n 2 le_rfl) (natConst 0 _ _ _)
    (BoxProgram.ite (eq hv Num.zero) (snd (snd g0)) (fst (snd g0))) 3
    fun y hy => n_le_time hy.1
  exact comp (F := fun x : In => (x, marks x.1 x.2)) hs (pair (ident _ _ _ _) computes_marks) 1
    (fun x hx => ⟨hx, rfl⟩) (fun _ _ => by dsimp only; omega) fun _ _ => by dsimp only; omega

theorem foldl_last (c : ℕ → Bool) : ∀ (l : List ℕ) (s : ℕ),
    (l.foldl (fun s i => if c i then i else s) s ∈ l ∧
      c (l.foldl (fun s i => if c i then i else s) s) = true) ∨
    (l.foldl (fun s i => if c i then i else s) s = s ∧ ∀ i ∈ l, c i = false)
  | [], s => by simp
  | i :: l, s => by
    rw [List.foldl_cons]
    rcases foldl_last c l (if c i then i else s) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rw [h1]
      cases hi : c i
      · right
        simpa [hi] using h2
      · left
        simp [hi]

theorem freeOf_le (A : StoredInstance) (M : List ℤ) : freeOf A M ≤ A.n + 2 := by
  rcases foldl_last (fun i => decide (M.getD i 0 = 0)) (List.range (A.n + 2)) 0 with h | h
  · exact (List.mem_range.1 h.1).le
  · exact h.1.trans_le (Nat.zero_le _)

/-- The rounded prices. -/
theorem computes_newPrices : Computes inL Layout.int.list (fun x => newPrices x.1 x.2) InDom
    (fun x => x.1.h) time := by
  let D : In × ℕ → Prop := fun y => InDom y.1 ∧ y.2 ≤ y.1.1.n + 2
  have E₁ : Env (inL.prod .nat) (fun y => y.1.1) D (fun y => y.1.1.h) (fun y => time y.1) :=
    ⟨fst (fst (ident _ _ _ _)), fun _ h => h.1.1, fun _ _ => rfl⟩
  have g0 := ident ((inL.prod .nat).prod .nat) (fun y => D y.1 ∧ y.2 < y.1.1.1.n + 1)
    (fun y => y.1.1.1.h) (fun y => y.1.1.1.h)
  have E₂ : Env ((inL.prod .nat).prod .nat) (fun y => y.1.1.1) (fun y => D y.1 ∧ y.2 < y.1.1.1.n + 1)
      (fun y => y.1.1.1.h) (fun y => y.1.1.1.h) :=
    ⟨fst (fst (fst g0)), fun _ h => h.1.1.1, fun _ _ => rfl⟩
  have hv := num_shifted E₂ (snd (fst (fst g0))) (fun _ h => h.1.1) (snd (fst g0))
    (fun _ h => h.1.2) (snd g0) (fun _ h => h.2) fun _ _ => le_rfl
  have hs := tabulate (E₁.succ_n 1 (by omega)) hv.1 (fun y => y.1.1.h) (fun _ _ _ => le_rfl) 4
    fun y hy => vertices_time hy.1
  exact comp (F := fun x : In => (x, freeOf x.1 (marks x.1 x.2))) hs
    (pair (ident _ _ _ _) computes_free) 1
    (fun x hx => ⟨hx, freeOf_le _ _⟩) (fun _ _ => by dsimp only; omega) fun _ _ => by dsimp only; omega

end RoundProgram

end MinCostFlowRandomizedNearLinear
