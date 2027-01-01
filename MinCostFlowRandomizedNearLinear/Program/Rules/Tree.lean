module

public import CslibFrontier.Computability.WordRAM.Realization.Basic

/-!
# One program for all numbers of passes

A `Memory.Prog` is a tree without infinite branches. A loop with at most `n` passes is a tree `T n`, but
the number of passes that suffices can depend on the memory, and a program does not know the memory before
it reads it. This file shows that one tree still does the work of all `T n`.

The idea: guess the memory, take the number of passes that suffices for the guess, and follow that tree.
When the program reads a cell that it had only guessed, it learns the cell and makes a new guess. There
are finitely many cells to learn, so this ends.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {β : Type}

/-- Run a program. The result does not depend on the word size. -/
abbrev runs (s : Memory.State) (t : Memory.Prog β) : β × Memory.State × List Memory.Op :=
  (Memory.spec 0).runClient s t

/-- The memory with the cells of `U` as in `k` and all other cells as in `m`. -/
def mix (U : Finset ℕ) (k m : ℕ → ℕ) (φ : ℕ) : Memory.State :=
  ⟨fun a => if a ∈ U then k a else m a, φ⟩

/-- The rest of the program `t` after the operation `o` with the answer `z`. -/
def contAt (o : Memory.Op) (t : Memory.Prog β) (z : o.Result) : Memory.Prog β :=
  match t with
  | .pure b => .pure b
  | .liftBind o' c => if h : o = o' then c (h ▸ z) else .liftBind o' c

theorem contAt_liftBind (o : Memory.Op) (c : o.Result → Memory.Prog β) (z : o.Result) :
    contAt o (.liftBind o c) z = c z := by
  simp [contAt]

theorem runs_liftBind (s : Memory.State) (o : Memory.Op) (c : o.Result → Memory.Prog β) :
    runs s (.liftBind o c) =
      ((runs (Memory.step s o).1 (c (Memory.step s o).2)).1,
        (runs (Memory.step s o).1 (c (Memory.step s o).2)).2.1,
        o :: (runs (Memory.step s o).1 (c (Memory.step s o).2)).2.2) := rfl

theorem eq_pure_of_runs {s : Memory.State} {t : Memory.Prog β} {b : β}
    (h : runs s t = runs s (.pure b)) : t = .pure b := by
  cases t with
  | pure a => exact congrArg _ (congrArg Prod.fst h)
  | liftBind o c => exact absurd (congrArg (fun r => r.2.2) h) (List.cons_ne_nil _ _)

theorem eq_liftBind_of_runs {s : Memory.State} {t : Memory.Prog β} {o : Memory.Op}
    {c : o.Result → Memory.Prog β} (h : runs s t = runs s (.liftBind o c)) :
    ∃ c' : o.Result → Memory.Prog β, t = .liftBind o c' := by
  cases t with
  | pure a => exact absurd (congrArg (fun r => r.2.2) h).symm (List.cons_ne_nil _ _)
  | liftBind o' c' =>
    have ho : o' = o := (List.cons.inj (congrArg (fun r => r.2.2) h)).1
    subst ho
    exact ⟨c', rfl⟩

theorem runs_liftBind_inj {s : Memory.State} {o : Memory.Op} {c c' : o.Result → Memory.Prog β} :
    runs s (.liftBind o c) = runs s (.liftBind o c') ↔
      runs (Memory.step s o).1 (c (Memory.step s o).2) =
        runs (Memory.step s o).1 (c' (Memory.step s o).2) := by
  rw [runs_liftBind, runs_liftBind]
  constructor
  · intro h
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · intro h
    rw [h]

/-- On all memories with the cells `U` as in `𝒦` and the other cells as in `𝓜`, the trees `T n` run in
the same way for all `n ≥ N k`. -/
def Stable (U : Finset ℕ) (𝒦 𝓜 : Set (ℕ → ℕ)) (φ : ℕ) (N : (ℕ → ℕ) → ℕ) (T : ℕ → Memory.Prog β) :
    Prop :=
  ∀ k ∈ 𝒦, ∀ m ∈ 𝓜, ∀ n, N k ≤ n → runs (mix U k m φ) (T n) = runs (mix U k m φ) (T (N k))

/-- One tree does the work of all `T n`. -/
def HasTree (U : Finset ℕ) (𝒦 𝓜 : Set (ℕ → ℕ)) (φ : ℕ) (N : (ℕ → ℕ) → ℕ) (T : ℕ → Memory.Prog β) :
    Prop :=
  ∃ q : Memory.Prog β, ∀ k ∈ 𝒦, ∀ m ∈ 𝓜, runs (mix U k m φ) q = runs (mix U k m φ) (T (N k))

/-- After the operation `o` with the answer `z`, the possible memories are described by `U'`, `𝒦'`, `𝓜'`
and `φ'`. -/
structure StepTo (o : Memory.Op) (z : o.Result) (U U' : Finset ℕ) (𝒦 𝒦' 𝓜 𝓜' : Set (ℕ → ℕ))
    (φ φ' : ℕ) : Prop where
  back : ∀ k ∈ 𝒦', ∀ m' ∈ 𝓜', k ∈ 𝒦 ∧ ∃ m ∈ 𝓜, Memory.step (mix U k m φ) o = (mix U' k m' φ', z)
  forth : ∀ k ∈ 𝒦, ∀ m ∈ 𝓜, (Memory.step (mix U k m φ) o).2 = z →
    k ∈ 𝒦' ∧ ∃ m' ∈ 𝓜', (Memory.step (mix U k m φ) o).1 = mix U' k m' φ'

/-- If all trees start with `o`, it is enough to treat every answer on its own. -/
theorem HasTree.of_step {U : Finset ℕ} {𝒦 𝓜 : Set (ℕ → ℕ)} {φ : ℕ} {N : (ℕ → ℕ) → ℕ}
    {T : ℕ → Memory.Prog β} (hT : Stable U 𝒦 𝓜 φ N T) (o : Memory.Op)
    (head : ∀ k ∈ 𝒦, ∀ m ∈ 𝓜, ∀ n, N k ≤ n → ∃ c : o.Result → Memory.Prog β, T n = .liftBind o c)
    (h : ∀ z : o.Result, ∃ U' 𝒦' 𝓜' φ', StepTo o z U U' 𝒦 𝒦' 𝓜 𝓜' φ φ' ∧
      (Stable U' 𝒦' 𝓜' φ' N (fun n => contAt o (T n) z) →
        HasTree U' 𝒦' 𝓜' φ' N (fun n => contAt o (T n) z))) :
    HasTree U 𝒦 𝓜 φ N T := by
  have key : ∀ z : o.Result, ∃ q : Memory.Prog β, ∀ k ∈ 𝒦, ∀ m ∈ 𝓜,
      (Memory.step (mix U k m φ) o).2 = z → runs (Memory.step (mix U k m φ) o).1 q =
        runs (Memory.step (mix U k m φ) o).1 (contAt o (T (N k)) z) := by
    intro z
    obtain ⟨U', 𝒦', 𝓜', φ', hs, hq⟩ := h z
    obtain ⟨q, hq⟩ := hq fun k hk m' hm' n hn => by
      obtain ⟨hk, m, hm, hst⟩ := hs.back k hk m' hm'
      obtain ⟨c, hc⟩ := head k hk m hm n hn
      obtain ⟨c', hc'⟩ := head k hk m hm (N k) le_rfl
      have := hT k hk m hm n hn
      rw [hc, hc', runs_liftBind_inj, hst] at this
      simpa only [hc, hc', contAt_liftBind] using this
    refine ⟨q, fun k hk m hm hz => ?_⟩
    obtain ⟨hk', m', hm', hst⟩ := hs.forth k hk m hm hz
    rw [hst]
    exact hq k hk' m' hm'
  choose q hq using key
  refine ⟨.liftBind o q, fun k hk m hm => ?_⟩
  obtain ⟨c, hc⟩ := head k hk m hm (N k) le_rfl
  have := hq _ k hk m hm rfl
  rw [hc, contAt_liftBind] at this
  rw [hc, runs_liftBind_inj]
  exact this

theorem mix_apply (U : Finset ℕ) (k m : ℕ → ℕ) (φ a : ℕ) :
    (mix U k m φ).mem a = if a ∈ U then k a else m a := rfl

/-- The program learns the cell `a`. -/
theorem mix_erase {U : Finset ℕ} {a : ℕ} (ha : a ∈ U) (k m : ℕ → ℕ) (φ : ℕ) :
    mix (U.erase a) k (Function.update m a (k a)) φ = mix U k m φ := by
  refine Memory.State.ext (funext fun b => ?_) rfl
  simp only [mix_apply]
  by_cases hb : b = a
  · subst hb
    simp [ha]
  · simp [hb]

theorem stepTo_read_mem {U : Finset ℕ} {𝒦 𝓜 : Set (ℕ → ℕ)} {φ a : ℕ} (ha : a ∈ U) (z : ℕ) :
    StepTo (.read a) z U (U.erase a) 𝒦 {k ∈ 𝒦 | k a = z} 𝓜 ((fun m => Function.update m a z) '' 𝓜)
      φ φ where
  back := by
    rintro k ⟨hk, rfl⟩ _ ⟨m, hm, rfl⟩
    refine ⟨hk, m, hm, ?_⟩
    simp only [Memory.step_read, mix_erase ha, mix_apply, ha, ite_true]
  forth := by
    intro k hk m hm hz
    have hz : k a = z := by simpa [mix_apply, ha] using hz
    exact ⟨⟨hk, hz⟩, _, ⟨m, hm, rfl⟩, by subst hz; exact (mix_erase ha k m φ).symm⟩

theorem stepTo_read_not_mem {U : Finset ℕ} {𝒦 𝓜 : Set (ℕ → ℕ)} {φ a : ℕ} (ha : a ∉ U) (z : ℕ) :
    StepTo (.read a) z U U 𝒦 𝒦 𝓜 {m ∈ 𝓜 | m a = z} φ φ where
  back := by
    rintro k hk m ⟨hm, rfl⟩
    exact ⟨hk, m, hm, by simp [mix_apply, ha]⟩
  forth := by
    intro k hk m hm hz
    exact ⟨hk, m, ⟨hm, by simpa [mix_apply, ha] using hz⟩, rfl⟩

theorem stepTo_write {U : Finset ℕ} {𝒦 𝓜 : Set (ℕ → ℕ)} {φ a v : ℕ} (z : Unit) :
    StepTo (.write a v) z U (U.erase a) 𝒦 𝒦 𝓜 ((fun m => Function.update m a v) '' 𝓜) φ φ := by
  have key : ∀ k m, Memory.step (mix U k m φ) (.write a v) =
      (mix (U.erase a) k (Function.update m a v) φ, z) := by
    intro k m
    refine Prod.ext (Memory.State.ext (funext fun b => ?_) rfl) rfl
    simp only [Memory.step_write, mix_apply]
    by_cases hb : b = a
    · subst hb
      simp
    · simp [hb, mix_apply]
  refine ⟨?_, fun k hk m hm _ => ⟨hk, _, ⟨m, hm, rfl⟩, by rw [key]⟩⟩
  rintro k hk _ ⟨m, hm, rfl⟩
  exact ⟨hk, m, hm, key k m⟩

theorem stepTo_alloc {U : Finset ℕ} {𝒦 𝓜 : Set (ℕ → ℕ)} {φ : ℕ} (hU : ∀ a ∈ U, a < φ) (n : ℕ) :
    StepTo (.alloc n) φ U U 𝒦 𝒦 𝓜 ((fun m => clear m φ n) '' 𝓜) φ (φ + n) := by
  have key : ∀ k m, Memory.step (mix U k m φ) (.alloc n) = (mix U k (clear m φ n) (φ + n), φ) := by
    intro k m
    refine Prod.ext (Memory.State.ext (funext fun b => ?_) rfl) rfl
    by_cases hb : b ∈ U
    · have h1 := hU b hb
      have h2 : ¬ φ ≤ b := by omega
      simp [mix, clear, hb, h2]
    · simp [mix, clear, hb]
  refine ⟨?_, fun k hk m hm _ => ⟨hk, _, ⟨m, hm, rfl⟩, by rw [key]⟩⟩
  rintro k hk _ ⟨m, hm, rfl⟩
  exact ⟨hk, m, hm, key k m⟩

theorem stepTo_allocDirty {U : Finset ℕ} {𝒦 𝓜 : Set (ℕ → ℕ)} {φ : ℕ} (n : ℕ) :
    StepTo (.allocDirty n) φ U U 𝒦 𝒦 𝓜 𝓜 φ (φ + n) :=
  ⟨fun _ hk m hm => ⟨hk, m, hm, rfl⟩, fun _ hk m hm _ => ⟨hk, m, hm, rfl⟩⟩

/-- An answer that never comes. -/
theorem stepTo_empty {U : Finset ℕ} {𝒦 𝓜 : Set (ℕ → ℕ)} {φ : ℕ} (o : Memory.Op) (z : o.Result)
    (h : ∀ k m, (Memory.step (mix U k m φ) o).2 ≠ z) : StepTo o z U U 𝒦 ∅ 𝓜 ∅ φ φ :=
  ⟨fun _ hk => hk.elim, fun k _ m _ hz => (h k m hz).elim⟩

theorem HasTree.of_empty {U : Finset ℕ} {𝒦 𝓜 : Set (ℕ → ℕ)} {φ : ℕ} {N : (ℕ → ℕ) → ℕ}
    {T : ℕ → Memory.Prog β} (h : 𝒦 = ∅ ∨ 𝓜 = ∅) : HasTree U 𝒦 𝓜 φ N T := by
  refine ⟨T 0, fun k hk m hm => ?_⟩
  rcases h with rfl | rfl
  · exact hk.elim
  · exact hm.elim

/-- Trees that agree with each other from `N k` on have a common tree. The induction is over the set `U` of
the cells that are only guessed, and then over the tree that belongs to the guess `k₀`. -/
theorem hasTree (n : ℕ) : ∀ (U : Finset ℕ), U.card ≤ n → ∀ (𝒦 𝓜 : Set (ℕ → ℕ)) (φ : ℕ)
    (N : (ℕ → ℕ) → ℕ) (T : ℕ → Memory.Prog β), (∀ a ∈ U, a < φ) → Stable U 𝒦 𝓜 φ N T →
    HasTree U 𝒦 𝓜 φ N T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hn 𝒦 𝓜 φ N T hU hT
  rcases 𝒦.eq_empty_or_nonempty with h𝒦 | ⟨k₀, hk₀⟩
  · exact .of_empty (.inl h𝒦)
  -- learning a cell of `U`
  have learn : ∀ a ∈ U, ∀ (𝒦' 𝓜' : Set (ℕ → ℕ)) (φ' : ℕ) (T' : ℕ → Memory.Prog β),
      (∀ a ∈ U, a < φ') → Stable (U.erase a) 𝒦' 𝓜' φ' N T' → HasTree (U.erase a) 𝒦' 𝓜' φ' N T' := by
    intro a ha 𝒦' 𝓜' φ' T' hU' hT'
    have hc := Finset.card_erase_lt_of_mem ha
    exact ih _ (hc.trans_le hn) _ le_rfl _ _ _ _ _ (fun b hb => hU' b (Finset.mem_of_mem_erase hb)) hT'
  obtain ⟨t, ht⟩ : ∃ t, T (N k₀) = t := ⟨_, rfl⟩
  induction t generalizing T φ 𝓜 with
  | pure b =>
    rcases 𝓜.eq_empty_or_nonempty with h𝓜 | ⟨m₀, hm₀⟩
    · exact .of_empty (.inr h𝓜)
    refine ⟨.pure b, fun k hk m hm => ?_⟩
    have h1 : T (max (N k) (N k₀)) = .pure b :=
      eq_pure_of_runs ((hT k₀ hk₀ m₀ hm₀ _ (le_max_right _ _)).trans (by rw [ht]))
    rw [← hT k hk m hm _ (le_max_left _ (N k₀)), h1]
  | liftBind o c iht =>
    rcases 𝓜.eq_empty_or_nonempty with h𝓜 | ⟨m₀, hm₀⟩
    · exact .of_empty (.inr h𝓜)
    have head : ∀ k ∈ 𝒦, ∀ m ∈ 𝓜, ∀ n, N k ≤ n →
        ∃ c : o.Result → Memory.Prog β, T n = .liftBind o c := by
      intro k hk m hm n hn
      obtain ⟨c', h1⟩ := eq_liftBind_of_runs
        ((hT k₀ hk₀ m₀ hm₀ _ (le_max_right (N k) (N k₀))).trans (by rw [ht]))
      exact eq_liftBind_of_runs ((hT k hk m hm n hn).trans
        ((hT k hk m hm _ (le_max_left _ (N k₀))).symm.trans (by rw [h1])))
    have hc : ∀ z, contAt o (T (N k₀)) z = c z := fun z => by rw [ht]; exact contAt_liftBind o c z
    refine HasTree.of_step hT o head fun z => ?_
    cases o with
    | read a =>
      by_cases ha : a ∈ U
      · exact ⟨_, _, _, _, stepTo_read_mem ha z, learn a ha _ _ _ _ hU⟩
      · exact ⟨_, _, _, _, stepTo_read_not_mem ha z, fun h => iht z _ _ _ hU h (hc z)⟩
    | write a v =>
      refine ⟨_, _, _, _, stepTo_write z, fun h => ?_⟩
      by_cases ha : a ∈ U
      · exact learn a ha _ _ _ _ hU h
      · rw [Finset.erase_eq_of_notMem ha] at h ⊢
        exact iht z _ _ _ hU h (hc z)
    | alloc n =>
      by_cases hz : z = φ
      · subst hz
        exact ⟨_, _, _, _, stepTo_alloc hU n,
          fun h => iht z _ _ _ (fun a ha => (hU a ha).trans_le (Nat.le_add_right _ _)) h (hc z)⟩
      · exact ⟨_, _, _, _, stepTo_empty _ z fun _ _ h => hz h.symm, fun _ => .of_empty (.inl rfl)⟩
    | allocDirty n =>
      by_cases hz : z = φ
      · subst hz
        exact ⟨_, _, _, _, stepTo_allocDirty n,
          fun h => iht z _ _ _ (fun a ha => (hU a ha).trans_le (Nat.le_add_right _ _)) h (hc z)⟩
      · exact ⟨_, _, _, _, stepTo_empty _ z fun _ _ h => hz h.symm, fun _ => .of_empty (.inl rfl)⟩

end MinCostFlowRandomizedNearLinear
