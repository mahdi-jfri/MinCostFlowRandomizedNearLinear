module

public import MinCostFlowRandomizedNearLinear.Program.SearchTree

/-!
# Tools for the program of Lemma 8.15

Rules for functions that take `O(size)` word operations (`TreeLog`), facts about sorted lists with keys,
and a rule for loops.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PairProgram

variable {X Y Z V σ : Type*}

/-! ## Functions of the same input -/

section Rules

variable {A : Layout X} {B : Layout Y} {C : Layout Z} {dom : X → Prop} {size : X → ℕ}

/-- Apply an operation `G` to the result of `F`. -/
theorem op {G : Y → Z} {dom' : Y → Prop} {sz tm : Y → ℕ} (K : ℕ) (hG : Computes B C G dom' sz tm)
    {F : X → Y} (hF : TreeLog A B F dom size) (hdom : ∀ x, dom x → dom' (F x))
    (hsz : ∀ x, dom x → sz (F x) ≤ K * (size x + 1))
    (htm : ∀ x, dom x → tm (F x) ≤ K * (size x + 1)) :
    TreeLog A C (fun x => G (F x)) dom size := by
  have h1 : ∀ x, size x ≤ (K + 1) * (size x + 1) := fun x =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
  have h2 : ∀ x, K * (size x + 1) ≤ (K + 1) * (size x + 1) := fun x =>
    Nat.mul_le_mul_right _ (Nat.le_succ K)
  have hF' : Computes A B F dom (fun x => (K + 1) * (size x + 1)) size :=
    hF.weaken 1 (fun _ h => h) (fun _ _ => rfl) (fun x _ => by have := h1 x; omega) fun x _ => by omega
  refine (Computes.comp hG hF' hdom fun x hx => (hsz x hx).trans (h2 x)).weaken (K + 1)
    (fun _ h => h) (fun _ _ => rfl) (fun x _ => le_rfl) fun x hx => ?_
  have := htm x hx
  have e : (K + 1) * (size x + 1) = K * (size x + 1) + (size x + 1) := by ring
  omega

theorem pair {F : X → Y} {G : X → Z} (hF : TreeLog A B F dom size) (hG : TreeLog A C G dom size) :
    TreeLog A (B.prod C) (fun x => (F x, G x)) dom size :=
  (Computes.pair hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega) fun _ _ => by omega

theorem fst {F : X → Y × Z} (hF : TreeLog A (B.prod C) F dom size) :
    TreeLog A B (fun x => (F x).1) dom size :=
  op 0 (TreeFast.id (B.prod C) (fun _ => True) fun _ => 0).fst hF (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem snd {F : X → Y × Z} (hF : TreeLog A (B.prod C) F dom size) :
    TreeLog A C (fun x => (F x).2) dom size :=
  op 0 (TreeFast.id (B.prod C) (fun _ => True) fun _ => 0).snd hF (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem self : TreeLog A A (fun x => x) dom size := (TreeFast.id A dom size).log

/-- A branch. -/
theorem ite {c : X → Bool} {F G : X → Y} (hc : TreeLog A .bool c dom size)
    (hF : TreeLog A B F (fun x => dom x ∧ c x = true) size)
    (hG : TreeLog A B G (fun x => dom x ∧ c x = false) size) :
    TreeLog A B (fun x => if c x then F x else G x) dom size :=
  (Computes.ite hc hF hG).weaken 2 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
    fun _ _ => by omega

theorem const (n : ℕ) : TreeLog A .nat (fun _ => n) dom size := (TreeFast.natConst n).log

theorem lt {F G : X → ℕ} (hF : TreeLog A .nat F dom size) (hG : TreeLog A .nat G dom size) :
    TreeLog A .bool (fun x => decide (F x < G x)) dom size :=
  op 0 (treeFast_lt fun _ => 0) (pair hF hG) (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

theorem eq {F G : X → ℕ} (hF : TreeLog A .nat F dom size) (hG : TreeLog A .nat G dom size) :
    TreeLog A .bool (fun x => decide (F x = G x)) dom size :=
  op (G := fun y : ℕ × ℕ => decide (y.1 = y.2)) 0
    ((TreeFast.id (Layout.nat.prod .nat) (fun _ => True) fun _ => 0).fst.eq
      (TreeFast.id (Layout.nat.prod .nat) (fun _ => True) fun _ => 0).snd)
    (pair hF hG) (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem and {c d : X → Bool} (hc : TreeLog A .bool c dom size) (hd : TreeLog A .bool d dom size) :
    TreeLog A .bool (fun x => c x && d x) dom size :=
  (ite hc (hd.mono (fun _ h => h.1) fun _ _ => rfl) (TreeFast.boolConst false).log).mono (fun _ h => h)
    fun x _ => by cases c x <;> rfl

/-- A number with at most `K (s + 1)` binary digits. -/
def Small (K s a : ℕ) : Prop := Nat.size a ≤ K * (s + 1)

theorem small_of_lt {K s a : ℕ} (h : a < 2 ^ (K * (s + 1))) : Small K s a := Nat.size_le.2 h

theorem add (K : ℕ) {F G : X → ℕ} (hF : TreeLog A .nat F dom size) (hG : TreeLog A .nat G dom size)
    (h1 : ∀ x, dom x → Small K (size x) (F x)) (h2 : ∀ x, dom x → Small K (size x) (G x)) :
    TreeLog A .nat (fun x => F x + G x) dom size :=
  op (2 * K) computes_add (pair hF hG) (fun _ _ => trivial)
    (fun x hx => by
      have := h1 x hx; have := h2 x hx; unfold Small at *; unfold bits₂
      rw [Nat.mul_assoc]; dsimp only; omega) fun _ _ => Nat.zero_le _

theorem sub (K : ℕ) {F G : X → ℕ} (hF : TreeLog A .nat F dom size) (hG : TreeLog A .nat G dom size)
    (h1 : ∀ x, dom x → Small K (size x) (F x)) (h2 : ∀ x, dom x → Small K (size x) (G x)) :
    TreeLog A .nat (fun x => F x - G x) dom size :=
  op (2 * K) computes_sub (pair hF hG) (fun _ _ => trivial)
    (fun x hx => by
      have := h1 x hx; have := h2 x hx; unfold Small at *; unfold bits₂
      rw [Nat.mul_assoc]; dsimp only; omega) fun _ _ => Nat.zero_le _

theorem mul (K : ℕ) {F G : X → ℕ} (hF : TreeLog A .nat F dom size) (hG : TreeLog A .nat G dom size)
    (h1 : ∀ x, dom x → Small K (size x) (F x)) (h2 : ∀ x, dom x → Small K (size x) (G x)) :
    TreeLog A .nat (fun x => F x * G x) dom size :=
  op (2 * K) computes_mul (pair hF hG) (fun _ _ => trivial)
    (fun x hx => by
      have := h1 x hx; have := h2 x hx; unfold Small at *; unfold bits₂
      rw [Nat.mul_assoc]; dsimp only; omega)
    fun x hx => by
      have := h2 x hx; unfold Small at *; rw [Nat.mul_assoc]; dsimp only; omega

theorem shift (K : ℕ) {F G : X → ℕ} (hF : TreeLog A .nat F dom size) (hG : TreeLog A .nat G dom size)
    (h1 : ∀ x, dom x → Small K (size x) (F x)) (h2 : ∀ x, dom x → G x ≤ K * (size x + 1)) :
    TreeLog A .nat (fun x => F x * 2 ^ G x) dom size :=
  op (2 * K) computes_shiftLeft (pair hF hG) (fun _ _ => trivial)
    (fun x hx => by
      have := h1 x hx; have := h2 x hx; unfold Small at *
      rw [Nat.mul_assoc]; dsimp only; omega) fun _ _ => Nat.zero_le _

/-- Entry `i` of a list. -/
theorem get (y₀ : Y) {F : X → List Y} {G : X → ℕ} (hF : TreeLog A B.list F dom size)
    (hG : TreeLog A .nat G dom size) (h : ∀ x, dom x → G x < (F x).length) :
    TreeLog A B (fun x => (F x).getD (G x) y₀) dom size :=
  (op 0 (Computes.get B y₀ fun _ => 0) (pair hF hG) h (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _).mono (fun _ h => h) fun _ _ => by simp [List.getD]

theorem isSome {F : X → Option Y} (hF : TreeLog A B.option F dom size) :
    TreeLog A .bool (fun x => (F x).isSome) dom size :=
  op 0 (Computes.rewire (A := B.option) (B := .bool) (F := Option.isSome) (dom := fun _ => True)
    (fun _ => 0) (fun _ => Fin.last _) (by
      intro o v s _ h
      have := h.1
      change v (Fin.last _) = _
      rw [this]
      cases o <;> rfl)) hF (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem getD {F : X → Option Y} (y₀ : Y) (hF : TreeLog A B.option F dom size)
    (h : ∀ x, dom x → (F x).isSome = true) : TreeLog A B (fun x => (F x).getD y₀) dom size :=
  op 0 (Computes.rewire (A := B.option) (B := B) (F := fun o => o.getD y₀)
    (dom := fun o => o.isSome = true) (fun _ => 0) (fun i => i.castSucc) (by
      intro o v s ho h
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 ho
      exact h.2 y rfl)) hF h (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _

theorem optNone : TreeLog A B.option (fun _ => none) dom size :=
  (Computes.const (B := B.option) (none : Option Y) (fun _ => 0)
    (fun s => ⟨by simp, by simp⟩) dom size).weaken 1 (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => by omega) fun _ _ => Nat.zero_le _

theorem optSome {F : X → Y} (hF : TreeLog A B F dom size) :
    TreeLog A B.option (fun x => some (F x)) dom size :=
  op (G := fun y : Y × ℕ => some y.1) (dom' := fun y => y.2 = 1) 0
    (Computes.rewire (A := B.prod .nat) (B := B.option) (F := fun y : Y × ℕ => some y.1)
      (fun _ => 0) (fun i => i) (by
        rintro ⟨y, n⟩ v s hn ⟨h1, h2⟩
        change n = 1 at hn
        subst hn
        refine ⟨h2, ?_⟩
        rintro _ ⟨rfl⟩
        exact h1)) (pair hF (const 1)) (fun _ _ => rfl) (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

end Rules

/-! ## Loops -/

/-- Replace `s` by `f s` as long as `go s` holds. -/
noncomputable def iter (go : σ → Bool) (f : σ → σ) (s : σ) : σ :=
  open scoped Classical in if h : ∃ n, go (f^[n] s) = false then f^[Nat.find h] s else s

theorem iter_stop {go : σ → Bool} {f : σ → σ} {s : σ} (h : go s = false) : iter go f s = s := by
  classical
  have h' : ∃ n, go (f^[n] s) = false := ⟨0, h⟩
  rw [iter, dite_eq_left h', (Nat.find_eq_zero h').2 h]
  rfl

theorem iter_step {go : σ → Bool} {f : σ → σ} {s : σ} (h : go s = true)
    (hex : ∃ n, go (f^[n] (f s)) = false) : iter go f s = iter go f (f s) := by
  classical
  have h' : ∃ n, go (f^[n] s) = false := by
    obtain ⟨n, hn⟩ := hex
    exact ⟨n + 1, hn⟩
  rw [iter, iter, dite_eq_left h', dite_eq_left hex]
  have : Nat.find h' = Nat.find hex + 1 := Nat.find_comp_succ h' hex (by simp [h])
  rw [this]
  rfl

/-- The loop ends if a number goes down in each pass. -/
theorem iter_ends {go : σ → Bool} {f : σ → σ} {Inv : σ → Prop} {μ : σ → ℕ}
    (h : ∀ s, Inv s → go s = true → Inv (f s) ∧ μ (f s) < μ s) (s : σ) (hs : Inv s) :
    ∃ n, go (f^[n] s) = false := by
  induction hm : μ s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    cases hg : go s
    · exact ⟨0, hg⟩
    · obtain ⟨h1, h2⟩ := h s hs hg
      obtain ⟨n, hn⟩ := ih _ (hm ▸ h2) (f s) h1 rfl
      exact ⟨n + 1, hn⟩

/-- What holds before the loop and is kept by every pass holds after the loop. -/
theorem iter_induct {go : σ → Bool} {f : σ → σ} {Inv : σ → Prop} {μ : σ → ℕ}
    (h : ∀ s, Inv s → go s = true → Inv (f s) ∧ μ (f s) < μ s) (s : σ) (hs : Inv s) :
    Inv (iter go f s) ∧ go (iter go f s) = false := by
  induction hm : μ s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    cases hg : go s
    · rw [iter_stop hg]; exact ⟨hs, hg⟩
    · obtain ⟨h1, h2⟩ := h s hs hg
      rw [iter_step hg (iter_ends h _ h1)]
      exact ih _ (hm ▸ h2) (f s) h1 rfl

/-- The rule for loops, with an invariant and a bound `T` on the time that pays for every pass. -/
theorem computes_iter {A : Layout X} {S : Layout σ} {go : X × σ → Bool} {f : X × σ → σ}
    {Inv : X × σ → Prop} {size t T : X × σ → ℕ}
    (hgo : Computes (A.prod S) Layout.bool go Inv size t)
    (hf : Computes (A.prod S) S f (fun x => Inv x ∧ go x = true) size t)
    (hstop : ∀ x, Inv x → t x + 1 ≤ T x)
    (hstep : ∀ x, Inv x → go x = true →
      Inv (x.1, f x) ∧ size (x.1, f x) ≤ size x ∧ t x + 1 + T (x.1, f x) ≤ T x) :
    Computes (A.prod S) S (fun x => iter (fun s => go (x.1, s)) (fun s => f (x.1, s)) x.2) Inv size T := by
  refine Computes.loop hgo hf (fun x hx hg => ⟨(hstep x hx hg).1, (hstep x hx hg).2.1⟩)
    (fun x hx hg => ⟨iter_stop hg, hstop x hx⟩) fun x hx hg => ⟨?_, (hstep x hx hg).2.2⟩
  refine iter_step (go := fun s => go (x.1, s)) (f := fun s => f (x.1, s)) (s := x.2) hg
    (iter_ends (go := fun s => go (x.1, s)) (f := fun s => f (x.1, s)) (Inv := fun s => Inv (x.1, s))
      (μ := fun s => T (x.1, s)) ?_ _ (hstep x hx hg).1)
  intro s hs hg
  have := hstep (x.1, s) hs hg
  exact ⟨this.1, by have := this.2.2; dsimp only at this ⊢; omega⟩

/-! ## A loop over a list -/

/-- A loop over the list `l x` that starts with `s₀ x`. The invariant speaks about the entries that are
done. Every pass takes `O(size)` word operations. -/
theorem computes_fold {A : Layout X} {S : Layout σ} {B : Layout Y} {f : X × σ × Y → σ}
    {dom : X → Prop} {size : X → ℕ} {t : X → ℕ} {l : X → List Y} {s₀ : X → σ}
    (Inv : X → List Y → σ → Prop) {dom' : X × σ × Y → Prop}
    (hf : TreeLog (A.prod (S.prod B)) S f dom' fun y => size y.1)
    (hs : Computes A S s₀ dom size t) (hl : Computes A B.list l dom size t)
    (h0 : ∀ x, dom x → Inv x [] (s₀ x))
    (hstep : ∀ x, dom x → ∀ d y r s, l x = d ++ y :: r → Inv x d s →
      dom' (x, s, y) ∧ Inv x (d ++ [y]) (f (x, s, y))) :
    Computes A S (fun x => (l x).foldl (fun s y => f (x, s, y)) (s₀ x)) dom size
        (fun x => t x + (l x).length * (size x + 1)) ∧
      ∀ x, dom x → Inv x (l x) ((l x).foldl (fun s y => f (x, s, y)) (s₀ x)) := by
  have key : ∀ x, dom x → ∀ r d s, l x = d ++ r → Inv x d s →
      FoldDom f dom' x s r ∧ foldCost f (fun y => size y.1) x s r = r.length * (size x + 1) ∧
        Inv x (l x) (r.foldl (fun s y => f (x, s, y)) s) := by
    intro x hx r
    induction r with
    | nil => intro d s hd hi; rw [List.append_nil] at hd; exact ⟨trivial, by simp [foldCost], hd ▸ hi⟩
    | cons y r ih =>
      intro d s hd hi
      obtain ⟨h1, h2⟩ := hstep x hx d y r s hd hi
      obtain ⟨g1, g2, g3⟩ := ih (d ++ [y]) _ (by simp [hd]) h2
      refine ⟨⟨h1, g1⟩, ?_, g3⟩
      rw [foldCost, g2, List.length_cons]
      ring
  refine ⟨?_, fun x hx => (key x hx (l x) [] _ rfl (h0 x hx)).2.2⟩
  refine (Computes.comp (G := fun x : X × σ × List Y => x.2.2.foldl (fun s y => f (x.1, s, y)) x.2.1)
    (Computes.foldl (size := size) hf)
    ((TreeFast.id A dom size).weaken (time' := t) 1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => by omega)
      (fun _ _ => Nat.zero_le _) |>.pair (hs.pair hl))
    (fun x hx => (key x hx (l x) [] _ rfl (h0 x hx)).1) (fun _ _ => le_rfl)).weaken 3 (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => by omega) fun x hx => ?_
  have := (key x hx (l x) [] _ rfl (h0 x hx)).2.1
  dsimp only
  rw [this]
  omega

/-! ## Lists with keys -/

theorem mem_insert {l : List (ℕ × V)} {k : ℕ} {v : V} {a : ℕ × V} :
    a ∈ keyedInsert l k v ↔ a = (k, v) ∨ (a ∈ l ∧ a.1 ≠ k) := by
  simp only [keyedInsert, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | h | h)
    · exact .inr ⟨h.1, h.2.ne⟩
    · exact .inl h
    · exact .inr ⟨h.1, h.2.ne'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact .inr (.inl h)
    · rcases lt_or_gt_of_ne h' with h' | h'
      · exact .inl ⟨h, h'⟩
      · exact .inr (.inr ⟨h, h'⟩)

theorem mem_erase {l : List (ℕ × V)} {k : ℕ} {a : ℕ × V} :
    a ∈ keyedErase l k ↔ a ∈ l ∧ a.1 ≠ k := by
  simp [keyedErase]

theorem isKeyed_insert {l : List (ℕ × V)} (h : IsKeyed l) (k : ℕ) (v : V) :
    IsKeyed (keyedInsert l k v) := by
  unfold IsKeyed keyedInsert
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨fun a ha => ?_, h.filter _⟩, fun a ha b hb => ?_⟩
  · simpa using (List.mem_filter.1 ha).2
  · have h1 : a.1 < k := by simpa using (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · exact h1.trans (by simpa using (List.mem_filter.1 hb).2)

theorem isKeyed_erase {l : List (ℕ × V)} (h : IsKeyed l) (k : ℕ) : IsKeyed (keyedErase l k) :=
  h.filter _

theorem keyed_nodup {l : List (ℕ × V)} (h : IsKeyed l) : l.Nodup :=
  h.imp fun hab e => absurd hab (by rw [e]; exact lt_irrefl _)

theorem keyed_nodup_keys {l : List (ℕ × V)} (h : IsKeyed l) : (l.map Prod.fst).Nodup :=
  List.pairwise_map.2 (h.imp fun hab => hab.ne)

theorem keyed_eq_of_mem {l : List (ℕ × V)} (h : IsKeyed l) {k : ℕ} {v v' : V} (h1 : (k, v) ∈ l)
    (h2 : (k, v') ∈ l) : v = v' := by
  have := List.inj_on_of_nodup_map (keyed_nodup_keys h) h1 h2 rfl
  exact congrArg Prod.snd this

/-- Two sorted lists with the same entries are equal. -/
theorem keyed_ext {l l' : List (ℕ × V)} (h : IsKeyed l) (h' : IsKeyed l')
    (hm : ∀ a, a ∈ l ↔ a ∈ l') : l = l' := by
  refine List.Perm.eq_of_pairwise (le := fun a b : ℕ × V => a.1 < b.1) ?_ h h'
    ((List.perm_ext_iff_of_nodup (keyed_nodup h) (keyed_nodup h')).2 hm)
  intro a b _ _ hab hba
  exact absurd (hab.trans hba) (lt_irrefl _)

theorem find_eq_some {l : List (ℕ × V)} (h : IsKeyed l) {k : ℕ} {v : V} :
    keyedFind l k = some v ↔ (k, v) ∈ l := by
  unfold keyedFind
  constructor
  · intro hf
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hf
    have h1 : a.1 = k := by simpa using List.find?_some ha
    exact h1 ▸ List.mem_of_find?_eq_some ha
  · intro hm
    cases hf : l.find? fun a => a.1 == k with
    | none => exact absurd (List.find?_eq_none.1 hf _ hm) (by simp)
    | some a =>
      have h1 : a.1 = k := by simpa using List.find?_some hf
      have h2 : (k, a.2) ∈ l := h1 ▸ List.mem_of_find?_eq_some hf
      simp [keyed_eq_of_mem h hm h2]

theorem find_eq_none {l : List (ℕ × V)} {k : ℕ} :
    keyedFind l k = none ↔ ∀ v, (k, v) ∉ l := by
  unfold keyedFind
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h v hm
    exact h _ hm (by simp)
  · rintro h ⟨a, v⟩ hm he
    have : a = k := by simpa using he
    exact h v (this ▸ hm)

theorem find_insert {l : List (ℕ × V)} (h : IsKeyed l) (k k' : ℕ) (v : V) :
    keyedFind (keyedInsert l k v) k' = if k' = k then some v else keyedFind l k' := by
  ext u
  rw [find_eq_some (isKeyed_insert h k v), mem_insert]
  split_ifs with hk
  · subst hk; simp [eq_comm]
  · rw [find_eq_some h]; simp [hk]

/-- A sorted list with keys below `N` has at most `N` entries. -/
theorem keyed_length_le {l : List (ℕ × V)} (h : IsKeyed l) {N : ℕ} (hN : ∀ a ∈ l, a.1 < N) :
    l.length ≤ N := by
  have h1 := (List.subperm_of_subset (keyed_nodup_keys h) (l₂ := List.range N) (by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
    exact List.mem_range.2 (hN a ha))).length_le
  simpa using h1

theorem keyed_keyBits_le {l : List (ℕ × V)} (h : IsKeyed l) {c : ℕ} (hN : ∀ a ∈ l, a.1 < 2 ^ c) :
    keyBits l ≤ c + 1 := by
  unfold keyBits
  rw [Nat.size_le]
  exact (keyed_length_le h hN).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self c))

/-- The least key is less than or equal to every key. -/
theorem keyed_head_le {l : List (ℕ × V)} (h : IsKeyed l) {a b : ℕ × V} (ha : l.head? = some a)
    (hb : b ∈ l) : a.1 ≤ b.1 := by
  cases l with
  | nil => simp at ha
  | cons c l =>
    rw [List.head?_cons] at ha
    obtain rfl := Option.some_injective _ ha
    rcases List.mem_cons.1 hb with rfl | hb
    · exact le_rfl
    · exact ((List.pairwise_cons.1 h).1 b hb).le

end PairProgram

end MinCostFlowRandomizedNearLinear
