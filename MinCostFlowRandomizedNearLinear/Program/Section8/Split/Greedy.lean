module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Search

/-!
# The greedy choice (for Lemma 8.7)

"We send the excess of `C⁺` from vertices of `C` to the hub, with at most `(τ d_T(v) + ν_v) / 128` in
magnitude at each vertex `v` … a greedy choice works." The vertices come one after the other. Each takes as
much as it can of what is left for its top. The amounts that were already taken from a top are in a search
tree.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

/-- The number of magnitude at most `b` that is nearest to `y`. -/
def clamp (y : ℤ) (b : ℕ) : ℤ := if (b : ℤ) < y then b else if y < -b then -b else y

theorem clamp_le (y : ℤ) (b : ℕ) : (clamp y b).natAbs ≤ b := by
  unfold clamp; split_ifs <;> omega

theorem sub_clamp_le (y : ℤ) (b : ℕ) : (y - clamp y b).natAbs ≤ y.natAbs - b := by
  unfold clamp; split_ifs <;> omega

/-- The value of a key, and `0` for other keys. -/
def valAt (T : List (ℕ × ℤ)) (c : ℕ) : ℤ := (keyedFind T c).getD 0

theorem valAt_insert {T : List (ℕ × ℤ)} (h : IsKeyed T) (c : ℕ) (z : ℤ) (c' : ℕ) :
    valAt (keyedInsert T c z) c' = if c' = c then z else valAt T c' := by
  unfold valAt
  rw [keyedFind_insert h]
  split_ifs <;> rfl

/-- What was taken from every top, and what every vertex took. -/
abbrev Taken : Type := List (ℕ × ℤ) × List (ℕ × ℤ)

/-- The vertex `v` takes as much as it can. -/
def gstep (top : ℕ → ℕ) (b : ℕ → ℕ) (x : ℕ → ℤ) (s : Taken) (v : ℕ) : Taken :=
  (keyedInsert s.1 (top v) (valAt s.1 (top v) + clamp (x (top v) - valAt s.1 (top v)) (b v)),
    keyedInsert s.2 v (clamp (x (top v) - valAt s.1 (top v)) (b v)))

/-- The state after `t` vertices. -/
def takenAt (top : ℕ → ℕ) (b : ℕ → ℕ) (x : ℕ → ℤ) (t : ℕ) : Taken :=
  (List.range t).foldl (gstep top b x) ([], [])

/-- What the vertex `v` takes. -/
def greedy (n : ℕ) (top : ℕ → ℕ) (b : ℕ → ℕ) (x : ℕ → ℤ) (v : ℕ) : ℤ := valAt (takenAt top b x n).2 v

variable {top : ℕ → ℕ} {b : ℕ → ℕ} {x : ℕ → ℤ}

/-- What is true after `t` vertices. -/
structure TakenInv (top : ℕ → ℕ) (b : ℕ → ℕ) (x : ℕ → ℤ) (t : ℕ) (s : Taken) : Prop where
  keyed₁ : IsKeyed s.1
  keyed₂ : IsKeyed s.2
  length₁ : s.1.length ≤ t
  length₂ : s.2.length ≤ t
  used : ∀ c, valAt s.1 c = ∑ v ∈ Finset.range t with top v = c, valAt s.2 v
  le : ∀ v < t, (valAt s.2 v).natAbs ≤ b v
  rest : ∀ c, (x c - valAt s.1 c).natAbs ≤ (x c).natAbs - ∑ v ∈ Finset.range t with top v = c, b v

theorem takenInv (t : ℕ) : TakenInv top b x t (takenAt top b x t) := by
  induction t with
  | zero =>
    exact ⟨isKeyed_nil, isKeyed_nil, le_rfl, le_rfl, fun c => by simp [takenAt, valAt, keyedFind_nil],
      fun v h => absurd h (Nat.not_lt_zero v), fun c => by simp [takenAt, valAt, keyedFind_nil]⟩
  | succ t ih =>
    have e : takenAt top b x (t + 1) = gstep top b x (takenAt top b x t) t := by
      unfold takenAt; rw [List.range_succ, List.foldl_append]; rfl
    rw [e]
    generalize takenAt top b x t = s at ih
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    have hv1 : ∀ c, valAt (gstep top b x s t).1 c = if c = top t then
        valAt s.1 (top t) + clamp (x (top t) - valAt s.1 (top t)) (b t) else valAt s.1 c :=
      fun c => valAt_insert h1 _ _ c
    have hv2 : ∀ v, valAt (gstep top b x s t).2 v = if v = t then
        clamp (x (top t) - valAt s.1 (top t)) (b t) else valAt s.2 v := fun v => valAt_insert h2 _ _ v
    refine ⟨isKeyed_insert h1 _ _, isKeyed_insert h2 _ _, (length_insert_le _ _ _).trans (Nat.succ_le_succ h3),
      (length_insert_le _ _ _).trans (Nat.succ_le_succ h4), fun c => ?_, fun v hv => ?_, fun c => ?_⟩
    · have h8 : ∑ v ∈ Finset.range t with top v = c, valAt (gstep top b x s t).2 v =
          ∑ v ∈ Finset.range t with top v = c, valAt s.2 v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have := Finset.mem_range.1 (Finset.mem_filter.1 hv).1
        rw [hv2]
        exact ite_eq_right (by omega)
      rw [hv1, Finset.range_add_one, Finset.filter_insert]
      by_cases hc : top t = c
      · subst hc
        rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_insert (by simp), h8, ← h5, hv2]
        rw [ite_eq_left rfl]
        ring
      · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc, h8, h5]
    · rw [hv2]
      split_ifs with h
      · subst h; exact clamp_le _ _
      · exact h6 v (by omega)
    · rw [hv1, Finset.range_add_one, Finset.filter_insert]
      by_cases hc : top t = c
      · subst hc
        rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_insert (by simp)]
        have h8 := h7 (top t)
        have h9 := sub_clamp_le (x (top t) - valAt s.1 (top t)) (b t)
        rw [sub_sub] at h9
        omega
      · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc]
        exact h7 c

theorem greedy_le {n : ℕ} {v : ℕ} (hv : v < n) : (greedy n top b x v).natAbs ≤ b v := (takenInv n).le v hv

/-- **The greedy choice works.** -/
theorem sum_greedy {n : ℕ} {c : ℕ} (h : (x c).natAbs ≤ ∑ v ∈ Finset.range n with top v = c, b v) :
    ∑ v ∈ Finset.range n with top v = c, greedy n top b x v = x c := by
  have h1 := (takenInv (top := top) (b := b) (x := x) n).rest c
  have h2 := (takenInv (top := top) (b := b) (x := x) n).used c
  unfold greedy
  rw [← h2]
  omega

/-! ## The program -/

variable {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ}

theorem Lin.clamped {y : X → ℤ} {b : X → ℕ} (hy : Lin A .int y dom ℓ N (k + 1)) (hb : Lin A .nat b dom ℓ N (k + 1))
    (hyb : Bnd dom ℓ fun x => (y x).natAbs) (hbb : Bnd dom ℓ b) :
    Lin A .int (fun x => clamp (y x) (b x)) dom ℓ N (k + 1) := by
  have h1 : Lin A .int (fun x => (b x : ℤ)) dom ℓ N (k + 1) := hb.ofNat hbb
  have hb1 : Bnd dom ℓ fun x => ((b x : ℤ)).natAbs := hbb.of_le fun _ _ => by simp
  have h2 : Lin A .int (fun x => -(b x : ℤ)) dom ℓ N (k + 1) := h1.neg hb1
  have hb2 : Bnd dom ℓ fun x => (-(b x : ℤ)).natAbs := hbb.of_le fun _ _ => by simp
  exact Lin.dite (h1.ilt hy hb1 hyb) (h1.sub fun _ h => h.1)
    (Lin.dite ((hy.ilt h2 hyb hb2).sub fun _ h => h.1) (h2.sub fun _ h => h.1.1) (hy.sub fun _ h => h.1.1))

theorem Lin.valued {T : X → List (ℕ × ℤ)} {q : X → ℕ}
    (h : Lin A Layout.int.option (fun x => keyedFind (T x) (q x)) dom ℓ N k) :
    Lin A .int (fun x => valAt (T x) (q x)) dom ℓ N k :=
  (Lin.cases (H := fun p => p.2) 0 h (Lin.intConst 0) Lin.arg).congr (fun _ h => h) fun x _ => by
    unfold valAt; cases keyedFind (T x) (q x) <;> rfl

/-- **The greedy choice.** -/
theorem Lin.greedied {n B Y : X → ℕ} {top b : X → ℕ → ℕ} {x : X → ℕ → ℤ} (hn : Lin A .nat n dom ℓ N (k + 1))
    (htop : Lin (A.prod .nat) .nat (fun p => top p.1 p.2) (fun p => dom p.1 ∧ p.2 < n p.1) (fun p => ℓ p.1)
      (fun _ => 0) (k + 1))
    (hb : Lin (A.prod .nat) .nat (fun p => b p.1 p.2) (fun p => dom p.1 ∧ p.2 < n p.1) (fun p => ℓ p.1)
      (fun _ => 0) (k + 1))
    (hx : Lin (A.prod .nat) .int (fun p => x p.1 (top p.1 p.2)) (fun p => dom p.1 ∧ p.2 < n p.1) (fun p => ℓ p.1)
      (fun _ => 0) (k + 1))
    (K : ℕ) (hnN : ∀ x, dom x → n x ≤ K * (N x + 1)) (hnb : Bnd dom ℓ n) (hB : Bnd dom ℓ B) (hY : Bnd dom ℓ Y)
    (hbB : ∀ x, dom x → ∀ v < n x, b x v ≤ B x) (hxY : ∀ z, dom z → ∀ v < n z, (x z (top z v)).natAbs ≤ Y z) :
    Lin A Layout.int.list (fun z => tab (n z) (greedy (n z) (top z) (b z) (x z))) dom ℓ N (k + 1) := by
  obtain ⟨D, tnil, tfind, tins, -, -, -⟩ := exists_tree Layout.int
  have h1 : Lin A (D.prod D) (fun z => takenAt (top z) (b z) (x z) (n z)) dom ℓ N (k + 1) := by
    let dom' : X × Taken × ℕ → Prop := fun p => dom p.1 ∧ p.2.2 < n p.1 ∧
      TakenInv (top p.1) (b p.1) (x p.1) p.2.2 p.2.1
    refine Lin.fold' (S := D.prod D) (B := .nat) (dom' := dom')
      (f := fun p => gstep (top p.1) (b p.1) (x p.1) p.2.1 p.2.2) (tnil.pair tnil) (hn.range K hnN) ?_ K
      (fun z hz p y q e => ?_) fun z hz => by rw [List.length_range]; exact hnN z hz
    · have hs := (Lin.arg (A := A) (B := (D.prod D).prod .nat) (dom' := dom') (ℓ' := fun p => ℓ p.1)
        (N' := fun _ => 0) (k := k + 1))
      have hp : Lin (A.prod ((D.prod D).prod .nat)) (A.prod .nat) (fun p => (p.1, p.2.2)) dom' (fun p => ℓ p.1)
          (fun _ => 0) (k + 1) := (Lin.id (A := A.prod ((D.prod D).prod .nat))).fst.pair hs.snd
      have hd : ∀ p, dom' p → dom p.1 ∧ p.2.2 < n p.1 := fun _ h => ⟨h.1, h.2.1⟩
      have htop' := htop.comp hp hd 1 (fun _ _ => by dsimp only; omega) fun _ _ => Nat.zero_le _
      have hb' := hb.comp hp hd 1 (fun _ _ => by dsimp only; omega) fun _ _ => Nat.zero_le _
      have hx' := hx.comp hp hd 1 (fun _ _ => by dsimp only; omega) fun _ _ => Nat.zero_le _
      have bn : Bnd dom' (fun p => ℓ p.1) fun p => n p.1 := hnb.lift (p := Prod.fst) fun _ h => h.1
      have bB : Bnd dom' (fun p => ℓ p.1) fun p => B p.1 := hB.lift (p := Prod.fst) fun _ h => h.1
      have bY : Bnd dom' (fun p => ℓ p.1) fun p => Y p.1 := hY.lift (p := Prod.fst) fun _ h => h.1
      have l1 : Bnd dom' (fun p => ℓ p.1) fun p => p.2.1.1.length :=
        bn.of_le fun _ h => h.2.2.length₁.trans h.2.1.le
      have l2 : Bnd dom' (fun p => ℓ p.1) fun p => p.2.1.2.length :=
        bn.of_le fun _ h => h.2.2.length₂.trans h.2.1.le
      have hu := Lin.valued (tfind hs.fst.fst htop' (fun _ h => h.2.2.keyed₁) l1)
      have hr : ∀ p, dom' p → (x p.1 (top p.1 p.2.2) - valAt p.2.1.1 (top p.1 p.2.2)).natAbs ≤ Y p.1 :=
        fun p h => (h.2.2.rest _).trans ((Nat.sub_le _ _).trans (hxY _ h.1 _ h.2.1))
      have bu : Bnd dom' (fun p => ℓ p.1) fun p => (valAt p.2.1.1 (top p.1 p.2.2)).natAbs :=
        (bY.add bY).of_le fun p h => by have := hr p h; have := hxY _ h.1 _ h.2.1; omega
      have bx : Bnd dom' (fun p => ℓ p.1) fun p => (x p.1 (top p.1 p.2.2)).natAbs :=
        bY.of_le fun p h => hxY _ h.1 _ h.2.1
      have bb : Bnd dom' (fun p => ℓ p.1) fun p => b p.1 p.2.2 := bB.of_le fun p h => hbB _ h.1 _ h.2.1
      have hc := Lin.clamped (hx'.isub hu bx bu) hb' (bY.of_le hr) bb
      exact (tins hs.fst.fst htop' (hu.iadd hc bu (bb.of_le fun _ _ => clamp_le _ _)) (fun _ h => h.2.2.keyed₁) l1).pair
        (tins hs.fst.snd hs.snd hc (fun _ h => h.2.2.keyed₂) l2)
    · obtain ⟨e1, e2, e3⟩ := range_split e
      have h2 := takenInv (top := top z) (b := b z) (x := x z) p.length
      unfold takenAt at h2
      rw [← e1] at h2
      subst e2
      exact ⟨hz, e3, h2⟩
  refine h1.snd.bring (Lin.table' (f := fun z => greedy (n z) (top z) (b z) (x z)) hn.left ?_ K hnN)
  refine Lin.valued (T := fun p : X × ℕ => (takenAt (top p.1) (b p.1) (x p.1) (n p.1)).2)
    (tfind (by stored) Lin.arg (fun p _ => (takenInv _).keyed₂) ?_)
  exact (hnb.lift (p := Prod.fst) fun _ h => h.1).of_le fun p _ => (takenInv _).length₂

end SplitProgram

end MinCostFlowRandomizedNearLinear
