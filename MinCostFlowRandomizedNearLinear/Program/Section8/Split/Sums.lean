module

public import MinCostFlowRandomizedNearLinear.Program.Section8.Split.Bucket

/-!
# The sums of the columns of a sparse matrix (for Lemma 8.7)

A row is a list of columns with signs. `csum D rows g c` is the sum of the entries of column `c`, where the
entries of row `r` are multiplied by `g r`. All numbers `L(C)`, all normalizers and all excesses are such
sums.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitProgram

/-- The number `g` with the sign `neg`. -/
def signed (neg : Bool) (g : ℤ) : ℤ := if neg then -g else g

theorem natAbs_signed (neg : Bool) (g : ℤ) : (signed neg g).natAbs = g.natAbs := by
  cases neg <;> simp [signed]

/-- The sum of column `c`. -/
def csum (D : ℕ) (rows : ℕ → List (ℕ × Bool)) (g : ℕ → ℤ) (c : ℕ) : ℤ :=
  ((List.range D).map fun r =>
    (((rows r).filter fun a => decide (a.1 = c)).map fun a => signed a.2 (g r)).sum).sum

/-- All entries with their columns. -/
def centries (D : ℕ) (rows : ℕ → List (ℕ × Bool)) (g : ℕ → ℤ) : List (ℕ × ℤ) :=
  (tab D fun r => (rows r).map fun a => (a.1, signed a.2 (g r))).flatten

theorem sum_centries (D : ℕ) (rows : ℕ → List (ℕ × Bool)) (g : ℕ → ℤ) (c : ℕ) :
    (((centries D rows g).filter fun a => decide (a.1 = c)).map Prod.snd).sum = csum D rows g c := by
  unfold centries csum tab
  induction List.range D with
  | nil => rfl
  | cons r l ih =>
    rw [List.map_cons, List.flatten_cons, List.filter_append, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons, List.filter_map, List.map_map]
    rfl

theorem length_flatten_le {Y : Type*} (l : List (List Y)) (b : ℕ) (h : ∀ a ∈ l, a.length ≤ b) :
    l.flatten.length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul]
    have := h a List.mem_cons_self
    have := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    omega

theorem length_centries_le {D : ℕ} {rows : ℕ → List (ℕ × Bool)} (g : ℕ → ℤ) {b : ℕ}
    (h : ∀ r < D, (rows r).length ≤ b) : (centries D rows g).length ≤ D * b := by
  refine (length_flatten_le _ b fun a ha => ?_).trans (by rw [length_tab])
  obtain ⟨r, hr, rfl⟩ := mem_tab.1 ha
  rw [List.length_map]; exact h r hr

/-- The groups of different keys have together at most the length of the list. -/
theorem sum_length_bucket_le {Y : Type*} (l : List (ℕ × Y)) {qs : List ℕ} (h : qs.Nodup) :
    ((bucket l qs).map List.length).sum ≤ l.length := by
  induction l with
  | nil => simp [bucket]
  | cons a l ih =>
    have h1 : ((bucket (a :: l) qs).map List.length).sum =
        ((bucket l qs).map List.length).sum + (qs.map fun q => if a.1 = q then 1 else 0).sum := by
      unfold bucket
      clear ih h
      induction qs with
      | nil => rfl
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons] at *
        rw [ih]
        by_cases hq : a.1 = q <;> simp [hq] <;> omega
    have h2 : (qs.map fun q => if a.1 = q then 1 else 0).sum ≤ 1 := by
      clear h1 ih
      induction qs with
      | nil => simp
      | cons q qs ih =>
        rw [List.nodup_cons] at h
        rw [List.map_cons, List.sum_cons]
        by_cases hq : a.1 = q
        · have : (qs.map fun q => if a.1 = q then 1 else 0).sum = 0 := by
            refine List.sum_eq_zero fun x hx => ?_
            obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hx
            exact ite_eq_right fun h' => h.1 (by rw [← hq, h']; exact hq')
          simp [hq] at this ⊢
          exact this
        · have := ih h.2
          simp [hq] at this ⊢
          exact this
    rw [h1, List.length_cons]
    omega

theorem mem_centries {D : ℕ} {rows : ℕ → List (ℕ × Bool)} {g : ℕ → ℤ} {a : ℕ × ℤ}
    (h : a ∈ centries D rows g) : ∃ r < D, ∃ b ∈ rows r, a = (b.1, signed b.2 (g r)) := by
  obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 h
  obtain ⟨r, hr, rfl⟩ := mem_tab.1 hl
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact ⟨r, hr, b, hb, rfl⟩

theorem sum_natAbs_le (l : List ℤ) (b : ℕ) (h : ∀ a ∈ l, a.natAbs ≤ b) : (l.map Int.natAbs).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    have := h a List.mem_cons_self
    have := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    omega

variable {X : Type} {A : Layout X} {dom : X → Prop} {ℓ N : X → ℕ} {k : ℕ}

theorem Lin.sgn {Y : Type} {A : Layout Y} {dom : Y → Prop} {ℓ N : Y → ℕ} {neg : Y → Bool} {g : Y → ℤ}
    (hn : Lin A .bool neg dom ℓ N (k + 1)) (hg : Lin A .int g dom ℓ N (k + 1))
    (hb : Bnd dom ℓ fun y => (g y).natAbs) :
    Lin A .int (fun y => signed (neg y) (g y)) dom ℓ N (k + 1) :=
  hn.ite ((hg.neg hb).sub fun _ h => h.1) (hg.sub fun _ h => h.1)

/-- **The sums of the columns.** -/
theorem Lin.csums {n D G : X → ℕ} {rows : X → ℕ → List (ℕ × Bool)} {g : X → ℕ → ℤ}
    (hn : Lin A .nat n dom ℓ N (k + 1)) (hD : Lin A .nat D dom ℓ N (k + 1))
    (hrows : Lin (A.prod .nat) (Layout.nat.prod .bool).list (fun p => rows p.1 p.2)
      (fun p => dom p.1 ∧ p.2 < D p.1) (fun p => ℓ p.1) (fun _ => 0) (k + 1))
    (hg : Lin (A.prod .nat) .int (fun p => g p.1 p.2)
      (fun p => dom p.1 ∧ p.2 < D p.1) (fun p => ℓ p.1) (fun _ => 0) (k + 1))
    (K : ℕ) (hnN : ∀ x, dom x → n x ≤ K * (N x + 1)) (hDN : ∀ x, dom x → D x ≤ K * (N x + 1))
    (hlen : ∀ x, dom x → ∀ r < D x, (rows x r).length ≤ K * (ℓ x + 1)) (hDb : Bnd dom ℓ D)
    (hcol : ∀ x, dom x → ∀ r < D x, ∀ a ∈ rows x r, a.1 < n x) (hnb : Bnd dom ℓ n) (hGb : Bnd dom ℓ G)
    (hG : ∀ x, dom x → ∀ r < D x, (g x r).natAbs ≤ G x) :
    Lin A Layout.int.list (fun x => tab (n x) (csum (D x) (rows x) (g x))) dom ℓ N (k + 2) := by
  let N' : X → ℕ := fun x => (N x + 1) * (ℓ x + 1)
  have hN' : ∀ x, N x + 1 ≤ N' x := fun x => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  -- the entries of one row
  have h1 : Lin (A.prod .nat) (Layout.nat.prod .int).list
      (fun p => (rows p.1 p.2).map fun a => (a.1, signed a.2 (g p.1 p.2)))
      (fun p => dom p.1 ∧ p.2 < D p.1) (fun p => ℓ p.1) (fun p => ℓ p.1) (k + 1) := by
    refine Lin.bring (hg.up 0 (fun _ _ => Nat.zero_le _) le_rfl) ?_
    refine Lin.map' (f := fun q => (q.2.1, signed q.2.2 (g q.1.1 q.1.2)))
      (hrows.up 0 (fun _ _ => Nat.zero_le _) le_rfl).left ?_ K fun p hp => hlen p.1 hp.1 p.2 hp.2
    refine Lin.arg.fst.pair (Lin.sgn Lin.arg.snd ?_ ?_)
    · stored
    · exact (hGb.lift (p := fun q : (X × ℕ) × ℕ × Bool => q.1.1) fun _ h => h.1.1).of_le fun q h =>
        hG q.1.1 h.1.1 q.1.2 h.1.2
  have hDK : ∀ x, dom x → D x * (K * (ℓ x + 1)) ≤ K * K * N' x := fun x hx =>
    calc D x * (K * (ℓ x + 1)) ≤ (K * (N x + 1)) * (K * (ℓ x + 1)) := Nat.mul_le_mul_right _ (hDN x hx)
      _ = _ := by ring
  have hupN : ∀ x, dom x → ∀ c, c ≤ K * (N x + 1) → c ≤ K * (N' x + 1) := fun x _ c h =>
    h.trans (Nat.mul_le_mul_left _ ((hN' x).trans (Nat.le_succ _)))
  have hn' : Lin A .nat n dom ℓ N' (k + 1) := hn.up 1 (fun x _ => by have := hN' x; omega) le_rfl
  have hD' : Lin A .nat D dom ℓ N' (k + 1) := hD.up 1 (fun x _ => by have := hN' x; omega) le_rfl
  have hlen' : ∀ x, dom x → (centries (D x) (rows x) (g x)).length ≤ K * K * N' x := fun x hx =>
    (length_centries_le (g x) (hlen x hx)).trans (hDK x hx)
  -- all entries
  have h2 : Lin A (Layout.nat.prod .int).list (fun x => centries (D x) (rows x) (g x)) dom ℓ N' (k + 1) := by
    refine Lin.flatten (Lin.table (N' := fun p => ℓ p.1) hD' h1 (2 * K) (fun x hx => ?_) fun x hx => ?_)
      (K + K * K) fun x hx => ?_
    · exact (hupN x hx _ (hDN x hx)).trans (Nat.mul_le_mul_right _ (by omega))
    · change ((List.range (D x)).map fun _ => ℓ x + 1).sum ≤ _
      rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      calc D x * (ℓ x + 1) ≤ (K * (N x + 1)) * (ℓ x + 1) := Nat.mul_le_mul_right _ (hDN x hx)
        _ = K * N' x := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.le_succ _)
    · rw [length_tab, Nat.add_mul]
      exact Nat.add_le_add (hupN x hx _ (hDN x hx)) ((hlen' x hx).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have hlb : Bnd dom ℓ fun x => (centries (D x) (rows x) (g x)).length :=
    (hDb.mul ((Bnd.const K).mul (Bnd.self.add (.const 1)))).of_le fun x hx => length_centries_le (g x) (hlen x hx)
  -- the groups
  have h3 : Lin A Layout.int.list.list (fun x => bucket (centries (D x) (rows x) (g x)) (List.range (n x)))
      dom ℓ N' (k + 1) := by
    refine h2.groups (hn'.range K fun x hx => hupN x hx _ (hnN x hx)) (K + K * K) (fun x hx => ?_)
      (fun x hx => ?_) hlb ?_
    · exact (hlen' x hx).trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))
    · rw [List.length_range]
      exact (hupN x hx _ (hnN x hx)).trans (Nat.mul_le_mul_right _ (by omega))
    · refine (hnb.lift (p := fun q : X × (ℕ × ℤ) => q.1) fun _ h => h.1).of_le fun q hq => ?_
      obtain ⟨r, hr, b, hb, e⟩ := mem_centries hq.2
      rw [e]
      exact (hcol q.1 hq.1 r hr b hb).le
  -- the sums
  let b : X → ℕ := fun x => (centries (D x) (rows x) (g x)).length * G x
  have hmem : ∀ x, dom x → ∀ y ∈ bucket (centries (D x) (rows x) (g x)) (List.range (n x)),
      y.length ≤ (centries (D x) (rows x) (g x)).length ∧ ∀ a ∈ y, a.natAbs ≤ G x := by
    intro x hx y hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    refine ⟨by rw [List.length_map]; exact List.length_filter_le _ _, fun a ha => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r, hr, b, hb, e⟩ := mem_centries (List.mem_filter.1 hp).1
    rw [e]
    change (signed b.2 (g x r)).natAbs ≤ _
    rw [natAbs_signed]
    exact hG x hx r hr
  refine Lin.pull ((Lin.map (f := fun p => p.2.sum) (N' := fun p => p.2.length) h3
    (Lin.sum (b := fun p => b p.1) Lin.arg ((hlb.mul hGb).lift (p := Prod.fst) fun _ h => h.1)
      (fun p hp => ?_) 1 fun p _ => by omega) (2 * K + K * K) fun x hx => ?_).congr (fun _ h => h) fun x _ => ?_)
  · obtain ⟨h4, h5⟩ := hmem p.1 hp.1 p.2 hp.2
    exact (sum_natAbs_le p.2 _ h5).trans (Nat.mul_le_mul_right _ h4)
  · have h6 := sum_length_bucket_le (centries (D x) (rows x) (g x)) (List.nodup_range (n := n x))
    have h7 : ∀ l : List (List ℤ), (l.map fun y => y.length + 1).sum = (l.map List.length).sum + l.length :=
      fun l => by
        induction l with
        | nil => rfl
        | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]; omega
    rw [h7]
    have h8 : (bucket (centries (D x) (rows x) (g x)) (List.range (n x))).length = n x := by simp [bucket]
    rw [h8, Nat.add_mul]
    have h9 := hupN x hx _ (hnN x hx)
    have h10 := hlen' x hx
    have h11 : K * K * N' x ≤ K * K * (N' x + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h12 : 2 * K * (N' x + 1) = K * (N' x + 1) + K * (N' x + 1) := by ring
    omega
  · unfold bucket tab
    rw [List.map_map]
    exact List.map_congr_left fun c _ => (sum_centries _ _ _ c).symm

end SplitProgram

end MinCostFlowRandomizedNearLinear
