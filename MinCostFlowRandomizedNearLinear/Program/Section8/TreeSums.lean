module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeKeyed

/-!
# Helpers for Lemma 8.29: sums of weights

The program adds up the weights of every key.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## The sum of the weights of every key -/

/-- The sum of the weights with key `k`. -/
def weightAt (l : List (ℕ × ℕ)) (k : ℕ) : ℕ := ((l.filter fun a => a.1 = k).map Prod.snd).sum

/-- Add the weight of one entry. -/
def sumStep (t : List (ℕ × ℕ)) (a : ℕ × ℕ) : List (ℕ × ℕ) :=
  keyedInsert t a.1 ((keyedFind t a.1).getD 0 + a.2)

theorem weightAt_append (l l' : List (ℕ × ℕ)) (k : ℕ) :
    weightAt (l ++ l') k = weightAt l k + weightAt l' k := by
  simp [weightAt]

theorem weightAt_le (l : List (ℕ × ℕ)) (k : ℕ) : weightAt l k ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    unfold weightAt at ih ⊢
    by_cases h : a.1 = k
    · simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false, List.map_cons,
        List.sum_cons]
      omega

theorem sums_spec (l : List (ℕ × ℕ)) :
    IsKeyed (l.foldl sumStep []) ∧ (l.foldl sumStep []).length ≤ l.length ∧
      ∀ k, (keyedFind (l.foldl sumStep []) k).getD 0 = weightAt l k := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨List.Pairwise.nil, le_rfl, fun k => rfl⟩
  | append_singleton l a ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, sumStep]
    refine ⟨isKeyed_insert h1 _ _, (length_insert _ _ _).trans (by simpa using h2), fun k => ?_⟩
    rw [keyedFind_insert, weightAt_append, ← h3 k, h3 a.1]
    by_cases hk : k = a.1
    · subst hk
      rw [ite_eq_left rfl, h3]
      simp [weightAt]
    · rw [ite_eq_right hk]
      simp [weightAt, Ne.symm hk]

theorem computes_sums : Computes ((Layout.nat.prod .nat).list.prod .nat) Layout.nat.list
    (fun x : List (ℕ × ℕ) × ℕ => (List.range x.2).map fun k => weightAt x.1 k) (fun _ => True)
    (fun x => Nat.size x.1.length + Nat.size (x.1.map Prod.snd).sum)
    (fun x => (x.1.length + x.2) * (Nat.size x.1.length + 1)) := by
  obtain ⟨D, hnil, hfind, hins, -, -, -⟩ := exists_searchTree Layout.nat
  have hbits : ∀ (l : List (ℕ × ℕ)) (n : ℕ), l.length ≤ n →
      keyBits (l.foldl sumStep []) ≤ Nat.size n := fun l n h =>
    Nat.size_le_size ((sums_spec l).2.1.trans h)
  let d : (List (ℕ × ℕ) × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun p =>
    ∃ l₁ l₂, p.1.1 = l₁ ++ p.2.2 :: l₂ ∧ p.2.1 = l₁.foldl sumStep []
  have hstep : Computes (((Layout.nat.prod .nat).list.prod .nat).prod (D.prod (Layout.nat.prod .nat))) D
      (fun p => sumStep p.2.1 p.2.2) d
      (fun p => Nat.size p.1.1.length + Nat.size (p.1.1.map Prod.snd).sum) fun p => Nat.size p.1.1.length := by
    have hb : ∀ p, d p → IsKeyed p.2.1 ∧ keyBits p.2.1 ≤ Nat.size p.1.1.length ∧
        (keyedFind p.2.1 p.2.2.1).getD 0 + p.2.2.2 ≤ (p.1.1.map Prod.snd).sum := by
      rintro p ⟨l₁, l₂, h1, h2⟩
      rw [h2]
      refine ⟨(sums_spec l₁).1, hbits _ _ (by rw [h1]; simp), ?_⟩
      rw [(sums_spec l₁).2.2, h1]
      have := weightAt_le l₁ p.2.2.1
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    have ht : Computes (((Layout.nat.prod .nat).list.prod .nat).prod (D.prod (Layout.nat.prod .nat))) D
      (fun p => p.2.1) d (fun p => Nat.size p.1.1.length + Nat.size (p.1.1.map Prod.snd).sum)
      fun p => Nat.size p.1.1.length := fst (snd self)
    have hk : Computes (((Layout.nat.prod .nat).list.prod .nat).prod (D.prod (Layout.nat.prod .nat))) .nat
      (fun p => p.2.2.1) d (fun p => Nat.size p.1.1.length + Nat.size (p.1.1.map Prod.snd).sum)
      fun p => Nat.size p.1.1.length := fst (snd (snd self))
    have hw : Computes (((Layout.nat.prod .nat).list.prod .nat).prod (D.prod (Layout.nat.prod .nat))) .nat
      (fun p => p.2.2.2) d (fun p => Nat.size p.1.1.length + Nat.size (p.1.1.map Prod.snd).sum)
      fun p => Nat.size p.1.1.length := snd (snd (snd self))
    have hf := optionGetD (app (F := fun p : (List (ℕ × ℕ) × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ) => (p.2.1, p.2.2.1)) 1 hfind (pair ht hk) (fun p hp => (hb p hp).1)
      (fun p hp => by have := (hb p hp).2.1; dsimp only; omega)
      fun p hp => by have := (hb p hp).2.1; dsimp only; omega) (natConst 0)
    have hsmall : ∀ (p : (List (ℕ × ℕ) × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ)) a, a ≤ (p.1.1.map Prod.snd).sum →
        a < 2 ^ (1 * (Nat.size p.1.1.length + Nat.size (p.1.1.map Prod.snd).sum + 1)) := fun p a ha =>
      Nat.size_le.1 ((Nat.size_le_size ha).trans (by omega))
    exact app (F := fun p : (List (ℕ × ℕ) × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ) =>
      (p.2.1, p.2.2.1, (keyedFind p.2.1 p.2.2.1).getD 0 + p.2.2.2)) 1 hins (pair ht (pair hk (add 1 hf hw
      (fun p hp => hsmall p _ ((Nat.le_add_right _ _).trans (hb p hp).2.2))
      fun p hp => hsmall p _ ((Nat.le_add_left _ _).trans (hb p hp).2.2)))) (fun p hp => (hb p hp).1)
      (fun p hp => by have := (hb p hp).2.1; dsimp only; omega)
      fun p hp => by have := (hb p hp).2.1; dsimp only; omega
  have htree : Computes ((Layout.nat.prod .nat).list.prod .nat) D (fun x => x.1.foldl sumStep [])
      (fun _ => True) (fun x => Nat.size x.1.length + Nat.size (x.1.map Prod.snd).sum)
      (fun x => (x.1.length + x.2) * (Nat.size x.1.length + 1)) :=
    fold (l := fun x : List (ℕ × ℕ) × ℕ => x.1) (i := fun _ => []) (f := fun p => sumStep p.2.1 p.2.2) (d := d)
      (u := fun x => Nat.size x.1.length) 1 (fst self)
      (emptyTree hnil) hstep
      (fun x _ l₁ y l₂ h => ⟨l₁, l₂, h, rfl⟩) fun x _ => by
        rw [Nat.one_mul]
        exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_succ _)
  refine congr (F := fun x => (List.range x.2).map fun k => (keyedFind (x.1.foldl sumStep []) k).getD 0)
    (bind htree (G := fun p => (List.range p.1.2).map fun k => (keyedFind p.2 k).getD 0) ?_) (fun _ h => h)
    fun x _ => List.map_congr_left fun k _ => ((sums_spec x.1).2.2 k).symm
  have hT : ∀ x : List (ℕ × ℕ) × ℕ, x.2 * (Nat.size x.1.length + 1) ≤
      1 * ((x.1.length + x.2) * (Nat.size x.1.length + 1) + 1) := fun x => by
    rw [Nat.one_mul]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.le_succ _)
  refine map' (f := fun q : (((List (ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ) => (keyedFind q.1.2 q.2).getD 0)
    (u := fun p => Nat.size p.1.1.length) 1
    (range 1 (snd (fst self)) fun p _ => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hT p.1)) ?_
    fun p _ => by simpa using hT p.1
  refine optionGetD (app (F := fun q : ((List (ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × ℕ => (q.1.2, q.2)) 1 hfind (pair (snd (fst self)) (snd self)) ?_ ?_ ?_) (natConst 0)
  · rintro p ⟨⟨-, h⟩, -⟩
    rw [h]
    exact (sums_spec _).1
  · rintro p ⟨⟨-, h⟩, -⟩
    dsimp only
    rw [h]
    have := hbits p.1.1.1 _ le_rfl
    omega
  · rintro p ⟨⟨-, h⟩, -⟩
    dsimp only
    rw [h]
    have := hbits p.1.1.1 _ le_rfl
    omega

end TreeProgram

end MinCostFlowRandomizedNearLinear
