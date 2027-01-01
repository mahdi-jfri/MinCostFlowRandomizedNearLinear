module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeKeyed

/-!
# Helpers for Lemma 8.29: the place of a query in a list

The program finds for each query its first place in a list.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## The place of a query in a list -/

/-- Remember the place of entry `i`, if its value is new. -/
def placeStep (p : (List ℕ × List ℕ) × List (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  if (keyedFind p.2.1 (p.1.1.getD p.2.2 0)).isSome then p.2.1 else
    keyedInsert p.2.1 (p.1.1.getD p.2.2 0) p.2.2

/-- The places of the first `j` entries. -/
def places (x : List ℕ × List ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  (List.range j).foldl (fun t i => placeStep (x, t, i)) []

theorem places_succ (x : List ℕ × List ℕ) (j : ℕ) : places x (j + 1) = placeStep (x, places x j, j) := by
  simp [places, List.range_succ]

theorem places_spec (x : List ℕ × List ℕ) (j : ℕ) (hj : j ≤ x.1.length) :
    IsKeyed (places x j) ∧ (places x j).length ≤ j ∧
      ∀ k, keyedFind (places x j) k = if x.1.idxOf k < j then some (x.1.idxOf k) else none := by
  induction j with
  | zero => exact ⟨List.Pairwise.nil, le_rfl, fun k => rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hlt : j < x.1.length := hj
    have hget : x.1.getD j 0 = x.1[j] := by simp [List.getD_eq_getElem?_getD, hlt]
    have hle : x.1.idxOf x.1[j] ≤ j := by
      by_contra h
      have := List.not_of_lt_findIdx (p := fun a => a == x.1[j]) (xs := x.1) (i := j)
        (by simpa [List.idxOf] using h)
      simp at this
    have key : ∀ k, x.1.idxOf k = j → k = x.1[j] := fun k hk => by
      have h4 : x.1.idxOf k < x.1.length := by omega
      have := List.getElem_idxOf h4
      simp only [hk] at this
      exact this.symm
    rw [places_succ, placeStep]
    dsimp only
    rw [hget]
    by_cases h4 : x.1.idxOf x.1[j] < j
    · rw [ite_eq_left (by rw [h3, ite_eq_left h4]; rfl)]
      refine ⟨h1, by omega, fun k => ?_⟩
      rw [h3]
      by_cases hk : x.1.idxOf k = j
      · have h5 := key k hk
        rw [← h5] at h4
        omega
      · simp only [show x.1.idxOf k < j + 1 ↔ x.1.idxOf k < j by omega]
    · rw [ite_eq_right (by rw [h3, ite_eq_right h4]; simp)]
      have h4 : x.1.idxOf x.1[j] = j := by omega
      refine ⟨isKeyed_insert h1 _ _, (length_insert _ _ _).trans (by omega), fun k => ?_⟩
      rw [keyedFind_insert, h3]
      by_cases hk : k = x.1[j]
      · rw [ite_eq_left hk, hk, h4, ite_eq_left (Nat.lt_succ_self j)]
      · have : x.1.idxOf k ≠ j := fun h5 => hk (key k h5)
        rw [ite_eq_right hk]
        simp only [show x.1.idxOf k < j + 1 ↔ x.1.idxOf k < j by omega]

theorem computes_lookup : Computes (Layout.nat.list.prod Layout.nat.list) Layout.nat.list
    (fun x : List ℕ × List ℕ => x.2.map fun k => x.1.idxOf k) (fun _ => True)
    (fun x => Nat.size x.1.length)
    (fun x => (x.1.length + x.2.length) * (Nat.size x.1.length + 1)) := by
  obtain ⟨D, hnil, hfind, hins, -, -, -⟩ := exists_searchTree Layout.nat
  have hT : ∀ x : List ℕ × List ℕ, x.1.length * (Nat.size x.1.length + 1) ≤
      1 * ((x.1.length + x.2.length) * (Nat.size x.1.length + 1) + 1) := fun x => by
    rw [Nat.one_mul]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_succ _)
  have hT' : ∀ x : List ℕ × List ℕ, x.2.length * (Nat.size x.1.length + 1) ≤
      1 * ((x.1.length + x.2.length) * (Nat.size x.1.length + 1) + 1) := fun x => by
    rw [Nat.one_mul]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.le_succ _)
  have hbits : ∀ (x : List ℕ × List ℕ) j, j ≤ x.1.length →
      keyBits (places x j) ≤ 1 * (Nat.size x.1.length + 1) := fun x j hj => by
    have := Nat.size_le_size ((places_spec x j hj).2.1.trans hj)
    unfold keyBits
    omega
  -- One pass of the loop that builds the tree.
  let d : (List ℕ × List ℕ) × List (ℕ × ℕ) × ℕ → Prop := fun p =>
    p.2.2 < p.1.1.length ∧ p.2.1 = places p.1 p.2.2
  have hstep : Computes ((Layout.nat.list.prod Layout.nat.list).prod (D.prod .nat)) D placeStep d
      (fun p => Nat.size p.1.1.length) fun p => Nat.size p.1.1.length := by
    have ht : Computes ((Layout.nat.list.prod Layout.nat.list).prod (D.prod .nat)) D (fun p => p.2.1) d
      (fun p => Nat.size p.1.1.length) fun p => Nat.size p.1.1.length := fst (snd self)
    have hi : Computes ((Layout.nat.list.prod Layout.nat.list).prod (D.prod .nat)) .nat (fun p => p.2.2) d
      (fun p => Nat.size p.1.1.length) fun p => Nat.size p.1.1.length := snd (snd self)
    have hk := get 0 (fst (fst self)) hi fun p (hp : d p) => hp.1
    have hb : ∀ p, d p → IsKeyed p.2.1 ∧ keyBits p.2.1 ≤ 1 * (Nat.size p.1.1.length + 1) := fun p hp => by
      rw [hp.2]
      exact ⟨(places_spec _ _ hp.1.le).1, hbits _ _ hp.1.le⟩
    have hf := app 1 hfind (pair ht hk) (fun p hp => (hb p hp).1) (fun p hp => (hb p hp).2)
      fun p hp => (hb p hp).2
    exact ite' (isSome hf) ht (app 1 hins (pair ht (pair hk hi)) (fun p hp => (hb p hp).1)
      (fun p hp => (hb p hp).2) fun p hp => (hb p hp).2)
  have htree : Computes (Layout.nat.list.prod Layout.nat.list) D (fun x => places x x.1.length)
      (fun _ => True) (fun x => Nat.size x.1.length)
      (fun x => (x.1.length + x.2.length) * (Nat.size x.1.length + 1)) :=
    fold (l := fun x : List ℕ × List ℕ => List.range x.1.length) (i := fun _ => []) (f := placeStep) (d := d)
      (u := fun x => Nat.size x.1.length) 1
      (range 1 (length (fst self)) fun x _ => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hT x))
      (emptyTree hnil) hstep
      (fun x _ l₁ y l₂ h => by
        obtain ⟨rfl, h2⟩ := range_split h
        exact ⟨h2, rfl⟩) (fun x _ => by simpa using hT x)
  have hspec : ∀ x : List ℕ × List ℕ, ∀ k,
      (keyedFind (places x x.1.length) k).getD x.1.length = x.1.idxOf k := fun x k => by
    rw [(places_spec x _ le_rfl).2.2 k]
    have := List.idxOf_le_length (a := k) (l := x.1)
    split_ifs with h
    · rfl
    · simp only [Option.getD_none]
      omega
  refine congr (F := fun x => x.2.map fun k => (keyedFind (places x x.1.length) k).getD x.1.length)
    (bind htree (G := fun p => p.1.2.map fun k => (keyedFind p.2 k).getD p.1.1.length) ?_) (fun _ h => h)
    fun x _ => List.map_congr_left fun k _ => (hspec x k).symm
  refine map' (f := fun q : (((List ℕ × List ℕ) × List (ℕ × ℕ)) × ℕ) =>
    (keyedFind q.1.2 q.2).getD q.1.1.1.length) (u := fun p => Nat.size p.1.1.length) 1 (snd (fst self)) ?_
    fun p _ => hT' p.1
  refine optionGetD (app (F := fun q : ((List ℕ × List ℕ) × List (ℕ × ℕ)) × ℕ => (q.1.2, q.2)) 1 hfind (pair (snd (fst self)) (snd self)) ?_ ?_ ?_) (length (fst (fst (fst self))))
  · rintro p ⟨⟨-, h⟩, -⟩
    rw [h]
    exact (places_spec _ _ le_rfl).1
  · rintro p ⟨⟨-, h⟩, -⟩
    dsimp only
    rw [h]
    exact hbits _ _ le_rfl
  · rintro p ⟨⟨-, h⟩, -⟩
    dsimp only
    rw [h]
    exact hbits _ _ le_rfl

end TreeProgram

end MinCostFlowRandomizedNearLinear
