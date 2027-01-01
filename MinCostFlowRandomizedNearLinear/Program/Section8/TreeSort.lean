module

public import MinCostFlowRandomizedNearLinear.Program.Section8.TreeKeyed

/-!
# Helpers for Lemma 8.29: sorting

The program sorts a list and removes the repetitions.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace TreeProgram

/-! ## Sorting -/

/-- The entries of a list in increasing order, without repetitions. -/
def sorted (l : List ℕ) : List ℕ := (l.foldl (fun t k => keyedInsert t k 0) []).map Prod.fst

theorem sorted_aux (l : List ℕ) :
    IsKeyed (l.foldl (fun t k => keyedInsert t k 0) []) ∧
      (l.foldl (fun t k => keyedInsert t k 0) []).length ≤ l.length ∧
      ∀ k, k ∈ sorted l ↔ k ∈ l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨List.Pairwise.nil, le_rfl, fun k => Iff.rfl⟩
  | append_singleton l a ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    unfold sorted at h3 ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨isKeyed_insert h1 _ _, (length_insert _ _ _).trans (by simpa using h2), fun k => ?_⟩
    rw [mem_keys_insert, h3, List.mem_append, List.mem_singleton, or_comm]

theorem mem_sorted {l : List ℕ} {k : ℕ} : k ∈ sorted l ↔ k ∈ l := (sorted_aux l).2.2 k

theorem sorted_pairwise (l : List ℕ) : (sorted l).Pairwise (· < ·) :=
  List.pairwise_map.mpr (sorted_aux l).1

theorem length_sorted_le (l : List ℕ) : (sorted l).length ≤ l.length := by
  rw [sorted, List.length_map]
  exact (sorted_aux l).2.1

theorem computes_sorted : Computes Layout.nat.list Layout.nat.list sorted (fun _ => True)
    (fun l => Nat.size l.length) (fun l => l.length * (Nat.size l.length + 1)) := by
  obtain ⟨D, hnil, -, hins, -, -, hlist⟩ := exists_searchTree Layout.nat
  let d : List ℕ × List (ℕ × ℕ) × ℕ → Prop := fun p =>
    IsKeyed p.2.1 ∧ keyBits p.2.1 ≤ Nat.size p.1.length
  have hT : ∀ l : List ℕ, l.length ≤ 1 * (l.length * (Nat.size l.length + 1) + 1) := fun l => by
    rw [Nat.one_mul]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_succ _)
  have htree : Computes Layout.nat.list D (fun l => l.foldl (fun t k => keyedInsert t k 0) [])
      (fun _ => True) (fun l => Nat.size l.length) (fun l => l.length * (Nat.size l.length + 1)) :=
    fold (l := fun l => l) (i := fun _ => []) (f := fun p => keyedInsert p.2.1 p.2.2 0) (d := d)
      (u := fun l => Nat.size l.length) 1 self
      (emptyTree hnil)
      (app 1 hins (pair (fst (snd self)) (pair (snd (snd self)) (natConst 0))) (fun p hp => hp.1)
        (fun p hp => by have := hp.2; dsimp only; omega) fun p hp => by have := hp.2; dsimp only; omega)
      (fun x _ l₁ y l₂ h => ⟨(sorted_aux l₁).1, Nat.size_le_size ((sorted_aux l₁).2.1.trans (by
        rw [h]; simp))⟩) fun x _ => by omega
  have hb : ∀ l : List ℕ, keyBits (l.foldl (fun t k => keyedInsert t k 0) []) ≤
      1 * (Nat.size l.length + 1) := fun l => by
    have := Nat.size_le_size (sorted_aux l).2.1
    unfold keyBits
    omega
  have hl := app 1 hlist htree (fun l _ => (sorted_aux l).1) (fun l _ => hb l) fun l _ =>
    (sorted_aux l).2.1.trans (hT l)
  exact map' (f := fun p : List ℕ × (ℕ × ℕ) => p.2.1) (u := fun _ => 0) 1 hl (fst (snd self))
    fun l _ => by simpa using (sorted_aux l).2.1.trans (by simpa using hT l)

end TreeProgram

end MinCostFlowRandomizedNearLinear
