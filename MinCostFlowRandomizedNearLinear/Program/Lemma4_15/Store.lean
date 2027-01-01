module

public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Hoare
public import MinCostFlowRandomizedNearLinear.Program.Lemma4_15.Walk

/-!
# How the program stores the graph, the unused arcs and the walk
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace EulerProgram

open Lemma4_15

variable {K : ℕ}

/-- The number of a step. -/
def code (d : Fin K × Bool) : ℕ := 2 * (d.1 : ℕ) + if d.2 then 0 else 1

theorem code_half (d : Fin K × Bool) : code d / 2 = d.1 := by
  unfold code
  split <;> omega

theorem code_lt (d : Fin K × Bool) : code d < 2 * K := by
  have := d.1.isLt
  unfold code
  split <;> omega

theorem exists_code {h : ℕ} (hh : h < 2 * K) : ∃ d : Fin K × Bool, code d = h := by
  rcases Nat.even_or_odd' h with ⟨c, hc | hc⟩
  · exact ⟨(⟨c, by omega⟩, true), by simp [code, hc]⟩
  · exact ⟨(⟨c, by omega⟩, false), by simp [code, hc]⟩

/-- The steps with odd numbers go backward. -/
theorem code_back (d : Fin K × Bool) : code d / 2 + code d / 2 < code d ↔ d.2 = false := by
  unfold code
  cases d.2 <;> simp <;> omega

/-- The graph whose arc `a` goes from entry `2a` to entry `2a+1` of the array `e`. -/
def gr (K : ℕ) (e : List ℕ) : DirectedMultigraph ℕ (Fin K) where
  src a := e.getD (2 * a) 0
  tgt a := e.getD (2 * a + 1) 0

theorem start_gr (e : List ℕ) (d : Fin K × Bool) : start (gr K e) d = e.getD (code d) 0 := by
  unfold start code
  cases d.2 <;> rfl

theorem finish_gr (e : List ℕ) (d : Fin K × Bool) :
    finish (gr K e) d = e.getD (4 * (d.1 : ℕ) + 1 - code d) 0 := by
  unfold finish code
  cases d.2
  · exact congrArg (e.getD · 0) (by simp only [Bool.false_eq_true, ite_false]; omega)
  · exact congrArg (e.getD · 0) (by simp only [ite_true]; omega)

/-! ### Linked lists -/

/-- The linked list that starts at `c`: zero is the end, and `h + 1` stands for the entry `h`. -/
def Chain (nx : List ℕ) : ℕ → List ℕ → Prop
  | c, [] => c = 0
  | c, h :: L => c = h + 1 ∧ Chain nx (nx.getD h 0) L

/-- A new entry outside of the linked list does not change it. -/
theorem Chain.set {nx : List ℕ} {j v : ℕ} (hj : j < nx.length) :
    ∀ {c : ℕ} {L : List ℕ}, Chain nx c L → j ∉ L → Chain (nx.set j v) c L
  | _, [], h, _ => h
  | _, h' :: L, h, hn => by
    rw [List.mem_cons, not_or] at hn
    refine ⟨h.1, ?_⟩
    rw [getD_set hj, ite_eq_right (Ne.symm hn.1)]
    exact h.2.set hj hn.2

/-- The parts of the adjacency lists that the round has not looked at contain all steps along unused
arcs. The array `e` has the starts of the steps, `nx` has the links, and `pt` has the first entries. -/
structure Pool (n : ℕ) (e nx pt : List ℕ) (U : Finset (Fin K)) (rem : ℕ → List ℕ) : Prop where
  /-- One list for each vertex. -/
  length : pt.length = n + 1
  /-- The lists. -/
  chain : ∀ v ≤ n, Chain nx (pt.getD v 0) (rem v)
  /-- The entries of a list are numbers of steps. -/
  lt : ∀ v ≤ n, ∀ h ∈ rem v, h < 2 * K
  /-- They start at the vertex of the list. -/
  start : ∀ v ≤ n, ∀ h ∈ rem v, e.getD h 0 = v
  /-- Every step along an unused arc is in the list of the vertex where it starts. -/
  cover : ∀ d : Fin K × Bool, d.1 ∈ U → e.getD (code d) 0 ≤ n → code d ∈ rem (e.getD (code d) 0)

/-- The number of entries of all lists. -/
def left (n : ℕ) (rem : ℕ → List ℕ) : ℕ := ∑ v ∈ Finset.range (n + 1), (rem v).length

theorem left_update {n y : ℕ} (hy : y ≤ n) {rem : ℕ → List ℕ} {h : ℕ} {L : List ℕ}
    (hr : rem y = h :: L) : left n (Function.update rem y L) + 1 = left n rem := by
  have h1 : y ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  unfold left
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ (fun v => (rem v).length) h1, hr,
    Function.update_self, List.length_cons]
  have : ∑ v ∈ (Finset.range (n + 1)).erase y, (Function.update rem y L v).length =
      ∑ v ∈ (Finset.range (n + 1)).erase y, (rem v).length :=
    Finset.sum_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  omega

/-- Fewer unused arcs. -/
theorem Pool.mono {n : ℕ} {e nx pt : List ℕ} {U U' : Finset (Fin K)} {rem : ℕ → List ℕ}
    (hP : Pool n e nx pt U rem) (hU : U' ⊆ U) : Pool n e nx pt U' rem :=
  ⟨hP.length, hP.chain, hP.lt, hP.start, fun d hd => hP.cover d (hU hd)⟩

/-- Take the first step out of the list of `y`. After that its arc is used. -/
theorem Pool.pop {n y : ℕ} {e nx pt : List ℕ} {U : Finset (Fin K)} {rem : ℕ → List ℕ}
    (hP : Pool n e nx pt U rem) (hy : y ≤ n) {d : Fin K × Bool} {L : List ℕ}
    (hr : rem y = code d :: L) (hd : d.1 ∉ U) :
    Pool n e nx (pt.set y (nx.getD (code d) 0)) U (Function.update rem y L) where
  length := by rw [List.length_set, hP.length]
  chain v hv := by
    rw [getD_set (by rw [hP.length]; omega)]
    by_cases h : v = y
    · subst h
      have h1 := hP.chain v hv
      rw [hr] at h1
      rw [ite_eq_left rfl, Function.update_self]
      exact h1.2
    · rw [ite_eq_right h, Function.update_of_ne h]
      exact hP.chain v hv
  lt v hv h hh := by
    by_cases h1 : v = y
    · subst h1
      rw [Function.update_self] at hh
      exact hP.lt v hv h (hr ▸ List.mem_cons_of_mem _ hh)
    · rw [Function.update_of_ne h1] at hh
      exact hP.lt v hv h hh
  start v hv h hh := by
    by_cases h1 : v = y
    · subst h1
      rw [Function.update_self] at hh
      exact hP.start v hv h (hr ▸ List.mem_cons_of_mem _ hh)
    · rw [Function.update_of_ne h1] at hh
      exact hP.start v hv h hh
  cover d' hd' hn := by
    have h1 := hP.cover d' hd' hn
    by_cases h2 : e.getD (code d') 0 = y
    · rw [h2] at h1 ⊢
      rw [Function.update_self]
      rw [hr] at h1
      refine (List.mem_cons.1 h1).resolve_left fun h3 => hd ?_
      have h4 : d'.1 = d.1 := Fin.ext (by rw [← code_half, ← code_half, h3])
      rwa [← h4]
    · rwa [Function.update_of_ne h2]

/-! ### The unused arcs and the walk -/

/-- The array `us` marks the arcs of `U` by one and all other arcs by zero. -/
structure Marks (us : List ℕ) (U : Finset (Fin K)) : Prop where
  /-- One entry for each arc. -/
  length : us.length = K
  /-- The entries. -/
  entry : ∀ a : Fin K, us.getD a 0 = if a ∈ U then 1 else 0

theorem Marks.erase {us : List ℕ} {U : Finset (Fin K)} (h : Marks us U) (a : Fin K) :
    Marks (us.set a 0) (U.erase a) where
  length := by rw [List.length_set, h.length]
  entry b := by
    rw [getD_set (by rw [h.length]; exact a.isLt), h.entry]
    by_cases hb : b = a
    · simp [hb]
    · simp [hb, Fin.val_ne_of_ne hb]

/-- The first entries of the array `wk` are the steps of the walk `w`. -/
structure Steps (wk : List ℕ) (w : List (Fin K × Bool)) : Prop where
  /-- There is room for all arcs. -/
  length : wk.length = K
  /-- The entries. -/
  entry : ∀ (i : ℕ) (hi : i < w.length), wk.getD i 0 = code w[i]

theorem Steps.append {wk : List ℕ} {w : List (Fin K × Bool)} (h : Steps wk w) (d : Fin K × Bool)
    (hw : w.length < K) : Steps (wk.set w.length (code d)) (w ++ [d]) where
  length := by rw [List.length_set, h.length]
  entry i hi := by
    rw [getD_set (by rw [h.length]; exact hw)]
    by_cases h1 : i = w.length
    · subst h1
      simp
    · rw [ite_eq_right h1, h.entry i (by simp at hi; omega), List.getElem_append_left]

theorem length_le_of_nodup {w : List (Fin K × Bool)} (h : (arcs w).Nodup) : w.length ≤ K := by
  have := h.length_le_card
  simpa [arcs] using this

theorem sdiff_arcs_append (U : Finset (Fin K)) (w : List (Fin K × Bool)) (d : Fin K × Bool) :
    U \ (arcs (w ++ [d])).toFinset = (U \ (arcs w).toFinset).erase d.1 := by
  ext a
  simp only [arcs_append, Finset.mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_singleton,
    Finset.mem_erase]
  tauto

end EulerProgram

end MinCostFlowRandomizedNearLinear
