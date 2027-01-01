module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Ring

/-!
# Simple paths from the hub (for Lemma 8.7)

The proof of Lemma 8.7 takes "a simple path that shows that some such `v` is low". Here we turn such a
path into a vector `ξ` with entries `0`, `1` and `-1` on the edges, links and spokes.

`Step x y r s` says that `r` joins `x` to `y` in the direction with the sign `s`. `Start x r` says that `r`
is the left spoke of `x`. The column of a test `C` has the entry `χ r C` at `r`, and `ι x C` is `1` if the
node `x` is in the test, and `0` otherwise.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace SplitPath

variable {N ρ γ : Type*} (Step : N → N → ρ → ℝ → Prop) (Start : N → ρ → Prop)
  (Open : ρ → ℝ → Prop)

/-- A node is low if it can be reached from the hub by one open left spoke, followed by any number of
open edges and links. -/
def Low (x : N) : Prop :=
  ∃ x₀ r, Start x₀ r ∧ Open r 1 ∧
    Relation.ReflTransGen (fun a b => ∃ r s, Step a b r s ∧ Open r s) x₀ x

open scoped Classical in
/-- `SP l ξ`: the list `l` holds the nodes of a simple open path from the hub, the last node first, and
`ξ` is the vector of this path. -/
inductive SP : List N → (ρ → ℝ) → Prop
  | start {x r} : Start x r → Open r 1 → SP [x] (Pi.single r 1)
  | step {x y l ξ r s} : SP (x :: l) ξ → Step x y r s → Open r s → y ∉ x :: l →
      SP (y :: x :: l) (ξ + Pi.single r s)

variable {Step Start Open}

/-- Every node on a simple path is the end of a simple path. -/
theorem SP.prefix {l : List N} {ξ : ρ → ℝ} (h : SP Step Start Open l ξ) {y : N} (hy : y ∈ l) :
    ∃ l' ξ', SP Step Start Open (y :: l') ξ' := by
  induction h with
  | start h1 h2 =>
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨_, _, .start h1 h2⟩
  | step h1 h2 h3 h4 ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, _, .step h1 h2 h3 h4⟩
    · exact ih hy

/-- Every low node is the end of a simple path. -/
theorem Low.exists_sp {x : N} (h : Low Step Start Open x) :
    ∃ l ξ, SP Step Start Open (x :: l) ξ := by
  obtain ⟨x₀, r, h1, h2, h3⟩ := h
  induction h3 with
  | refl => exact ⟨_, _, .start h1 h2⟩
  | @tail y z _ hyz ih =>
    obtain ⟨l, ξ, h⟩ := ih
    obtain ⟨r', s, h4, h5⟩ := hyz
    by_cases hz : z ∈ y :: l
    · exact h.prefix hz
    · exact ⟨_, _, .step h h4 h5 hz⟩

/-- The entries of the vector of a simple path. -/
theorem SP.entries (hsign : ∀ {x y r s}, Step x y r s → s = 1 ∨ s = -1)
    (hends : ∀ {x y x' y' r s s'}, Step x y r s → Step x' y' r s' → y = x' ∨ y = y')
    (hdisj : ∀ {x x' y r s}, Start x r → ¬Step x' y r s)
    {l : List N} {ξ : ρ → ℝ} (h : SP Step Start Open l ξ) (r : ρ) :
    ξ r = 0 ∨ ((ξ r = 1 ∨ ξ r = -1) ∧ Open r (ξ r) ∧
      ((∃ x, Start x r) ∨ ∃ x y s, Step x y r s ∧ x ∈ l ∧ y ∈ l)) := by
  classical
  induction h with
  | @start x r' h1 h2 =>
    by_cases hr : r = r'
    · subst hr
      rw [Pi.single_eq_same]
      exact .inr ⟨.inl rfl, h2, .inl ⟨x, h1⟩⟩
    · exact .inl (Pi.single_eq_of_ne hr _)
  | @step x y l ξ r' s h1 h2 h3 h4 ih =>
    by_cases hr : r = r'
    · subst hr
      have h0 : ξ r = 0 := by
        rcases ih with h | ⟨-, -, ⟨x', h⟩ | ⟨x', y', s', h, hx', hy'⟩⟩
        · exact h
        · exact absurd h2 (hdisj h)
        · rcases hends h2 h with rfl | rfl
          · exact absurd hx' h4
          · exact absurd hy' h4
      rw [Pi.add_apply, h0, zero_add, Pi.single_eq_same]
      exact .inr ⟨hsign h2, h3, .inr ⟨x, y, s, h2, by simp, by simp⟩⟩
    · rw [Pi.add_apply, Pi.single_eq_of_ne hr, add_zero]
      rcases ih with h | ⟨h, h', h'' | ⟨x', y', s', h5, hx', hy'⟩⟩
      · exact .inl h
      · exact .inr ⟨h, h', .inl h''⟩
      · exact .inr ⟨h, h', .inr ⟨x', y', s', h5, List.mem_cons_of_mem _ hx',
          List.mem_cons_of_mem _ hy'⟩⟩

/-- The vector of a simple path to `x` brings one unit into every test that contains `x`. -/
theorem SP.excess [Fintype ρ] {χ : ρ → γ → ℝ} {ι : N → γ → ℝ}
    (hstep : ∀ {x y r s}, Step x y r s → ∀ C, χ r C * s = ι x C - ι y C)
    (hstart : ∀ {x r}, Start x r → ∀ C, χ r C = -ι x C)
    {l : List N} {ξ : ρ → ℝ} (h : SP Step Start Open l ξ) (C : γ) {x : N} {l' : List N}
    (hl : l = x :: l') : ∑ r, χ r C * ξ r = -ι x C := by
  classical
  have hsum : ∀ r s, ∑ r', χ r' C * (Pi.single r s : ρ → ℝ) r' = χ r C * s := fun r s => by
    rw [Finset.sum_eq_single r (fun r' _ h => by rw [Pi.single_eq_of_ne h, mul_zero])
      (fun h => absurd (Finset.mem_univ r) h), Pi.single_eq_same]
  induction h generalizing x l' with
  | start h1 h2 =>
    obtain ⟨rfl, -⟩ := List.cons.inj hl
    rw [hsum, mul_one, hstart h1]
  | step h1 h2 h3 h4 ih =>
    obtain ⟨rfl, -⟩ := List.cons.inj hl
    have h5 := ih rfl
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h5, hsum, hstep h2]
    ring

end SplitPath

end MinCostFlowRandomizedNearLinear
