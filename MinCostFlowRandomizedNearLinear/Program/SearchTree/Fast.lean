module

public import CslibFrontier.Tactic.Realize
public import MinCostFlowRandomizedNearLinear.Program.Arithmetic

/-!
# Helpers for search trees: programs with constantly many steps

`TreeFast A B F dom size` says that `F` can be computed in `O(1)` word operations. The lemmas build such
functions from their parts, always as functions of the same input. `treeFast_lt` compares two words. It
puts no bound on the number of bits of the two numbers, because the keys of a search tree can be any words.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {X Y Z : Type*}

/-! ## Comparing two words -/

/-- Compare two words. -/
def treeLtProg (v : Fin 2 → ℕ) : Memory.Prog (Fin 1 → ℕ) :=
  if v 0 < v 1 then pure (fun _ => 1) else pure (fun _ => 0)

theorem treeLtProg_realizes : Realizes wordOps treeLtProg (.refl _) (.refl _)
    (fun w _ _ => 1 ≤ w) (fun _ _ => 0) := by
  unfold treeLtProg
  realize
  exact Nat.one_lt_two_pow (by omega)

theorem run_ltProg (w : ℕ) (v : Fin 2 → ℕ) (s : Memory.State) :
    (Memory.spec w).runClient s (treeLtProg v) = (fun _ => (decide (v 0 < v 1)).toNat, s, []) := by
  unfold treeLtProg
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `F` can be computed in `O(1)` word operations. -/
abbrev TreeFast (A : Layout X) (B : Layout Y) (F : X → Y) (dom : X → Prop) (size : X → ℕ) : Prop :=
  Computes A B F dom size fun _ => 0

theorem treeFast_lt (size : ℕ × ℕ → ℕ) : TreeFast (.prod .nat .nat) .bool
    (fun x : ℕ × ℕ => decide (x.1 < x.2)) (fun _ => True) size := by
  refine ⟨treeLtProg, 1, fun _ _ => 0, treeLtProg_realizes.consequence ?_ fun _ _ => le_rfl, ?_⟩
  · rintro w v s _ _ ⟨x, -, -, h, -⟩
    omega
  · rintro ⟨a, b⟩ v s w - ⟨ha, hb⟩ - - -
    change Fin 2 → ℕ at v
    change v 0 = a at ha
    change v 1 = b at hb
    subst ha hb
    have hrun := run_ltProg w v s
    have hcost : memoryCost (treeLtProg v) s ≤ 1 := by
      unfold treeLtProg
      split_ifs <;> simp
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.clientHistory]
    erw [hrun]
    exact ⟨trivial, rfl, ⟨le_rfl, fun _ _ => rfl⟩, Nat.le_add_right _ _, hcost⟩

/-! ## Building fast programs from their parts -/

variable {A : Layout X} {B : Layout Y} {C : Layout Z} {dom : X → Prop} {size : X → ℕ}

namespace TreeFast

/-- Fewer inputs. -/
theorem mono {F F' : X → Y} {dom' : X → Prop} (h : TreeFast A B F dom size)
    (hdom : ∀ x, dom' x → dom x) (hF : ∀ x, dom' x → F' x = F x) : TreeFast A B F' dom' size :=
  h.weaken 1 hdom hF (fun _ _ => by omega) fun _ _ => by omega

/-- One function after another. -/
theorem comp {F : X → Y} {G : Y → Z} {dom' : Y → Prop} (hG : ∀ size', TreeFast B C G dom' size')
    (hF : TreeFast A B F dom size) (hdom : ∀ x, dom x → dom' (F x)) :
    TreeFast A C (fun x => G (F x)) dom size :=
  Computes.comp (hG fun _ => 0) hF hdom fun _ _ => Nat.zero_le _

theorem pair {F : X → Y} {G : X → Z} (hF : TreeFast A B F dom size) (hG : TreeFast A C G dom size) :
    TreeFast A (B.prod C) (fun x => (F x, G x)) dom size :=
  Computes.pair hF hG

theorem ite {c : X → Bool} {F G : X → Y} (hc : TreeFast A .bool c dom size)
    (hF : TreeFast A B F (fun x => dom x ∧ c x = true) size)
    (hG : TreeFast A B G (fun x => dom x ∧ c x = false) size) :
    TreeFast A B (fun x => if c x then F x else G x) dom size :=
  Computes.ite hc hF hG

theorem id (A : Layout X) (dom : X → Prop) (size : X → ℕ) : TreeFast A A (fun x => x) dom size :=
  Computes.rewire size _root_.id fun _ _ _ _ h => h

theorem fst {F : X → Y × Z} (hF : TreeFast A (B.prod C) F dom size) :
    TreeFast A B (fun x => (F x).1) dom size :=
  comp (B := B.prod C) (C := B) (dom' := fun _ => True) (G := Prod.fst) (fun size' =>
    Computes.rewire size' (fun i => Fin.castAdd C.words i) fun _ _ _ _ h => And.left h) hF
    fun _ _ => trivial

theorem snd {F : X → Y × Z} (hF : TreeFast A (B.prod C) F dom size) :
    TreeFast A C (fun x => (F x).2) dom size :=
  comp (B := B.prod C) (C := C) (dom' := fun _ => True) (G := Prod.snd) (fun size' =>
    Computes.rewire size' (fun i => Fin.natAdd B.words i) fun _ _ _ _ h => And.right h) hF
    fun _ _ => trivial

theorem natConst (n : ℕ) : TreeFast A .nat (fun _ => n) dom size :=
  Computes.const n (fun _ => n) (fun _ => rfl) dom size

theorem boolConst (b : Bool) : TreeFast A .bool (fun _ => b) dom size :=
  Computes.const b (fun _ => b.toNat) (fun _ => rfl) dom size

theorem lt {F G : X → ℕ} (hF : TreeFast A .nat F dom size) (hG : TreeFast A .nat G dom size) :
    TreeFast A .bool (fun x => decide (F x < G x)) dom size :=
  comp (F := fun x => (F x, G x)) treeFast_lt (hF.pair hG) fun _ _ => trivial

theorem and {c d : X → Bool} (hc : TreeFast A .bool c dom size) (hd : TreeFast A .bool d dom size) :
    TreeFast A .bool (fun x => c x && d x) dom size :=
  (hc.ite (hd.mono (fun _ h => h.1) fun _ _ => rfl) (boolConst false)).mono (fun _ h => h)
    fun x _ => by cases c x <;> rfl

theorem not {c : X → Bool} (hc : TreeFast A .bool c dom size) : TreeFast A .bool (fun x => !c x) dom size :=
  (hc.ite (boolConst false) (boolConst true)).mono (fun _ h => h) fun x _ => by cases c x <;> rfl

theorem eq {F G : X → ℕ} (hF : TreeFast A .nat F dom size) (hG : TreeFast A .nat G dom size) :
    TreeFast A .bool (fun x => decide (F x = G x)) dom size :=
  ((hF.lt hG).not.and (hG.lt hF).not).mono (fun _ h => h) fun x _ => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-- A sum. This needs a bound on the number of bits. -/
theorem add {F G : X → ℕ} (K : ℕ) (hF : TreeFast A .nat F dom size) (hG : TreeFast A .nat G dom size)
    (hsize : ∀ x, dom x → Nat.size (F x) + Nat.size (G x) ≤ K * (size x + 1)) :
    TreeFast A .nat (fun x => F x + G x) dom size := by
  have h1 : ∀ x, size x ≤ (K + 1) * (size x + 1) := fun x =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
  refine Computes.weaken (size := fun x => (K + 1) * (size x + 1)) (time := fun _ => 0) ?_ (K + 1)
    (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_rfl) fun _ _ => Nat.zero_le _
  exact Computes.comp (F := fun x => (F x, G x)) computes_add
    ((hF.pair hG).weaken 1 (fun _ h => h) (fun _ _ => rfl)
      (fun x _ => by have := h1 x; omega) fun _ _ => Nat.zero_le _)
    (fun _ _ => trivial)
    fun x hx => (hsize x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

end TreeFast
end MinCostFlowRandomizedNearLinear
