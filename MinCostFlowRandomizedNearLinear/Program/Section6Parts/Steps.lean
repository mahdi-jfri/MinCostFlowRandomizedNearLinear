module

public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.Tools

/-!
# The program for the column trees: one step takes `O(h)` word operations
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace ColumnTrees

theorem top_mem {H : List (ℕ × Item)} (h : H ≠ []) : top H ∈ H := by
  cases H with
  | nil => exact absurd rfl h
  | cons p H => exact List.mem_cons_self

theorem mem_of_mem_rest {H : List (ℕ × Item)} {a : ℕ × Item} (h : a ∈ rest H) : a ∈ H :=
  (List.mem_filter.1 h).1

/-- A heap that is not empty has a sorted rest, and its least key can be read. -/
theorem rest_ne {H : List (ℕ × Item)} (h : same H = true) : rest H ≠ [] := by
  intro h0
  unfold same at h
  rw [h0] at h
  exact Bool.false_ne_true h

theorem pow_le_succ (a h : ℕ) : 2 ^ (a * h) ≤ 2 ^ (a * (h + 1)) :=
  Nat.pow_le_pow_right Nat.two_pos (le_mul_add_one a h)

theorem keyBits_le_six {V : Type*} {l : List (ℕ × V)} {h : ℕ} (hl : l.length ≤ 2 ^ (4 * h) + 1) :
    keyBits l ≤ 6 * (h + 1) := by
  have h1 : l.length ≤ 2 ^ (4 * h + 1) := by
    have : 0 < 2 ^ (4 * h) := by positivity
    rw [pow_succ]
    omega
  have := keyBits_le h1
  omega

variable {X : Type*} {A : Layout X} {dom : X → Prop} {size : X → ℕ}
  {H : X → List (ℕ × Item)} {O : X → List (ℕ × Rec)} {c : X → ℕ}
  {D₁ : Layout (List (ℕ × Item))} {D₂ : Layout (List (ℕ × Rec))}

section Top

variable (o₁ : Ops itemLayout D₁) (hH : TreeLog A D₁ H dom size)
  (h1 : ∀ x, dom x → IsKeyed (H x)) (h2 : ∀ x, dom x → (H x).length ≤ 2 ^ (4 * size x) + 1)

include o₁ hH h1 h2

/-- The least key. -/
theorem log_top (h3 : ∀ x, dom x → H x ≠ []) :
    TreeLog A (Layout.nat.prod itemLayout) (fun x => top (H x)) dom size :=
  log_getD _ (log_head o₁.head hH h1 fun x hx => keyBits_le_six (h2 x hx))
    fun x hx h0 => h3 x hx (List.head?_eq_none_iff.1 h0)

/-- Remove the least key. -/
theorem log_rest (h3 : ∀ x, dom x → H x ≠ []) : TreeLog A D₁ (fun x => rest (H x)) dom size :=
  log_erase o₁.erase hH (log_fst (log_top o₁ hH h1 h2 h3)) h1 fun x hx => keyBits_le_six (h2 x hx)

end Top

theorem rest_keyed {l : List (ℕ × Item)} (h : IsKeyed l) : IsKeyed (rest l) := keyed_erase h _

theorem rest_length_le {l : List (ℕ × Item)} {n : ℕ} (h : l.length ≤ n) : (rest l).length ≤ n :=
  (length_erase_le _ _).trans h

section Step

variable (o₁ : Ops itemLayout D₁) (o₂ : Ops recLayout D₂) (hh : TreeLog A .nat size dom size)
  (hH : TreeLog A D₁ H dom size) (hO : TreeLog A D₂ O dom size) (hc : TreeLog A .nat c dom size)

include o₁ hH

/-- The test whether the two least keys are in the same column. -/
theorem log_same (hdom : ∀ x, dom x → StepDom (size x) (H x, O x, c x)) :
    TreeLog A .bool (fun x => same (H x)) dom size := by
  have k1 := fun x hx => (hdom x hx).keyedH
  have l1 := fun x hx => (hdom x hx).lenH.trans (Nat.le_succ _)
  have n1 := fun x hx => (hdom x hx).ne
  have rest₁ := log_rest o₁ hH k1 l1 n1
  have hd₂ := log_isSome (log_head o₁.head rest₁ (fun x hx => rest_keyed (k1 x hx))
    fun x hx => keyBits_le_six (rest_length_le (l1 x hx)))
  have sub : ∀ x, (dom x ∧ (rest (H x)).head?.isSome = true) → dom x := fun _ h => h.1
  have top₂ := log_top o₁ (log_sub rest₁ sub) (fun x hx => rest_keyed (k1 x hx.1))
    (fun x hx => rest_length_le (l1 x hx.1)) fun x hx h0 => by
      have h1 := hx.2
      rw [h0] at h1
      exact Bool.false_ne_true h1
  have heq : TreeFast (Layout.nat.prod .nat) .bool (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (fun _ => True) fun _ => 0 :=
    (TreeFast.id (Layout.nat.prod .nat) _ _).fst.eq (TreeFast.id (Layout.nat.prod .nat) _ _).snd
  have hcol := log_fast heq (log_pair (log_fst (log_snd top₂))
    (log_sub (log_fst (log_snd (log_top o₁ hH k1 l1 n1))) sub)) fun _ _ => trivial
  refine (log_ite hd₂ hcol (TreeFast.boolConst false).log).mono (fun _ h => h) fun x _ => ?_
  unfold same
  cases (rest (H x)).head?.isSome <;> rfl

include o₂ hh hO hc

/-- The step at a root. -/
theorem log_popRoot (hdom : ∀ x, dom x → StepDom (size x) (H x, O x, c x)) :
    TreeLog A (stateLayout D₁ D₂) (fun x => popRoot (size x) (H x, O x, c x)) dom size := by
  have k1 := fun x hx => (hdom x hx).keyedH
  have l1 := fun x hx => (hdom x hx).lenH.trans (Nat.le_succ _)
  have n1 := fun x hx => (hdom x hx).ne
  have top₁ := log_top o₁ hH k1 l1 n1
  have hrec := log_record (K := 128) hh (log_snd top₁) (fun x hx =>
    ((hdom x hx).item _ (top_mem (n1 x hx))).2.1.trans (pow_le_succ _ _)) TreeFast.none.log
  exact log_pair (log_rest o₁ hH k1 l1 n1) (log_pair (log_insert o₂.insert hO
    (log_fst (log_snd (log_snd (log_snd top₁)))) hrec (fun x hx => (hdom x hx).keyedO)
    fun x hx => keyBits_le_six ((hdom x hx).lenO.trans (Nat.le_succ _))) hc)

/-- The step that makes a common parent. -/
theorem log_mergeTop (hdom : ∀ x, dom x → StepDom (size x) (H x, O x, c x))
    (hsame : ∀ x, dom x → same (H x) = true) :
    TreeLog A (stateLayout D₁ D₂) (fun x => mergeTop (size x) (H x, O x, c x)) dom size := by
  have k1 := fun x hx => (hdom x hx).keyedH
  have l1 := fun x hx => (hdom x hx).lenH.trans (Nat.le_succ _)
  have n1 := fun x hx => (hdom x hx).ne
  have top₁ := log_top o₁ hH k1 l1 n1
  have rest₁ := log_rest o₁ hH k1 l1 n1
  have k2 := fun x hx => rest_keyed (k1 x hx)
  have l2 := fun x hx => rest_length_le (l1 x hx)
  have n2 := fun x hx => rest_ne (hsame x hx)
  have top₂ := log_top o₁ rest₁ k2 l2 n2
  have rest₂ := log_rest o₁ rest₁ k2 l2 n2
  have i1 := fun x hx => (hdom x hx).item _ (top_mem (n1 x hx))
  have i2 := fun x hx => (hdom x hx).item _ (mem_of_mem_rest (top_mem (n2 x hx)))
  have hc' : Num A c dom size 4 := ⟨hc, fun x hx => (hdom x hx).num.trans (pow_le_succ _ _)⟩
  have hj : Num A (fun x => (top (H x)).2.1) dom size 2 :=
    ⟨log_fst (log_snd top₁), fun x hx => (i1 x hx).1.trans (pow_le_succ _ _)⟩
  have hm₁ : Num A (fun x => (top (H x)).2.2.1) dom size 128 :=
    ⟨log_fst (log_snd (log_snd top₁)), fun x hx => (i1 x hx).2.1.trans (pow_le_succ _ _)⟩
  have hm₂ : Num A (fun x => (top (rest (H x))).2.2.1) dom size 128 :=
    ⟨log_fst (log_snd (log_snd top₂)), fun x hx => (i2 x hx).2.1.trans (pow_le_succ _ _)⟩
  have hpar : TreeLog A itemLayout (fun x => parent (H x) (c x)) dom size :=
    log_pair hj.prog (log_pair (hm₁.add hm₂).prog (log_pair hc TreeFast.none.log))
  have hkey : TreeLog A .nat (fun x => key (size x) (parent (H x) (c x))) dom size :=
    log_key (r := fun _ => none) hh hj (hm₁.add hm₂) hc'
  have hheap := log_insert o₁.insert rest₂ hkey hpar (fun x hx => rest_keyed (k2 x hx))
    fun x hx => keyBits_le_six (rest_length_le (l2 x hx))
  have hO₁ := log_insert o₂.insert hO (log_fst (log_snd (log_snd (log_snd top₁))))
    (log_record hh (log_snd top₁) hm₁.le (log_some hc)) (fun x hx => (hdom x hx).keyedO)
    fun x hx => keyBits_le_six ((hdom x hx).lenO.trans (Nat.le_succ _))
  have hO₂ := log_insert o₂.insert hO₁ (log_fst (log_snd (log_snd (log_snd top₂))))
    (log_record hh (log_snd top₂) hm₂.le (log_some hc))
    (fun x hx => keyed_insert (hdom x hx).keyedO _ _)
    fun x hx => keyBits_le_six ((length_insert_le _ _ _).trans (Nat.succ_le_succ (hdom x hx).lenO))
  exact log_pair hheap (log_pair hO₂ (hc'.add (.const 1)).prog)

/-- One step. -/
theorem log_step (hdom : ∀ x, dom x → StepDom (size x) (H x, O x, c x)) :
    TreeLog A (stateLayout D₁ D₂) (fun x => step (size x) (H x, O x, c x)) dom size :=
  log_ite (log_same o₁ hH hdom)
    (log_mergeTop o₁ o₂ (log_sub hh fun _ h => h.1) (log_sub hH fun _ h => h.1)
      (log_sub hO fun _ h => h.1) (log_sub hc fun _ h => h.1) (fun x hx => hdom x hx.1) fun _ h => h.2)
    (log_popRoot o₁ o₂ (log_sub hh fun _ h => h.1) (log_sub hH fun _ h => h.1)
      (log_sub hO fun _ h => h.1) (log_sub hc fun _ h => h.1) fun x hx => hdom x hx.1)

end Step

theorem step_computes (o₁ : Ops itemLayout D₁) (o₂ : Ops recLayout D₂) :
    TreeLog (Layout.nat.prod ((stateLayout D₁ D₂).prod entryLayout)) (stateLayout D₁ D₂)
      (fun x : ℕ × State × Entry => step x.1 x.2.1) (fun x => StepDom x.1 x.2.1) (fun x => x.1) := by
  have hid := TreeFast.id (Layout.nat.prod ((stateLayout D₁ D₂).prod entryLayout))
    (fun x => StepDom x.1 x.2.1) fun x => x.1
  have hs := hid.snd.fst
  exact log_step o₁ o₂ hid.fst.log hs.fst.log hs.snd.fst.log hs.snd.snd.log fun _ h => h

end ColumnTrees

end MinCostFlowRandomizedNearLinear
