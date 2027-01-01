module

public import MinCostFlowRandomizedNearLinear.Program.Section6Parts.Tools

/-!
# The program for the column trees: one leaf takes `O(h)` word operations
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace ColumnTrees

/-! ## One leaf -/

/-- Bounds for the numbers when a leaf is put into the heap. -/
structure LeafDom (h : ℕ) (s : List (ℕ × Item) × ℕ) (y : Entry) : Prop where
  keyed : IsKeyed s.1
  len : s.1.length ≤ 2 ^ (4 * h)
  num : s.2 ≤ 2 ^ (4 * h)
  col : y.1 ≤ 2 ^ (2 * h)
  exp : y.2.1 ≤ 64 * h

theorem leafStep_computes {D₁ : Layout (List (ℕ × Item))} (o₁ : Ops itemLayout D₁) :
    TreeLog (Layout.nat.prod ((D₁.prod .nat).prod entryLayout)) (D₁.prod .nat)
      (fun x : ℕ × (List (ℕ × Item) × ℕ) × Entry => leafStep x.1 x.2.1 x.2.2)
      (fun x => LeafDom x.1 x.2.1 x.2.2) (fun x => x.1) := by
  set A := Layout.nat.prod ((D₁.prod .nat).prod entryLayout) with hA
  let dom : ℕ × (List (ℕ × Item) × ℕ) × Entry → Prop := fun x => LeafDom x.1 x.2.1 x.2.2
  have hid := TreeFast.id A dom (fun x => x.1)
  have hh : TreeLog A .nat (fun x : ℕ × (List (ℕ × Item) × ℕ) × Entry => x.1) dom (fun x => x.1) :=
    hid.fst.log
  have pw : ∀ a h : ℕ, 2 ^ (a * h) ≤ 2 ^ (a * (h + 1)) := fun a h =>
    Nat.pow_le_pow_right Nat.two_pos (le_mul_add_one a h)
  have hc : Num A (fun x => x.2.1.2) dom (fun x => x.1) 4 :=
    ⟨hid.snd.fst.snd.log, fun x hx => hx.num.trans (pw _ _)⟩
  have hj : Num A (fun x => x.2.2.1) dom (fun x => x.1) 2 :=
    ⟨hid.snd.snd.fst.log, fun x hx => hx.col.trans (pw _ _)⟩
  have he : Num A (fun x => x.2.2.2.1) dom (fun x => x.1) 64 :=
    ⟨hid.snd.snd.snd.fst.log, fun x hx => (hx.exp.trans (le_mul_add_one _ _)).trans
      Nat.lt_two_pow_self.le⟩
  have hexp : Num A (fun x => 128 * x.1 - (x.2.2.2.1 + x.2.2.2.1)) dom (fun x => x.1) 8 :=
    (Num.mulPow hh 7).sub (he.add he)
  have hm : Num A (fun x => 2 ^ (128 * x.1 - 2 * x.2.2.2.1)) dom (fun x => x.1) (1 + 128) :=
    ((Num.const 1).shl hexp 128 fun x _ => by omega).congr fun x _ => by rw [Nat.one_mul, Nat.two_mul]
  have hitem : TreeLog A itemLayout (fun x => leafItem x.1 x.2.2 x.2.1.2) dom (fun x => x.1) :=
    log_pair hj.prog (log_pair hm.prog (log_pair hc.prog (log_some hid.snd.snd.snd.snd.log)))
  have hkey : TreeLog A .nat (fun x => key x.1 (leafItem x.1 x.2.2 x.2.1.2)) dom (fun x => x.1) :=
    log_key hh hj hm hc
  exact log_pair (log_insert o₁.insert hid.snd.fst.fst.log hkey hitem (fun x hx => hx.keyed)
    fun x hx => (keyBits_le hx.len).trans (by omega)) (hc.add (.const 1)).prog

theorem leaf_foldDom {h : ℕ} (E : List Entry) : ∀ s : List (ℕ × Item) × ℕ, IsKeyed s.1 →
    s.1.length + E.length ≤ 2 ^ (4 * h) → s.2 + E.length ≤ 2 ^ (4 * h) →
    (∀ x ∈ E, x.1 ≤ 2 ^ (2 * h) ∧ x.2.1 ≤ 64 * h) →
    FoldDom (fun x : ℕ × (List (ℕ × Item) × ℕ) × Entry => leafStep x.1 x.2.1 x.2.2)
      (fun x => LeafDom x.1 x.2.1 x.2.2) h s E := by
  induction E with
  | nil => exact fun _ _ _ _ _ => trivial
  | cons y E ih =>
    intro s h1 h2 h3 h4
    rw [List.length_cons] at h2 h3
    have h5 := h4 y List.mem_cons_self
    refine ⟨⟨h1, by dsimp only; omega, by dsimp only; omega, h5.1, h5.2⟩,
      ih _ (keyed_insert h1 _ _) ?_ ?_ fun x hx => h4 x (List.mem_cons_of_mem y hx)⟩
    · have h6 := length_insert_le s.1 (key h (leafItem h y s.2)) (leafItem h y s.2)
      change (keyedInsert s.1 (key h (leafItem h y s.2)) (leafItem h y s.2)).length + _ ≤ _
      omega
    · change s.2 + 1 + _ ≤ _
      omega

end ColumnTrees

end MinCostFlowRandomizedNearLinear
