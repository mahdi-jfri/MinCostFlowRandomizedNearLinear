module

public import MinCostFlowRandomizedNearLinear.Program.Check.Data

/-!
# Programs that read the stored augmented instance

`Env` says that a program has a stored instance at hand. From it we read the data of an arc or a vertex in
constant time, and compute the net inflows of a vector on the arcs in `O(k)` word operations.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace CheckProgram

open Cslib.WordRAM BoxProgram

variable {X Y σ : Type*} {L : Layout X} {a : X → StoredInstance} {dom : X → Prop} {h T : X → ℕ}

/-- The program has the stored instance `a x` at hand, and words have `Ω(h)` bits for its `h`. -/
structure Env (L : Layout X) (a : X → StoredInstance) (dom : X → Prop) (h T : X → ℕ) : Prop where
  prog : Computes L StoredInstance.layout a dom h T
  good : ∀ x, dom x → Good (a x)
  h_eq : ∀ x, dom x → (a x).h = h x

/-- How the arcs are stored. -/
abbrev arcL : Layout (ℕ × ℕ × ℕ × ℤ) := Layout.nat.prod (Layout.nat.prod (Layout.nat.prod .int))

/-- A number up to `2^(c h)` has `O(h)` bits. -/
theorem size_of_le {z c h : ℕ} (hz : z ≤ 2 ^ (c * h)) : Nat.size z ≤ (c + 1) * (h + 1) := by
  have h1 : Nat.size z ≤ c * h + 1 :=
    Nat.size_le.2 (hz.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  have e : (c + 1) * (h + 1) = c * h + c + h + 1 := by ring
  omega

namespace Env

variable (E : Env L a dom h T)

include E

/-- The instance stays at hand when there is a further object. -/
theorem lift {S : Layout σ} {D : X × σ → Prop} (hD : ∀ y, D y → dom y.1) (T' : X × σ → ℕ)
    (hT : ∀ y, D y → T y.1 = 0) : Env (L.prod S) (fun y => a y.1) D (fun y => h y.1) T' where
  prog := BoxProgram.mono (CheckProgram.lift E.prog hD) (fun _ h => h) 0 fun y hy => by
    have := hT y hy; omega
  good y hy := E.good _ (hD y hy)
  h_eq y hy := E.h_eq _ (hD y hy)

theorem fields : Computes L (Layout.nat.prod (Layout.nat.prod (arcL.list.prod Layout.int.list)))
    (fun x => ((a x).n, (a x).h, (a x).arcs, (a x).inflow)) dom h T :=
  uncomap _ E.prog

theorem n : Computes L .nat (fun x => (a x).n) dom h T := fst E.fields

theorem hh : Computes L .nat h dom h T :=
  BoxProgram.congr (fst (snd E.fields)) fun x hx => (E.h_eq x hx).symm

theorem amt : Amt L dom h T h := ⟨E.hh, 1, fun _ _ => by omega⟩

theorem k : Computes L .nat (fun x => (a x).k) dom h T :=
  comp (F := fun x => (a x).arcs) (time' := fun _ => 0) (Computes.length arcL fun _ => 0)
    (fst (snd (snd E.fields))) 0 (fun _ _ => trivial) (fun _ _ => Nat.zero_le _)
    fun _ _ => Nat.zero_le _

theorem size_n (c : ℕ) (hc : c ≤ 2) : ∀ x, dom x → Nat.size ((a x).n + c) ≤ 2 * (h x + 1) :=
  fun x hx => size_of_le (c := 1) (by
    have := (E.good x hx).n_le
    rw [E.h_eq x hx] at this
    rw [one_mul]; omega)

theorem size_k : ∀ x, dom x → Nat.size (a x).k ≤ 2 * (h x + 1) := fun x hx =>
  size_of_le (c := 1) (by
    have := (E.good x hx).k_le
    rw [E.h_eq x hx] at this
    rwa [one_mul])

theorem succ_n (c : ℕ) (hc : c ≤ 2) : Computes L .nat (fun x => (a x).n + c) dom h T :=
  comp (F := fun x => ((a x).n, c)) computes_add (pair E.n (natConst c _ _ _)) 4
    (fun _ _ => trivial) (fun x hx => by
      have h1 := E.size_n 0 (by omega) x hx
      have h2 : Nat.size c ≤ 2 := (size_le_self c).trans hc
      simp only [bits₂]
      rw [Nat.add_zero] at h1
      omega) fun _ _ => Nat.zero_le _

section Arc

variable {i : X → ℕ} (hi : Computes L .nat i dom h T) (hlt : ∀ x, dom x → i x < (a x).k)

include hi hlt

theorem arc : Computes L arcL (fun x => arcAt (a x) (i x)) dom h T :=
  entry _ (fst (snd (snd E.fields))) hi hlt

theorem src : Computes L .nat (fun x => (arcAt (a x) (i x)).1) dom h T := fst (E.arc hi hlt)

theorem tgt : Computes L .nat (fun x => (arcAt (a x) (i x)).2.1) dom h T := fst (snd (E.arc hi hlt))

theorem cap : Computes L .nat (fun x => (arcAt (a x) (i x)).2.2.1) dom h T :=
  fst (snd (snd (E.arc hi hlt)))

theorem capNum : Num L dom h T fun x => ((arcAt (a x) (i x)).2.2.1 : ℤ) :=
  Num.ofNat (E.cap hi hlt) 2 fun x hx => size_of_le (c := 1) (by
    have := (E.good x hx).cap_le _ (hlt x hx)
    rw [E.h_eq x hx] at this
    rwa [one_mul])

theorem cost : Num L dom h T fun x => (arcAt (a x) (i x)).2.2.2 :=
  ⟨snd (snd (snd (E.arc hi hlt))), 2, fun x hx => size_of_le (c := 1) (by
    have := (E.good x hx).cost_le _ (hlt x hx)
    rw [E.h_eq x hx] at this
    rwa [one_mul])⟩

end Arc

/-- The net inflow of a vertex. -/
theorem inflow {v : X → ℕ} (hv : Computes L .nat v dom h T) :
    Num L dom h T fun x => inflowAt (a x) (v x) := by
  refine ⟨?_, 2, fun x hx => size_of_le (c := 1) (by
    have := (E.good x hx).inflow_le (v x)
    rw [E.h_eq x hx] at this
    rwa [one_mul])⟩
  have hc : Computes L .bool (fun x => decide (v x < (a x).n)) dom h T :=
    comp (F := fun x => (v x, (a x).n)) (treeFast_lt fun _ => 0) (pair hv E.n) 0
      (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) fun _ _ => Nat.zero_le _
  have h1 : Computes L .int (fun x => inflowAt (a x) (v x))
      (fun x => dom x ∧ decide (v x < (a x).n) = true) h T :=
    entry 0 (BoxProgram.mono (snd (snd (snd E.fields))) (fun _ h => h.1) 1 fun _ _ => by omega)
      (BoxProgram.mono hv (fun _ h => h.1) 1 fun _ _ => by omega) fun x hx => by
        rw [(E.good x hx.1).inflow_length]
        exact of_decide_eq_true hx.2
  have h2 : Computes L .int (fun _ => (0 : ℤ)) (fun x => dom x ∧ decide (v x < (a x).n) = false) h T :=
    Num.zero.1
  refine BoxProgram.congr (BoxProgram.mono (hc.ite h1 h2) (fun _ h => h) 2 fun _ _ => by omega)
    fun x hx => ?_
  split_ifs with hlt
  · rfl
  · rw [inflowAt, List.getD_eq_default]
    rw [(E.good x hx).inflow_length]
    simpa using hlt

end Env

/-! ### Net inflows -/

theorem ents_length (A : StoredInstance) : (ents A).length = 2 * A.k := by
  simp [ents]; omega

theorem scatDom {A : StoredInstance} (hA : Good A) {f : List ℤ} (hf : f.length = A.k) {c : ℕ}
    (hc : ∀ z ∈ f, Nat.size z.natAbs ≤ c * (A.h + 1)) :
    ScatDom (c + 4) (A.h, A.n + 1, ents A, f) := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun z hz => ?_, ?_⟩
  · simp only [ents, List.mem_append, List.mem_map, List.mem_range] at he
    change e.1 < A.n + 1 ∧ e.2.1 < f.length
    rw [hf]
    rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨Nat.lt_succ_of_le (hA.tgt_le i hi), hi⟩
    · exact ⟨Nat.lt_succ_of_le (hA.src_le i hi), hi⟩
  · simp only [ents, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact le_rfl
  · exact (hc z hz).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · change Nat.size (ents A).length ≤ (c + 4) * (A.h + 1)
    rw [ents_length]
    have h1 := size_mul_le 2 A.k
    have h2 : Nat.size A.k ≤ 2 * (A.h + 1) := size_of_le (c := 1) (by rw [one_mul]; exact hA.k_le)
    have h3 := size_le_self 2
    have e : (c + 4) * (A.h + 1) = c * (A.h + 1) + 4 * (A.h + 1) := by ring
    omega

/-- The net inflows have `O(h)` bits. -/
theorem size_net {A : StoredInstance} (hA : Good A) {f : List ℤ} (hf : f.length = A.k) {c : ℕ}
    (hc : ∀ z ∈ f, Nat.size z.natAbs ≤ c * (A.h + 1)) :
    ∀ z ∈ net A f, Nat.size z.natAbs ≤ (2 * (c + 4) + 64) * (A.h + 1) := by
  intro z hz
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
  have := size_psum (scatDom hA hf hc) (ents A).length t
  simp only [List.take_length] at this
  exact this

namespace Env

variable (E : Env L a dom h T)

include E

/-- The entries of the incidence matrix. -/
theorem ents (K : ℕ) (hK : ∀ x, dom x → (a x).k ≤ K * (T x + 1)) :
    Computes L entL.list (fun x => ents (a x)) dom h T := by
  have hdat := pair E.prog (natConst 0 dom h T)
  -- it is enough to read the instance, so the passes take constant time
  have E' : Env (L := StoredInstance.layout) (fun A => A) (fun A => Good A) (fun A => A.h)
      (fun _ => 0) := ⟨ident _ _ _ _, fun _ h => h, fun _ _ => rfl⟩
  have E₂ := E'.lift (S := .nat) (D := fun y => Good y.1 ∧ y.2 < y.1.k) (fun _ h => h.1)
    (fun _ => 0) fun _ _ => rfl
  have hi : Computes (StoredInstance.layout.prod .nat) .nat (fun y => y.2)
      (fun y => Good y.1 ∧ y.2 < y.1.k) (fun y => y.1.h) (fun _ => 0) := snd (ident _ _ _ _)
  have hc : Amt (StoredInstance.layout.prod .nat) (fun y => Good y.1 ∧ y.2 < y.1.k) (fun y => y.1.h)
      (fun _ => 0) fun y => 64 * y.1.h := E₂.amt.cmul 64
  have E₃ : Env StoredInstance.layout (fun A => A) (fun A => Good A) (fun A => A.h) (fun A => A.k) :=
    ⟨ident _ _ _ _, fun _ h => h, fun _ _ => rfl⟩
  have h1 := tabulate (C := entL) E₃.k (pair (E₂.tgt hi fun _ h => h.2)
    (pair hi (pair (TreeFast.boolConst false) hc.1))) (fun _ => 0) (fun _ _ _ => le_rfl) 1
    fun x _ => by omega
  have h2 := tabulate (C := entL) E₃.k (pair (E₂.src hi fun _ h => h.2)
    (pair hi (pair (TreeFast.boolConst true) hc.1))) (fun _ => 0) (fun _ _ _ => le_rfl) 1
    fun x _ => by omega
  have h3 := comp (Computes.append entL fun _ => 0) (pair h1 h2) 2 (fun _ _ => trivial)
    (fun _ _ => Nat.zero_le _) fun x _ => by simp; omega
  exact comp h3 E.prog (K + 1) E.good (fun x hx => by
    rw [E.h_eq x hx]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    fun x hx => (hK x hx).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

/-- The net inflows of a vector, in `O(k)` word operations. -/
theorem net {f : X → List ℤ} (hf : Computes L Layout.int.list f dom h T)
    (hlen : ∀ x, dom x → (f x).length = (a x).k) (c : ℕ)
    (hc : ∀ x, dom x → ∀ z ∈ f x, Nat.size z.natAbs ≤ c * (h x + 1))
    (K : ℕ) (hK : ∀ x, dom x → (a x).k ≤ K * (T x + 1)) :
    Computes L Layout.int.list (fun x => net (a x) (f x)) dom h T :=
  BoxProgram.congr (scatter E.hh (E.succ_n 1 (by omega)) (E.ents K hK) hf (c + 4)
    (fun x hx => by
      rw [← E.h_eq x hx]
      exact scatDom (E.good x hx) (hlen x hx) fun z hz => by rw [E.h_eq x hx]; exact hc x hx z hz)
    (4 * K) fun x hx => by
      have h1 := hK x hx
      have h2 := (E.good x hx).n_le_k
      have h3 := (E.good x hx).k_pos
      rw [ents_length, Nat.mul_assoc]
      omega) fun x hx => by rw [CheckProgram.net, E.h_eq x hx]

end Env

end CheckProgram

end MinCostFlowRandomizedNearLinear
