module

public import MinCostFlowRandomizedNearLinear.Program.Attempts
public import MinCostFlowRandomizedNearLinear.Program.Prepare.Algorithm

/-!
# The preparation of Algorithm 2: reading the instance

The words of the instance are already stored as we need them. The arcs are a list of quadruples from the
address `3` on, and the net inflows follow. So the program only computes the two addresses.
-/

@[expose] public section

namespace MinCostFlowRandomizedNearLinear

namespace PrepareProgram

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

variable {n m : ℕ}

/-- The arcs of an instance as they are stored. -/
def arcsOf (J : FlowInstance (Fin n) (Fin m)) : List Arc :=
  List.ofFn fun i => ((J.graph.src i : ℕ), (J.graph.tgt i : ℕ), J.capacity i, J.cost i)

/-- An instance as it is read. -/
def rawOf (x : AnyInstance) : Raw := (x.1, arcsOf x.2.2, List.ofFn x.2.2.inflow)

/-- The four words of an arc. -/
def arcWords (a : Arc) : List ℕ := [a.1, a.2.1, a.2.2.1, Signed.encode a.2.2.2]

theorem encode_eq (J : FlowInstance (Fin n) (Fin m)) :
    J.encode = n :: m :: ((arcsOf J).flatMap arcWords ++ (List.ofFn J.inflow).map Signed.encode) := by
  unfold FlowInstance.encode arcsOf
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map, List.map_map]
  rfl

theorem length_arcWords (l : List Arc) : (l.flatMap arcWords).length = l.length * 4 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    change 4 + _ = _
    omega

theorem getElem?_arcWords (l r : List Arc) (w : List ℕ) (a : Arc) (j : ℕ) (hj : j < 4) :
    ((l ++ a :: r).flatMap arcWords ++ w)[l.length * 4 + j]? = (arcWords a)[j]? := by
  have hj' : j < (arcWords a).length := hj
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [length_arcWords]; omega), length_arcWords, Nat.add_sub_cancel_left,
    List.getElem?_append_left hj']

/-- Word `j` of arc `i`. -/
theorem word_arc (l : List Arc) (w : List ℕ) (i : ℕ) (hi : i < l.length) (j : ℕ) (hj : j < 4) :
    (l.flatMap arcWords ++ w)[i * 4 + j]? = (arcWords l[i])[j]? := by
  have h := getElem?_arcWords (l.take i) (l.drop (i + 1)) w l[i] j hj
  rwa [← List.drop_eq_getElem_cons hi, List.take_append_drop, List.length_take,
    Nat.min_eq_left hi.le] at h

/-- The start of the memory: the length, and then the words. -/
theorem init_mem (l : List ℕ) (a : ℕ) : (Memory.State.init l).mem (a + 1) = l[a]?.getD 0 := by
  change (Data.init (r := 0) l).mem (a + 1) = _
  simp [Data.init]

/-- The first registers and addresses: `n`, `m`, the address of the arcs, their number, the address of the
net inflows and their number. -/
theorem decode_words : Comp (k := 2) (l := 5) (X := AnyInstance)
    (fun x v s => v = ![x.1, x.2.1] ∧ 3 + x.2.1 * 4 + x.1 ≤ s.frontier)
    (fun x _ s v' s' => v' = ![x.1, 3, x.2.1, 3 + x.2.1 * 4, x.1] ∧ s' = s) (fun _ => 0) (fun _ => 0) := by
  let g : Fin 5 → (Fin 2 → ℕ) → ℕ := fun i v => ![v 0, 3, v 1, 3 + v 1 * 4, v 0] i
  refine (Comp.glue (k := 2) (l := 5) _ _ g g (P := fun _ => True) 3 (fun i => ?_)
    (fun _ _ _ _ => trivial) ?_).post (fun _ _ _ h => h) ?_
  · fin_cases i
    · exact .proj 0 fun _ _ => le_rfl
    · exact .const 3 fun _ _ => le_rfl
    · exact .proj 1 fun _ _ => le_rfl
    · exact glue_add (.const 3 fun _ _ => Nat.le_add_right _ _)
        (glue_proj_mul _ _ fun _ _ => Nat.le_add_left _ _) fun _ _ => le_rfl
    · exact .proj 0 fun _ _ => le_rfl
  · rintro x v s w i ⟨rfl, h⟩ hv hw hK
    fin_cases i
    · exact hv 0
    · exact hK
    · exact hv 1
    · refine hw.frontier_fits.of_le ?_
      change 3 + x.2.1 * 4 ≤ _
      omega
    · exact hv 0
  · rintro x v s v' s' ⟨rfl, h⟩ ⟨rfl, rfl⟩
    refine ⟨funext fun i => ?_, rfl⟩
    fin_cases i <;> rfl

theorem length_encode (J : FlowInstance (Fin n) (Fin m)) : J.encode.length = m * 4 + n + 2 := by
  rw [encode_eq]
  simp only [List.length_cons, List.length_append, length_arcWords, List.length_map, List.length_ofFn,
    arcsOf]

/-- What the memory holds, in terms of the arcs and the net inflows. -/
theorem holds_raw (x : AnyInstance) (s : Memory.State)
    (h : (Layout.input fun x : AnyInstance => x.2.2.encode).Holds x (fun i => i.elim0) s) :
    rawL.Holds (rawOf x) ![x.1, 3, x.2.1, 3 + x.2.1 * 4, x.1] s := by
  obtain ⟨n, m, J⟩ := x
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  rw [length_encode] at h1 h2
  have hm : (arcsOf J).length = m := List.length_ofFn
  have hmem : ∀ a, a < m * 4 + n → s.mem (3 + a) =
      ((arcsOf J).flatMap arcWords ++ (List.ofFn J.inflow).map Signed.encode)[a]?.getD 0 := by
    intro a ha
    rw [h2 _ (by omega), show 3 + a = (a + 2) + 1 by omega, init_mem, encode_eq]
    rfl
  refine ⟨rfl, ⟨hm.symm, ?_, fun i hi => ?_⟩, List.length_ofFn.symm, ?_, fun i hi => ?_⟩
  · change 3 + (arcsOf J).length * 4 ≤ _
    omega
  · have hi : i < (arcsOf J).length := hi
    have hw : ∀ j < 4, s.mem (3 + i * 4 + j) = (arcWords (arcsOf J)[i])[j]?.getD 0 := fun j hj => by
      rw [Nat.add_assoc, hmem _ (by omega), word_arc _ _ i hi j hj]
    exact ⟨hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega)⟩
  · change 3 + m * 4 + (List.ofFn J.inflow).length * 1 ≤ _
    rw [List.length_ofFn]
    omega
  · have hi' : i < (List.ofFn J.inflow).length := hi
    have hn : i < n := by simpa using hi'
    change s.mem (3 + m * 4 + i * 1 + 0) = Signed.encode (List.ofFn J.inflow)[i]
    rw [show 3 + m * 4 + i * 1 + 0 = 3 + (m * 4 + i) by omega, hmem _ (by omega),
      List.getElem?_append_right (by rw [length_arcWords, hm]; omega), length_arcWords, hm,
      Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hi']
    rfl

/-- Read the instance. -/
theorem rawOf_computes : Computes (Layout.input fun x : AnyInstance => x.2.2.encode) rawL rawOf
    (fun _ => True) (fun _ => 0) (fun _ => 0) := by
  let In := Layout.input fun x : AnyInstance => x.2.2.encode
  let R : AnyInstance → (Fin 0 → ℕ) → Memory.State → Prop := fun x v s => True ∧ In.Holds x v s
  have h₁ : Comp R (fun _ _ s v' s' => (∀ j : Fin 2, v' j = s.mem (1 + j)) ∧ s' = s) (fun _ => 0)
      (fun _ => 0) :=
    Comp.readBlock 2 (fun _ => 1) (P := fun _ => True) (fun _ hb => .const 1 hb)
      (fun _ _ _ _ => trivial) fun x v s h => by
        have h1 := h.2.1
        dsimp only at h1
        rw [length_encode] at h1
        omega
  refine Comp.toComputes (A := In) (B := rawL) ((Comp.seq (time₂ := fun _ => 0) h₁ decode_words
    ?_).const_time 0 fun _ => le_rfl)
  rintro x v s a s' ⟨-, h⟩ ⟨ha, rfl⟩
  have h1 := h.1
  have h2 := h.2
  dsimp only at h1 h2
  rw [length_encode] at h1 h2
  refine ⟨x, ⟨funext fun i => ?_, by omega⟩, le_rfl, le_rfl, ?_⟩
  · rw [ha i]
    have h3 : ∀ j < 2, s'.mem (1 + j) = x.2.2.encode[j]?.getD 0 := fun j hj => by
      rw [h2 _ (by omega), Nat.add_comm, init_mem]
    fin_cases i
    · exact h3 0 (by omega)
    · exact h3 1 (by omega)
  · rintro b s'' ⟨rfl, rfl⟩
    refine ⟨holds_raw x _ ?_, le_rfl, fun _ _ => rfl⟩
    rwa [show v = fun i => i.elim0 from funext fun i => i.elim0] at h

end PrepareProgram

end MinCostFlowRandomizedNearLinear
