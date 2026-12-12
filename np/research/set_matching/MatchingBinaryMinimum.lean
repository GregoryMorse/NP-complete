import MatchingPorts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MatchingBinaryMinimum
open MatchingPorts

theorem selected_size (p : Perfect) (w : Fin p.rows.length → Bool) (good : p.valid w) :
    (selected w).length = p.q := by
  have h := (full_axis_iff _ _).mp (good .x)
  exact Nat.le_antisymm (selected_capacity _ _ h.1) h.2

/-- A distinct perfect matching cannot replace just one triple. The uniquely
    uncovered coordinate on each axis would force the old triple itself. -/
theorem second_new_row (p : Perfect) (u v : Fin p.rows.length → Bool)
    (left : p.valid u) (right : p.valid v) (i : Fin p.rows.length)
    (newU : u i = false) (newV : v i = true) :
    ∃ j, j ≠ i ∧ u j = false ∧ v j = true := by
  apply Classical.byContradiction
  intro noSecond
  have onlyNew (j : Fin p.rows.length) (uj : u j = false) (vj : v j = true) : j = i :=
    Classical.byContradiction (fun ne => noSecond ⟨j,ne,uj,vj⟩)
  have missingU (a : Axis) : ∃ j, u j = true ∧ v j = false ∧ p.layout.position a j = p.layout.position a i := by
    obtain ⟨j,hit⟩ := (left a (p.layout.position a i)).1
    have h : p.layout.position a j = p.layout.position a i ∧ u j = true := by simpa using hit
    have distinct : j ≠ i := by intro eq; subst j; simp [newU] at h
    have absent : v j = false := by
      cases vj : v j
      · rfl
      · exact (distinct (((full_axis_iff _ _).mp (right a)).1 j i vj newV h.1)).elim
    exact ⟨j,h.2,absent,h.1⟩
  obtain ⟨j,ju,jv,jx⟩ := missingU .x
  have onlyLost (k : Fin p.rows.length) (ku : u k = true) (kv : v k = false) : k = j := by
    obtain ⟨b,hit⟩ := (right .x (p.layout.position .x k)).1
    have h : p.layout.position .x b = p.layout.position .x k ∧ v b = true := by simpa using hit
    have different : b ≠ k := by intro eq; subst b; simp [kv] at h
    have absent : u b = false := by
      cases ub : u b
      · rfl
      · exact (different (((full_axis_iff _ _).mp (left .x)).1 b k ub ku h.1)).elim
    have eq := onlyNew b absent h.2
    subst b
    exact ((full_axis_iff _ _).mp (left .x)).1 k j ku ju (h.1.symm.trans jx.symm)
  have allCoordinates (a : Axis) : p.layout.position a j = p.layout.position a i := by
    obtain ⟨k,ku,kv,eq⟩ := missingU a
    rwa [onlyLost k ku kv] at eq
  have rows : p.rows.get j = p.rows.get i :=
    Prod.ext (allCoordinates .x) (Prod.ext (allCoordinates .y) (allCoordinates .z))
  have same : j = i := Fin.ext (p.distinct.getElem_inj.mp rows)
  subst j
  simp [newU] at ju

/-- Cost lower bounds for any two distinct raw perfect matchings. -/
theorem two_matching_lower_bound (p : Perfect) (u v : Fin p.rows.length → Bool)
    (left : p.valid u) (right : p.valid v) (different : u ≠ v) :
    2 ≤ p.q ∧ p.q+2 ≤ p.rows.length := by
  have bound (u v : Fin p.rows.length → Bool) (left : p.valid u) (right : p.valid v)
      (i : Fin p.rows.length) (ui : u i = false) (vi : v i = true) :
      2 ≤ p.q ∧ p.q+2 ≤ p.rows.length := by
    obtain ⟨j,apart,uj,vj⟩ := second_new_row p u v left right i ui vi
    have inV (k : Fin p.rows.length) (chosen : v k = true) : k ∈ selected v :=
      List.mem_filter.mpr ⟨List.mem_finRange k,chosen⟩
    have noI : i ∉ selected u := by simp [selected,ui]
    have noJ : j ∉ selected u := by simp [selected,uj]
    have pair : ([i,j] : List (Fin p.rows.length)).Nodup := by simp [Ne.symm apart]
    have lower := pair.length_le_of_subset (l₂ := selected v) (by
      intro k h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl
      · exact inV _ vi
      · exact inV _ vj)
    have outside : (i::j::selected u).Nodup := by
      simp only [List.nodup_cons,List.mem_cons,not_or]
      exact ⟨⟨Ne.symm apart,noI⟩,noJ,(List.nodup_finRange _).filter _⟩
    have many := outside.length_le_of_subset (l₂ := List.finRange p.rows.length)
      (fun k _ => List.mem_finRange k)
    simp only [List.length_cons,List.length_finRange,selected_size p u left] at many
    simp only [List.length_cons,List.length_nil,selected_size p v right] at lower
    omega
  have occurs : ∃ i, u i ≠ v i := by
    apply Classical.byContradiction
    intro none
    exact different (funext fun i => Classical.byContradiction (fun ne => none ⟨i,ne⟩))
  obtain ⟨i,ne⟩ := occurs
  cases ui : u i <;> cases vi : v i
  · exact (ne (ui.trans vi.symm)).elim
  · exact bound u v left right i ui vi
  · exact bound v u right left i vi ui
  · exact (ne (ui.trans vi.symm)).elim

abbrev binaryPort : Perfect := ⟨2,[(0,0,0),(1,1,1),(0,1,1),(1,0,0)],by decide⟩

private theorem binary_port_predicate (a b c d : Bool) :
    binaryPort.valid (fun i => [a,b,c,d].get (i.cast (by rfl))) ↔
      (a = true ∧ b = true ∧ c = false ∧ d = false) ∨
      (a = false ∧ b = false ∧ c = true ∧ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    rw [tight_threshold] <;> decide

def binaryMask (b : Bool) : Fin binaryPort.rows.length → Bool :=
  fun i => if i.val < 2 then !b else b

private theorem four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have bound := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

theorem binary_port_models (w : Fin binaryPort.rows.length → Bool) :
    binaryPort.valid w ↔ ∃ b,w = binaryMask b := by
  have shape : w = fun i => [w 0,w 1,w 2,w 3].get (i.cast (by rfl)) := by
    funext i
    rcases four_cases i with rfl | rfl | rfl | rfl <;> rfl
  constructor
  · intro good
    rw [shape,binary_port_predicate] at good
    rcases good with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · refine ⟨false,?_⟩
      rw [shape,a,b,c,d]
      funext i; rcases four_cases i with rfl | rfl | rfl | rfl <;> rfl
    · refine ⟨true,?_⟩
      rw [shape,a,b,c,d]
      funext i; rcases four_cases i with rfl | rfl | rfl | rfl <;> rfl
  · rintro ⟨b,rfl⟩
    rw [shape,binary_port_predicate]
    cases b <;> decide

def freeBit : WitnessEquiv Bool (Solutions perfectProblem binaryPort) where
  encode b := ⟨binaryMask b,(binary_port_models _).mpr ⟨b,rfl⟩⟩
  decode w := w.val 2
  decode_encode b := rfl
  encode_decode w := by
    obtain ⟨b,h⟩ := (binary_port_models _).mp w.property
    exact Subtype.ext (by change binaryMask (w.val 2) = w.val; rw [h]; rfl)

theorem free_bit_minimum (p : Perfect) (codec : WitnessEquiv Bool (Solutions perfectProblem p)) :
    2 ≤ p.q ∧ 4 ≤ p.rows.length := by
  have different : (codec.encode false).val ≠ (codec.encode true).val := by
    intro h
    have eq := codec.encode_injective (Subtype.ext h)
    contradiction
  obtain ⟨size,rows⟩ := two_matching_lower_bound p _ _ (codec.encode false).property
    (codec.encode true).property different
  exact ⟨size,by omega⟩

theorem free_bit_attained : binaryPort.q = 2 ∧ binaryPort.rows.length = 4 := ⟨rfl,rfl⟩

end NPFormal.MatchingBinaryMinimum
