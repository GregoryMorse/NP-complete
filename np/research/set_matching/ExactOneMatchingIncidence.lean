import ExactOneMatchingLayout
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOneMatching
open MatchingPorts (Axis coordinate)
open MatchingOccurrenceCycle (next previous next_previous previous_next)
open PermutationMatrix (ExactlyOne)

theorem two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have lt := i.isLt
  by_cases z : i.val = 0
  · exact Or.inl (Fin.ext z)
  · exact Or.inr (Fin.ext (by omega))

abbrev degree {p : Input} : Vertex p → Nat
  | .occ _ => 2
  | .clause _ => 3
  | .privateVertex _ _ => 4

def candidate (p : Input) (a : Axis) (v : Vertex p) (j : Fin (degree v)) : Row p :=
  match a,v with
  | .x,.occ i => if j.val = 0 then .pick i (!(sign p i)) else .filler i
  | .y,.occ i => .pick i (j.val == 0)
  | .z,.occ i => if j.val = 0 then .pick i true else .pick (previous (owner p) i) false
  | .x,.clause c =>
    let i := occurrence c j
    .pick i (sign p i)
  | .y,.clause c | .z,.clause c => .filler (occurrence c j)
  | _,.privateVertex g _ => .privateRow g j

theorem candidate_inj (p : Input) (a : Axis) (v : Vertex p)
    (i j : Fin (degree v)) (equal : candidate p a v i = candidate p a v j) : i = j := by
  cases v with
  | occ _ =>
    rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl
    all_goals first | rfl | cases a <;> simp [candidate] at equal
  | clause c =>
    have sameOccurrence : occurrence c i = occurrence c j := by
      cases a with
      | x => exact (Row.pick.inj equal).1
      | y | z => exact Row.filler.inj equal
    exact (position_occurrence c i).symm.trans
      ((congrArg positionInClause sameOccurrence).trans (position_occurrence c j))
  | privateVertex _ _ => cases a <;> exact (Row.privateRow.inj equal).2

theorem candidate_complete (p : Input) (a : Axis) (v : Vertex p) (r : Row p)
    (hit : vertex p a r = v) : ∃ j, candidate p a v j = r := by
  cases r with
  | privateRow g k =>
    have eq : v = .privateVertex g (privateCoordinate a k) := by cases a <;> exact hit.symm
    clear hit
    subst v
    exact ⟨k,by cases a <;> rfl⟩
  | filler i =>
    cases a with
    | x =>
      have eq : v = .occ i := hit.symm
      clear hit
      subst v
      exact ⟨1,rfl⟩
    | y | z =>
      have eq : v = .clause (clauseOf i) := hit.symm
      clear hit
      subst v
      refine ⟨positionInClause i,?_⟩
      exact congrArg Row.filler (occurrence_split i)
  | pick i b =>
    cases a with
    | x =>
      change (if b = sign p i then Vertex.clause (clauseOf i) else Vertex.occ i) = v at hit
      split at hit
      · rename_i eq
        subst v
        exact ⟨positionInClause i,by simp [candidate,eq]⟩
      · rename_i ne
        subst v
        have opposite : (!(sign p i)) = b := by cases b <;> cases h : sign p i <;> simp_all
        exact ⟨0,by simp [candidate,opposite]⟩
    | y =>
      have eq : v = .occ i := hit.symm
      clear hit
      subst v
      cases b
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
    | z =>
      cases b
      · have eq : v = .occ (next (owner p) i) := hit.symm
        clear hit
        subst v
        exact ⟨1,by simp [candidate,previous_next]⟩
      · have eq : v = .occ i := hit.symm
        clear hit
        subst v
        exact ⟨0,rfl⟩

def column (p : Input) (w : Row p → Bool) (a : Axis) (v : Vertex p) : Fin (degree v) → Bool :=
  fun i => decide (vertex p a (candidate p a v i) = v) && w (candidate p a v i)

def Covered (p : Input) (w : Row p → Bool) : Prop :=
  ∀ a v, ExactlyOne (column p w a v)

theorem column_eq_x_occ (p : Input) (w : Row p → Bool) (i : Fin (occurrenceCount p)) :
    column p w .x (.occ i) = fun j => if j.val = 0 then w (.pick i (!(sign p i))) else w (.filler i) := by
  funext j
  rcases two_cases j with rfl | rfl
  · cases h : sign p i <;> simp [column,candidate,vertex,h]
  · simp [column,candidate,vertex]

theorem column_eq_y_occ (p : Input) (w : Row p → Bool) (i : Fin (occurrenceCount p)) :
    column p w .y (.occ i) = fun j => if j.val = 0 then w (.pick i true) else w (.pick i false) := by
  funext j
  rcases two_cases j with rfl | rfl <;> simp [column,candidate,vertex]

theorem column_eq_z_occ (p : Input) (w : Row p → Bool) (i : Fin (occurrenceCount p)) :
    column p w .z (.occ i) = fun j => if j.val = 0 then w (.pick i true) else w (.pick (previous (owner p) i) false) := by
  funext j
  rcases two_cases j with rfl | rfl
  · simp [column,candidate,vertex]
  · simp [column,candidate,vertex,next_previous]

theorem column_eq_x_clause (p : Input) (w : Row p → Bool) (c : Fin (clauseCount p)) :
    column p w .x (.clause c) = fun j => w (.pick (occurrence c j) (sign p (occurrence c j))) := by
  funext j
  simp [column,candidate,vertex,clause_occurrence c j]

theorem column_eq_y_clause (p : Input) (w : Row p → Bool) (c : Fin (clauseCount p)) :
    column p w .y (.clause c) = fun j => w (.filler (occurrence c j)) := by
  funext j
  simp [column,candidate,vertex,clause_occurrence c j]

theorem column_eq_z_clause (p : Input) (w : Row p → Bool) (c : Fin (clauseCount p)) :
    column p w .z (.clause c) = fun j => w (.filler (occurrence c j)) := by
  funext j
  simp [column,candidate,vertex,clause_occurrence c j]

theorem column_eq_private (p : Input) (w : Row p → Bool) (a : Axis)
    (g : Fin (unused p).length) (k : Fin 2) :
    column p w a (.privateVertex g k) = fun j => decide (privateCoordinate a j = k) && w (.privateRow g j) := by
  funext j
  cases a <;> simp [column,candidate,vertex]

@[simp] theorem output_row_count (p : Input) : (output p).rows.length = rowCount p := by
  simp only [output,rows,List.length_map,List.length_finRange]

def outputIndex (p : Input) (r : Row p) : Fin (output p).rows.length := (index r).cast (output_row_count p).symm

def maskAt (p : Input) (i : Fin (output p).rows.length) : Row p := rowAt p (i.cast (output_row_count p))

@[simp] theorem maskAt_outputIndex (p : Input) (r : Row p) : maskAt p (outputIndex p r) = r := rowAt_index p r

@[simp] theorem outputIndex_maskAt (p : Input) (i : Fin (output p).rows.length) : outputIndex p (maskAt p i) = i := by
  apply Fin.ext
  exact congrArg (fun v : Fin (rowCount p) => v.val) (index_rowAt p (i.cast (output_row_count p)))

theorem axis_size (p : Input) (a : Axis) :
    MatchingPorts.size (partSize p) (partSize p) (partSize p) a = partSize p := by cases a <;> rfl

def axisLabel (p : Input) (a : Axis) (v : Vertex p) : Fin (MatchingPorts.size (partSize p) (partSize p) (partSize p) a) :=
  (label a v).cast (axis_size p a).symm

theorem output_position (p : Input) (a : Axis) (i : Fin (output p).rows.length) :
    (output p).layout.position a i = axisLabel p a (vertex p a (maskAt p i)) := by
  have h : (output p).rows.get i = emit p (maskAt p i) := by
    change (rows p)[i.val]'i.isLt = _
    rw [List.getElem_map,List.getElem_finRange]
    rfl
  unfold MatchingPorts.Layout.position
  change coordinate a ((output p).rows.get i) = _
  rw [h]
  cases a <;> rfl

theorem one_along {A B : Type} (f : A → B) (a : A → Bool) (b : B → Bool)
    (same : ∀ i, a i = b (f i)) (inj : ∀ i j,f i=f j → i=j)
    (all : ∀ j,b j = true → ∃ i,f i=j) : ExactlyOne a ↔ ExactlyOne b := by
  constructor
  · rintro ⟨⟨i,hi⟩,unique⟩
    refine ⟨⟨f i,(same i).symm.trans hi⟩,?_⟩
    intro j k hj hk
    obtain ⟨u,rfl⟩ := all j hj
    obtain ⟨v,rfl⟩ := all k hk
    exact congrArg f (unique u v ((same u).trans hj) ((same v).trans hk))
  · rintro ⟨⟨j,hj⟩,unique⟩
    obtain ⟨i,rfl⟩ := all j hj
    exact ⟨⟨i,(same i).trans hj⟩,fun u v hu hv => inj u v
      (unique (f u) (f v) ((same u).symm.trans hu) ((same v).symm.trans hv))⟩

def rowMask (p : Input) (w : Fin (output p).rows.length → Bool) : Row p → Bool :=
  fun r => w (outputIndex p r)

theorem output_valid_iff (p : Input) (w : Fin (output p).rows.length → Bool) :
    (output p).valid w ↔ Covered p (rowMask p w) := by
  have columnAt (a : Axis) (v : Vertex p) :
      ExactlyOne (column p (rowMask p w) a v) ↔ ExactlyOne (fun i =>
        decide ((output p).layout.position a i = axisLabel p a v) && w i) := by
    let f := fun j => outputIndex p (candidate p a v j)
    have hit (i : Fin (output p).rows.length) :
        (output p).layout.position a i = axisLabel p a v ↔ vertex p a (maskAt p i) = v := by
      rw [output_position]
      constructor
      · intro same
        have eq := congrArg (fun v : Fin (MatchingPorts.size _ _ _ a) => v.val) same
        exact label_inj a _ _ (Fin.ext eq)
      · intro same
        rw [same]
    apply one_along f
    · intro j
      unfold column rowMask
      change (decide (vertex p a (candidate p a v j) = v) && w (f j)) = _
      have same := hit (f j)
      simp only [f,maskAt_outputIndex] at same
      apply congrArg (· && w (f j))
      exact Bool.eq_iff_iff.mpr ⟨fun yes => decide_eq_true (same.mpr (of_decide_eq_true yes)),
        fun yes => decide_eq_true (same.mp (of_decide_eq_true yes))⟩
    · intro i j same
      have eq := congrArg (maskAt p) same
      exact candidate_inj p a v i j (by simpa only [f,maskAt_outputIndex] using eq)
    · intro i chosen
      have equal := ((Bool.and_eq_true_iff.mp chosen).1)
      obtain ⟨j,eq⟩ := candidate_complete p a v (maskAt p i) ((hit i).mp (of_decide_eq_true equal))
      exact ⟨j,by simp only [f,eq,outputIndex_maskAt]⟩
  constructor
  · intro valid a v
    exact (columnAt a v).mpr (valid a _)
  · intro valid a i
    obtain ⟨v,same⟩ := label_onto a (i.cast (axis_size p a))
    have eq : axisLabel p a v = i :=
      Fin.ext (congrArg (fun i : Fin (partSize p) => i.val) same)
    have h := (columnAt a v).mp (valid a v)
    exact eq ▸ h

end NPFormal.ExactOneMatching
