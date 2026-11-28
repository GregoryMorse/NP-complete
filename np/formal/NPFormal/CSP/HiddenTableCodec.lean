import NPFormal.CSP.FiniteDomainTables
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.HiddenTableCodec
open FiniteDomainTables

/-- Keep a tuple's original row index. Adding the index once per
    high-arity constraint is an ordinary exact witness extension. -/
def tuplesAt {n : Nat} (t : Table n) (column : Fin t.scope.length) : List (Nat × Nat) :=
  (List.finRange t.tuples.length).filterMap (fun i =>
    ((t.tuples.get i)[column.val]?).map (fun label => (label,i.val)))

def valueAt {n : Nat} (t : Table n) (shaped : ∀ row∈t.tuples,row.length=t.scope.length)
    (column : Fin t.scope.length) (i : Fin t.tuples.length) : Nat :=
  let fit := shaped _ (List.get_mem t.tuples i)
  (t.tuples.get i)[column.val]'(fit.symm ▸ column.isLt)

theorem tuplesAt_layout {n : Nat} (t : Table n) (shaped : ∀ row∈t.tuples,row.length=t.scope.length)
    (column : Fin t.scope.length) :
    tuplesAt t column=(List.finRange t.tuples.length).map (fun i => (valueAt t shaped column i,i.val)) := by
  have defined (i : Fin t.tuples.length) :
      ((t.tuples.get i)[column.val]?).map (fun label => (label,i.val))=
        some (valueAt t shaped column i,i.val) := by
    have fit := shaped _ (List.get_mem t.tuples i)
    have bounded : column.val<(t.tuples.get i).length := fit.symm ▸ column.isLt
    simp only [List.getElem?_eq_getElem bounded,Option.map_some,valueAt]
  unfold tuplesAt
  rw [show _ = (fun i => some (valueAt t shaped column i,i.val)) from funext defined,
    List.filterMap_eq_map']

theorem tuplesAt_length {n : Nat} (t : Table n) (shaped : ∀ row∈t.tuples,row.length=t.scope.length)
    (column : Fin t.scope.length) : (tuplesAt t column).length=t.tuples.length := by
  rw [tuplesAt_layout t shaped,List.length_map,List.length_finRange]

theorem coordinate {n : Nat} (t : Table n) (column : Fin t.scope.length)
    (i : Fin t.tuples.length) (label : Nat) :
    (label,i.val)∈tuplesAt t column ↔ (t.tuples.get i)[column.val]?=some label := by
  constructor
  · intro included
    obtain ⟨j,_,comp⟩ := List.mem_filterMap.mp included
    change ((t.tuples.get j)[column.val]?).map (fun a => (a,j.val))=some (label,i.val) at comp
    cases h : (t.tuples.get j)[column.val]? with
    | none => rw [h] at comp; cases comp
    | some value =>
      rw [h] at comp
      have pair : (value,j.val)=(label,i.val) := Option.some.inj comp
      have same : j=i := Fin.ext (congrArg Prod.snd pair)
      have equal : value=label := congrArg Prod.fst pair
      rwa [same,equal] at h
  · intro found
    apply List.mem_filterMap.mpr
    exact ⟨i,List.mem_finRange _,by simp only [found,Option.map_some]⟩

theorem constraint_iff {n : Nat} (t : Table n)
    (lengths : ∀ row∈t.tuples,row.length=t.scope.length) (w : Fin n → Nat) (i : Fin t.tuples.length) :
    (∀ column : Fin t.scope.length,(w (t.scope.get column),i.val)∈tuplesAt t column) ↔
      t.tuples.get i=t.scope.map w := by
  have width := lengths _ (List.get_mem _ i)
  have expected : (t.scope.map w).length=t.scope.length := List.length_map _
  constructor
  · intro checks
    apply List.ext_getElem (width.trans expected.symm)
    intro j hj hRight
    have inScope : j<t.scope.length := by omega
    have read := (coordinate t ⟨j,inScope⟩ i (w (t.scope.get ⟨j,inScope⟩))).mp
      (checks ⟨j,inScope⟩)
    have h : (t.tuples.get i)[j]'hj = w (t.scope.get ⟨j,inScope⟩) := by
      simpa only [List.getElem?_eq_getElem hj,Option.some.injEq] using read
    rw [List.getElem_map]
    exact h
  · intro same column
    apply (coordinate t column i _).mpr
    rw [same]
    have value : column.val<(t.scope.map w).length := by simpa only [List.length_map] using column.isLt
    simp only [List.getElem?_eq_getElem value,List.getElem_map]
    rfl

def LocalModels {n : Nat} (t : Table n) (w : Fin n → Nat) :=
  {i : Fin t.tuples.length // ∀ column : Fin t.scope.length,
    (w (t.scope.get column),i.val)∈tuplesAt t column}

def unique {n : Nat} (t : Table n) (shaped : ∀ row∈t.tuples,row.length=t.scope.length)
    (distinct : t.tuples.Nodup) (w : Fin n → Nat) (present : t.scope.map w∈t.tuples) :
    WitnessEquiv Unit (LocalModels t w) where
  encode _ :=
    let loc : Fin t.tuples.length := ⟨t.tuples.idxOf (t.scope.map w),List.idxOf_lt_length_of_mem present⟩
    ⟨loc,(constraint_iff t shaped w loc).mpr (List.getElem_idxOf loc.isLt)⟩
  decode _ := ()
  decode_encode u := by cases u; rfl
  encode_decode i := by
    apply Subtype.ext
    apply Fin.ext
    have row := (constraint_iff t shaped w i.val).mp i.property
    change t.tuples.idxOf (t.scope.map w)=i.val.val
    rw [← row]
    exact distinct.idxOf_getElem i.val.val i.val.isLt

theorem rejected {n : Nat} (t : Table n) (shaped : ∀ row∈t.tuples,row.length=t.scope.length)
    (w : Fin n → Nat) (absent : t.scope.map w∉t.tuples) (i : LocalModels t w) : False := by
  have same := (constraint_iff t shaped w i.val).mp i.property
  exact absent (same ▸ List.get_mem _ _)

end NPFormal.HiddenTableCodec
