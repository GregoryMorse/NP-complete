import NPFormal.GraphSubset.LocalTupleClauses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.LocalTupleClauses

def rawScope {n : Nat} (row : List (Literal n)) : List (Fin n) := row.map Literal.index

theorem scope_length {n : Nat} (row : List (Literal n)) : (rawScope row).length=row.length := List.length_map _

theorem scope_eq {n : Nat} (row : List (Literal n)) (distinct : (rawScope row).Nodup) :
    ScopedTables.clauseScope (row.map ScopedTables.signed)=rawScope row := by
  unfold ScopedTables.clauseScope
  rw [List.map_map]
  exact stable_dedup (rawScope row) distinct

def rejects {n : Nat} (row : List (Literal n)) (w : Fin (rawScope row).length → Bool) : Bool :=
  !ScopedTables.clauseTest (row.map ScopedTables.signed) (ScopedTables.extend (rawScope row) w)

def failing {n : Nat} (row : List (Literal n)) (i : Fin (rawScope row).length) : Bool :=
  !((row.get (Fin.cast (scope_length row) i)).positive)

theorem extend_at {n : Nat} (row : List (Literal n)) (distinct : (rawScope row).Nodup)
    (w : Fin (rawScope row).length → Bool) (i : Fin (rawScope row).length) :
    ScopedTables.extend (rawScope row) w (row.get (Fin.cast (scope_length row) i)).index=w i := by
  have id : (row.get (Fin.cast (scope_length row) i)).index=(rawScope row).get i := by
    have fit : i.val<row.length := by simpa only [scope_length] using i.isLt
    have fitMap : i.val<(row.map Literal.index).length := i.isLt
    change (row[i.val]'fit).index=(row.map Literal.index)[i.val]'fitMap
    rw [List.getElem_map]
  rw [id]
  have foundIndex := distinct.idxOf_getElem i.val i.isLt
  unfold ScopedTables.extend
  change (rawScope row).idxOf ((rawScope row).get i)=i.val at foundIndex
  simp only [foundIndex,dite_eq_left i.isLt]

theorem fails_once {n : Nat} (row : List (Literal n)) (distinct : (rawScope row).Nodup)
    (w : Fin (rawScope row).length → Bool) : rejects row w=true ↔ w=failing row := by
  have eval (i : Fin (rawScope row).length) :
      (row.get (Fin.cast (scope_length row) i)).eval (ScopedTables.extend (rawScope row) w)=false ↔
      w i=failing row i := by
    unfold Literal.eval failing
    rw [extend_at row distinct w i]
    cases (row.get (Fin.cast (scope_length row) i)).positive <;> cases w i <;> decide
  simp only [rejects,Bool.not_eq_true',ScopedTables.clauseTest,List.any_map,Function.comp_def,
    ScopedTables.signed_eval,List.any_eq_false]
  constructor
  · intro no
    funext i
    exact (eval i).mp (Bool.eq_false_iff.mpr (no _ (List.get_mem _ _)))
  · intro determined l present
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp present
    exact Bool.eq_false_iff.mp ((eval (Fin.cast (scope_length row).symm i)).mpr (congrFun determined _))

theorem row_count {n : Nat} (row : List (Literal n)) (distinct : (rawScope row).Nodup) :
    (ScopedTables.clauseTable (row.map ScopedTables.signed)).rows.length=2^row.length-1 := by
  let s := rawScope row
  let test := ScopedTables.clauseTest (row.map ScopedTables.signed)
  let words := CanonicalColumns.columns s.length
  let bad := words.values.filter (rejects row)
  have included : failing row∈bad := List.mem_filter.mpr ⟨words.complete _,(fails_once row distinct _).mpr rfl⟩
  have fits : bad ⊆ [failing row] := by
    intro w seen
    exact List.mem_singleton.mpr ((fails_once row distinct w).mp (List.mem_filter.mp seen).2)
  have atLeast := (by simp : ([failing row] : List (Fin s.length → Bool)).Nodup).length_le_of_subset
    (l₂:=bad) (fun w seen => (List.mem_singleton.mp seen).symm ▸ included)
  have noDup : bad.Nodup := words.nodup.filter _
  have atMost := noDup.length_le_of_subset fits
  have exactly : bad.length=1 := by simpa using Nat.le_antisymm atMost atLeast
  have measure := CanonicalColumns.filter_partition_length (fun w => test (ScopedTables.extend s w)) words.values
  change (words.values.filter (fun w => test (ScopedTables.extend s w))).length+bad.length=words.values.length at measure
  have total : words.values.length=2^row.length :=
    (CanonicalColumns.columns_length _).trans (congrArg (fun x : Nat => 2^x) (scope_length row))
  rw [exactly,total] at measure
  change (ScopedTables.tabulate (ScopedTables.clauseScope (row.map ScopedTables.signed)) test).rows.length=_
  rw [scope_eq row distinct]
  have len := (ScopedTables.tabulated_rows s test).length_eq.trans (List.length_map _)
  rw [len]
  have solved := congrArg (fun n : Nat => n-1) measure
  rwa [Nat.add_sub_cancel] at solved

theorem shape (p : CNF) :
    ((FiniteDomainTables.boolInstance (scopedTables p)).tables.map (fun t => (t.scope.length,t.tuples.length)))=
      (clauses p).map (fun row => (row.length,2^row.length-1)) := by
  unfold FiniteDomainTables.boolInstance scopedTables ScopedTables.output output
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro c present
  have uniq : (rawScope c).Nodup := unique_variables p c present
  apply Prod.ext
  · change (ScopedTables.clauseScope (c.map ScopedTables.signed)).length=c.length
    rw [scope_eq c uniq,scope_length]
  · change ((ScopedTables.clauseTable (c.map ScopedTables.signed)).rows.map
      (List.map FiniteDomainTables.boolCode)).length=2^c.length-1
    rw [List.length_map,row_count c uniq]

end NPFormal.LocalTupleClauses
