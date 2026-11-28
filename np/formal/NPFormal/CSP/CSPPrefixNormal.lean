import NPFormal.CSP.CSPPrefixTables
import NPFormal.CSP.HiddenTableLayout
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CSPPrefixNormal

private theorem dedup {V : Type} [BEq V] [LawfulBEq V] (xs : List V) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a::rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,dedup (rest.filter fun b => !(b==a))⟩
    intro present
    have conflicting := (List.mem_filter.mp (List.mem_eraseDups.mp present)).2
    simp at conflicting
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem pulled_tuple_injective {V : Type} [BEq V] [LawfulBEq V]
    (scope : List V) (unique : scope.Nodup) :
    Function.Injective (fun w : Fin scope.length → Bool => scope.map (ScopedTables.extend scope w)) := by
  intro a b equal
  funext i
  have projected := congrArg (fun row : List Bool => row[i.val]?) equal
  have index : scope.idxOf (scope.get i)=i.val := unique.idxOf_getElem i.val i.isLt
  change scope.idxOf scope[i.val]=i.val at index
  have w (x : Fin scope.length → Bool) : (scope.map (ScopedTables.extend scope x))[i.val]?=some (x i) := by
    have fits : i.val<(scope.map (ScopedTables.extend scope x)).length := by
      simpa only [List.length_map] using i.isLt
    rw [List.getElem?_eq_getElem fits,List.getElem_map]
    simp only [ScopedTables.extend,index,dite_eq_left i.isLt]
  rw [w a,w b] at projected
  exact Option.some.inj projected

theorem tabulation_unique {V : Type} [BEq V] [LawfulBEq V]
    (scope : List V) (unique : scope.Nodup) (p : (V → Bool) → Bool) :
    (ScopedTables.tabulate scope p).rows.Nodup := by
  have source := ((CanonicalColumns.columns scope.length).nodup.filter
    (fun w => p (ScopedTables.extend scope w)))
  apply (ScopedTables.tabulated_rows scope p).symm.nodup
  exact source.map _ (fun a b ne equal => ne (pulled_tuple_injective scope unique equal))

theorem tabulation_shape {V : Type} [BEq V]
    (scope : List V) (p : (V → Bool) → Bool) (row : List Bool)
    (present : row∈(ScopedTables.tabulate scope p).rows) : row.length=scope.length := by
  have raw := (ScopedTables.tabulated_rows scope p).mem_iff.mp present
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp raw
  exact List.length_map _

theorem table_normalized (f : CNF) (entry : CSPPrefix.Constraint)
    (bounded : CSPPrefix.Below (CSPPrefix.output f).1 entry) :
    let t := FiniteDomainTables.boolTable (CSPPrefixTables.table (CSPPrefix.output f).1 entry bounded)
    t.scope.Nodup ∧ t.tuples.Nodup ∧ ∀ row∈t.tuples,row.length=t.scope.length := by
  let n := (CSPPrefix.output f).1
  let scope := CSPPrefixTables.checkedScope n entry bounded
  let test := fun w : Fin n → Bool => CSPPrefix.valid (PalomarBridge.extend w) entry
  let t := ScopedTables.tabulate scope test
  have unique : scope.Nodup := dedup _
  change scope.Nodup ∧ (t.rows.map (List.map FiniteDomainTables.boolCode)).Nodup ∧
    ∀ row∈t.rows.map (List.map FiniteDomainTables.boolCode),row.length=scope.length
  refine ⟨unique,(tabulation_unique scope unique test).map _
    (fun _ _ ne eq => ne (FiniteDomainTables.bool_row_injective eq)),?_⟩
  intro row present
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp present
  rw [List.length_map]
  exact tabulation_shape scope test original member

theorem output_normalized (f : CNF) : HiddenTableLayout.Normalized (CSPPrefixTables.actual.map f) := by
  intro t present
  change t∈(CSPPrefixTables.tables f).map FiniteDomainTables.boolTable at present
  obtain ⟨entry,member,rfl⟩ := List.mem_map.mp present
  obtain ⟨rule,_,rfl⟩ := List.mem_pmap.mp member
  exact table_normalized f rule _

def typedPrefix : ParsimoniousReduction satProblem HiddenTableLayout.sourceProblem where
  map f := ⟨CSPPrefixTables.actual.map f,output_normalized f⟩
  witnesses f := CSPPrefixTables.actual.witnesses f

def toBinary : ParsimoniousReduction satProblem FiniteDomainTables.problem :=
  typedPrefix.trans HiddenTableLayout.reduction

end NPFormal.CSPPrefixNormal
