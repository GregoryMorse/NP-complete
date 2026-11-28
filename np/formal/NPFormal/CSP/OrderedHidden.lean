import NPFormal.CSP.TableEndpoints
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OrderedHidden
open FiniteDomainTables HiddenTableLayout

/-- Interleave narrow entries and wide replacement blocks using the source
    arity schedule. The terminal case includes all remaining values, so the
    permutation law holds even for arbitrary schedules. -/
def interleave {A : Type} : List Bool → List A → List (List A) → List A
  | [],left,right => left++right.flatten
  | false::shape,a::left,right => a::interleave shape left right
  | true::shape,left,block::right => block++interleave shape left right
  | _::shape,left,right => interleave shape left right

theorem interleave_perm {A : Type} (shape : List Bool) (left : List A) (right : List (List A)) :
    (interleave shape left right).Perm (left++right.flatten) := by
  induction shape generalizing left right with
  | nil => rfl
  | cons mark tail ih =>
    cases mark <;> cases left <;> cases right <;>
      simp only [interleave,List.cons_append,List.flatten_cons,List.nil_append,List.flatten_nil,
        List.append_nil]
    · exact ih [] []
    · exact ih [] (_::_)
    · simpa only [List.flatten_nil,List.append_nil] using (ih _ []).cons _
    · exact (ih _ (_::_)).cons _
    · exact ih [] []
    · exact (List.Perm.refl _).append (ih [] _)
    · simpa only [List.flatten_nil,List.append_nil] using ih (_::_) []
    · exact ((List.Perm.refl _).append (ih (_::_) _)).trans (List.perm_append_comm_assoc _ _ _)

def schedule (p : Instance) : List Bool := p.tables.map fun t => 2<t.scope.length

def ordered (p : Instance) : List (Table (output p).n) :=
  interleave (schedule p) ((small p).map (liftTable p)) ((List.finRange (wide p).length).map (columns p))

theorem ordered_perm (p : Instance) : (ordered p).Perm (output p).tables := by
  simpa only [ordered,output,List.flatMap_def] using
    interleave_perm (schedule p) ((small p).map (liftTable p))
      ((List.finRange (wide p).length).map (columns p))

def sortTable {n : Nat} (t : Table n) : Table n :=
  ⟨t.scope,t.tuples.mergeSort (fun a b => decide (a≤b))⟩

theorem sort_mem {n : Nat} (t : Table n) (row : List Nat) :
    row∈(sortTable t).tuples ↔ row∈t.tuples :=
  (List.mergeSort_perm _ _).mem_iff

def target (p : Instance) : Instance :=
  ⟨(output p).n,(output p).domain,(output p).domain_unique,(ordered p).map sortTable⟩

theorem table_condition (p : Instance) (w : Fin (output p).n → Nat) :
    InTables (target p) w ↔ InTables (output p) w := by
  constructor
  · intro all t found
    have row := all (sortTable t)
      (List.mem_map.mpr ⟨t,(ordered_perm p).mem_iff.mpr found,rfl⟩)
    exact (sort_mem t _).mp row
  · intro all t found
    obtain ⟨original,good,rfl⟩ := List.mem_map.mp found
    exact (sort_mem original _).mpr (all original ((ordered_perm p).mem_iff.mp good))

def canonical (p : Instance) : WitnessEquiv (Solutions problem (output p)) (Solutions problem (target p)) :=
  (WitnessEquiv.refl _).restrict _ _ (fun w => and_congr Iff.rfl (table_condition p w).symm)

theorem normalized (p : Instance) (normal : Normalized p) : Normalized (target p) := by
  intro t found
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp found
  obtain ⟨scopeUnique,rowsUnique,width⟩ :=
    emitted_normalized p normal original ((ordered_perm p).mem_iff.mp member)
  refine ⟨scopeUnique,(List.mergeSort_perm _ _).symm.nodup rowsUnique,?_⟩
  exact fun row seen => width row ((sort_mem original row).mp seen)

theorem binary (p : Instance) : TableEndpoints.Binary (target p) := by
  intro t present
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp present
  exact binary_width p original ((ordered_perm p).mem_iff.mp member)

def reduction : ParsimoniousReduction TableEndpoints.finiteProblem TableEndpoints.binaryProblem where
  map p := ⟨⟨target p.val,normalized p.val p.property⟩,binary p.val⟩
  witnesses p := (HiddenTableLayout.witnesses p.val p.property).trans (canonical p.val)

theorem table_count (p : Instance) : (target p).tables.length=(output p).tables.length := by
  change ((ordered p).map sortTable).length=_
  rw [List.length_map,(ordered_perm p).length_eq]

end NPFormal.OrderedHidden
