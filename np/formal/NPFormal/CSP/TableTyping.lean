import NPFormal.CSP.CSPCNF
import NPFormal.CSP.OrderedHidden
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TableTyping
open FiniteDomainTables TableLabels HiddenTableLayout

theorem boolean (p : ScopedTables.Instance) (normal : Normalized (boolInstance p)) :
    WellTyped (boolInstance p) := by
  intro t included row present
  have shape := (normal t included).2.2 row present
  refine ⟨shape,?_⟩
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp included
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp present
  intro j
  have fit : j.val<bits.length := by
    change (bits.map boolCode).length=old.scope.length at shape
    rw [List.length_map] at shape
    exact shape.symm ▸ j.isLt
  have width : j.val<(bits.map boolCode).length := by
    rw [List.length_map]
    exact fit
  change (bits.map boolCode)[j.val]'width ∈ [0,1]
  rw [List.getElem_map]
  cases bits[j.val] <;> decide

theorem prefix_typed (f : CNF) : WellTyped (TableEndpoints.satToCSP.map f).val :=
  boolean (CSPPrefixTables.boolean f) (CSPPrefixNormal.output_normalized f)

private theorem lifted_legal (p : Instance) (t : Table p.n) (row : List Nat)
    (source : Legal p t row) : Legal (output p) (liftTable p t) row := by
  have shape : row.length=(liftTable p t).scope.length := by
    change row.length=(t.scope.map (retainedId p)).length
    rw [List.length_map]
    exact source.shape
  refine ⟨shape,?_⟩
  intro j
  have inScope : j.val<t.scope.length := by
    have fit : j.val<(t.scope.map (retainedId p)).length := j.isLt
    simpa only [List.length_map] using fit
  let i : Fin t.scope.length := ⟨j.val,inScope⟩
  have atPort : (liftTable p t).scope.get j=retainedId p (t.scope.get i) := by
    have fit : j.val<(t.scope.map (retainedId p)).length := j.isLt
    change (t.scope.map (retainedId p))[j.val]'fit = retainedId p t.scope[i.val]
    rw [List.getElem_map]
  have result : row[i.val]'(source.shape.symm ▸ i.isLt) ∈ p.domain (t.scope.get i) :=
    source.member i
  change row[j.val]'(shape.symm ▸ j.isLt) ∈ domain p ((liftTable p t).scope.get j)
  rw [atPort,retained_domain]
  exact result

private theorem column_legal (p : Instance) (typed : WellTyped p) (i : Hidden p)
    (j : Fin (wideTable p i).scope.length) (row : List Nat)
    (present : row∈(columnTable p i j).tuples) : Legal (output p) (columnTable p i j) row := by
  let t := wideTable p i
  obtain ⟨⟨label,k⟩,member,rfl⟩ := List.mem_map.mp present
  obtain ⟨selected,_,relation⟩ := List.mem_filterMap.mp member
  let old := t.tuples.get selected
  have legal : Legal p t old := typed _ (original p i) _ (List.get_mem _ selected)
  have width : j.val<old.length := legal.shape.symm ▸ j.isLt
  have atValue : (some (old[j.val]'width,selected.val) : Option (Nat × Nat))=some (label,k) := by
    change (old[j.val]?).map (fun value => (value,selected.val))=some (label,k) at relation
    simpa only [List.getElem?_eq_getElem width,Option.map_some] using relation
  have values := Prod.mk.inj (Option.some.inj atValue)
  refine ⟨rfl,?_⟩
  intro column
  change Fin 2 at column
  have raw : column.val=0 ∨ column.val=1 := by have bound := column.isLt; omega
  have which : column=(0:Fin 2) ∨ column=(1:Fin 2) :=
    raw.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases which with rfl|rfl
  · change label∈domain p (retainedId p (t.scope.get j))
    rw [retained_domain]
    exact values.1 ▸ legal.member j
  · change k∈domain p (hiddenId p i)
    rw [hidden_domain]
    exact List.mem_range.mpr (values.2 ▸ selected.isLt)

theorem hidden (p : Instance) (typed : WellTyped p) : WellTyped (output p) := by
  intro t present row member
  rcases List.mem_append.mp present with keep|new
  · obtain ⟨original,selected,rfl⟩ := List.mem_map.mp keep
    exact lifted_legal p original row (typed _ (List.mem_filter.mp selected).1 _ member)
  · obtain ⟨i,_,selected⟩ := List.mem_flatMap.mp new
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp selected
    exact column_legal p typed i j row member

theorem ordered (p : Instance) (typed : WellTyped p) : WellTyped (OrderedHidden.target p) := by
  intro t included row present
  obtain ⟨old,found,rfl⟩ := List.mem_map.mp included
  have oldSource := (OrderedHidden.ordered_perm p).mem_iff.mp found
  have good := hidden p typed old oldSource row ((OrderedHidden.sort_mem old row).mp present)
  exact ⟨good.shape,good.member⟩

def satToCSP : ParsimoniousReduction satProblem CSPCNF.finiteProblem where
  map f := ⟨TableEndpoints.satToCSP.map f,prefix_typed f⟩
  witnesses f := TableEndpoints.satToCSP.witnesses f

def threeToCSP : ParsimoniousReduction NumericRoutes.threeSatProblem CSPCNF.finiteProblem :=
  TypedCNF.inclusion.trans satToCSP

def toBinary : ParsimoniousReduction CSPCNF.finiteProblem CSPCNF.binaryProblem where
  map p := ⟨OrderedHidden.reduction.map p.val,ordered p.val.val p.property⟩
  witnesses p := OrderedHidden.reduction.witnesses p.val

def toFinite : ParsimoniousReduction CSPCNF.binaryProblem CSPCNF.finiteProblem where
  map p := ⟨p.val.val,p.property⟩
  witnesses p := WitnessEquiv.refl (Solutions CSPCNF.binaryProblem p)

end NPFormal.TableTyping
