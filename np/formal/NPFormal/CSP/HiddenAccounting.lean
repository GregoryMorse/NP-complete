import NPFormal.CSP.TableEndpoints
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.HiddenAccounting
open FiniteDomainTables HiddenTableLayout

def tableShape {n : Nat} (t : Table n) : List Nat × Nat :=
  (t.scope.map Fin.val,t.tuples.length)

def wideShape {n : Nat} (t : Table n) (hidden : Nat) : List (List Nat × Nat) :=
  t.scope.map (fun v => ([v.val,hidden],t.tuples.length))

theorem literal_ids (p : Instance) (t : Table p.n) :
    tableShape (liftTable p t)=tableShape t := by
  simp [tableShape,liftTable,List.map_map,Function.comp_def,retainedId]

theorem column_shape (p : Instance) (normal : Normalized p) (i : Hidden p)
    (j : Fin (wideTable p i).scope.length) :
    tableShape (columnTable p i j)=
      ([((wideTable p i).scope.get j).val,p.n+i.val],(wideTable p i).tuples.length) := by
  have first : (columnTable p i j).scope.map Fin.val=
      [((wideTable p i).scope.get j).val,p.n+i.val] := rfl
  exact Prod.ext first (column_tuple_count p normal i j)

theorem wide_literal_ids (p : Instance) (normal : Normalized p) (i : Hidden p) :
    (columns p i).map tableShape=wideShape (wideTable p i) (p.n+i.val) := by
  have source : List.ofFn (wideTable p i).scope.get=(wideTable p i).scope := List.ofFn_getElem
  calc
    _ = (List.ofFn (wideTable p i).scope.get).map
        (fun v => ([v.val,p.n+i.val],(wideTable p i).tuples.length)) := by
        simp only [columns,List.map_map,List.finRange,List.map_ofFn,Function.comp_def]
        exact congrArg List.ofFn (funext (column_shape p normal i))
    _ = _ := by rw [source]; rfl

theorem table_shapes (p : Instance) (normal : Normalized p) :
    (output p).tables.map tableShape=(small p).map tableShape ++
      (List.finRange (wide p).length).flatMap (fun i => wideShape (wideTable p i) (p.n+i.val)) := by
  simp only [output,List.map_append,List.map_map,Function.comp_def,literal_ids,List.map_flatMap]
  exact congrArg ((small p).map tableShape ++ ·)
    (congrArg (List.flatMap · (List.finRange (wide p).length)) (funext (wide_literal_ids p normal)))

theorem domain_lists (p : Instance) :
    List.ofFn (output p).domain=List.ofFn p.domain ++
      (wide p).map (fun t => List.range t.tuples.length) := by
  rw [show List.ofFn (output p).domain=List.ofFn (domain p) from rfl,List.ofFn_add]
  have first : List.ofFn (fun i => domain p (i.castAdd (wide p).length))=List.ofFn p.domain :=
    congrArg List.ofFn (funext (retained_domain p))
  have second : List.ofFn (fun i => domain p (i.natAdd p.n))=
      (List.ofFn (wide p).get).map (fun t => List.range t.tuples.length) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (hidden_domain p))
  change List.ofFn (fun i => domain p (i.castAdd (wide p).length)) ++
    List.ofFn (fun i => domain p (i.natAdd p.n)) =
      List.ofFn p.domain ++ (wide p).map (fun t => List.range t.tuples.length)
  have source : List.ofFn (wide p).get=wide p := List.ofFn_getElem
  rw [first,second,source]

def valueBits (d : List Nat) : Nat := BinaryWidths.width (d.foldr Nat.max 0)

def payload (domains : List (List Nat)) (tables : List (List Nat × Nat)) : Nat × Nat :=
  let width := BinaryWidths.width (domains.length-1)
  let bits := domains.map valueBits
  let domain := ((domains.zip bits).map (fun d => d.1.length*d.2)).sum
  let table := (tables.map (fun t =>
    t.1.length*width+t.2*(t.1.map (fun i => (bits[i]?).getD 0)).sum)).sum
  (domain,table)

theorem output_payload (p : Instance) (normal : Normalized p) :
    payload (List.ofFn (output p).domain) ((output p).tables.map tableShape) =
      payload (List.ofFn p.domain ++ (wide p).map (fun t => List.range t.tuples.length))
        ((small p).map tableShape ++
          (List.finRange (wide p).length).flatMap (fun i => wideShape (wideTable p i) (p.n+i.val))) := by
  rw [domain_lists,table_shapes p normal]

end NPFormal.HiddenAccounting
