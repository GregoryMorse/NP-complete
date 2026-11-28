import NPFormal.ExactCover.ExactCoverPorts
import NPFormal.GraphSubset.SatIndependentSet
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TableExactCover
open FiniteDomainTables TableIncidence HiddenTableCodec

def columns (p : Instance) (j : Fin p.tables.length) : Nat := (p.tables.get j).scope.length

abbrev Occurrence (p : Instance) := Σ j : Fin p.tables.length, Fin (columns p j)

abbrev occurrenceIds (p : Instance) := BlockRanks.orderedBlocks p.tables.length (columns p)

def variableOf (p : Instance) (o : Occurrence p) : Fin p.n := (p.tables.get o.1).scope.get o.2

def candidateBit (p : Instance) (o : Occurrence p) (x : CompactGraphMap.Candidate p) : Bool :=
  if h : x.1=variableId p (variableOf p o) then
    (p.domain (variableOf p o)).get (readVariable p _ (h ▸ x.2))==1
  else if h : x.1=tableId p o.1 then
    ((p.tables.get o.1).tuples.get (readTable p _ (h ▸ x.2)))[o.2.val]?==some 1
  else false

def layout (p : Instance) : ExactCoverPorts.Layout where
  rows := (LocalTupleGraph.host p).n
  blocks := order p
  links := SequentialSlots.size p.tables.length (columns p)
  owner := LocalTupleGraph.owner p
  left e := variableId p (variableOf p ((occurrenceIds p).decode e))
  right e := tableId p ((occurrenceIds p).decode e).1
  split _ := Nat.ne_of_lt (left_before_right p _ _) ∘ congrArg Fin.val
  bit e r := candidateBit p ((occurrenceIds p).decode e) ((CompactGraphMap.candidateIds p).decode r)

private theorem bool_equal (a b : Nat) (ha : a∈[0,1]) (hb : b∈[0,1]) :
    (a==1)=(b==1) ↔ a=b := by
  have left : a=0 ∨ a=1 := by simpa using ha
  have right : b=0 ∨ b=1 := by simpa using hb
  rcases left with rfl | rfl <;> rcases right with rfl | rfl <;> decide

theorem occurrence_check (p : ScopedTables.Instance) (well : TableLabels.WellTyped (boolInstance p))
    (f : (i : Fin (order (boolInstance p))) → labelType (boolInstance p) i) (o : Occurrence (boolInstance p)) :
    let q := boolInstance p
    candidateBit q o ⟨variableId q (variableOf q o),f (variableId q (variableOf q o))⟩ =
      candidateBit q o ⟨tableId q o.1,f (tableId q o.1)⟩ ↔
      (((labelCodes q).decode ((TableIncidence.layout q).decode f).1).val (variableOf q o),
        (((TableIncidence.layout q).decode f).2 o.1).val)∈tuplesAt (q.tables.get o.1) o.2 := by
  dsimp only
  let q := boolInstance p
  let v := variableOf q o
  let t := q.tables.get o.1
  let i : Fin t.tuples.length := readTable q o.1 (f (tableId q o.1))
  let a := (q.domain v).get (readVariable q v (f (variableId q v)))
  have different : tableId q o.1≠variableId q v := fun same =>
    (Nat.ne_of_lt (left_before_right q v o.1)) (congrArg Fin.val same.symm)
  rw [show candidateBit q o ⟨variableId q v,f (variableId q v)⟩=(a==1) from by
    simp [candidateBit,v,a]]
  rw [show candidateBit q o ⟨tableId q o.1,f (tableId q o.1)⟩=((t.tuples.get i)[o.2.val]?==some 1) from by
    simp [candidateBit,different,v,i,t]]
  have legal := well t (List.get_mem _ o.1) (t.tuples.get i) (List.get_mem _ i)
  have bound : o.2.val<(t.tuples.get i).length := legal.shape.symm ▸ o.2.isLt
  rw [show (((labelCodes q).decode ((TableIncidence.layout q).decode f).1).val v,
      (((TableIncidence.layout q).decode f).2 o.1).val)∈tuplesAt t o.2 ↔
      (t.tuples.get i)[o.2.val]?=some a from coordinate t o.2 i a]
  simp only [List.getElem?_eq_getElem bound,Option.some.injEq]
  have value (b : Nat) : ((some b : Option Nat)==some 1)=(b==1) := rfl
  rw [value]
  exact (bool_equal a _ (List.get_mem _ _) (legal.member o.2)).trans eq_comm

theorem compatibility (p : ScopedTables.Instance) (well : TableLabels.WellTyped (boolInstance p))
    (f : (i : Fin (order (boolInstance p))) → labelType (boolInstance p) i) :
    let q := boolInstance p
    TypedIncidence.Agrees (needed q) (links q) f ↔
      ExactCoverPorts.agrees (layout q) (LocalTupleGraph.pick q f) := by
  dsimp only
  let q := boolInstance p
  rw [← indexed q f]
  have check (o : Occurrence q) :
      let e := (occurrenceIds q).encode o
      (layout q).bit e ((LocalTupleGraph.pick q f).val ((layout q).left e))=
        (layout q).bit e ((LocalTupleGraph.pick q f).val ((layout q).right e)) ↔
        (((labelCodes q).decode ((TableIncidence.layout q).decode f).1).val (variableOf q o),
          (((TableIncidence.layout q).decode f).2 o.1).val)∈tuplesAt (q.tables.get o.1) o.2 := by
    dsimp only [layout,LocalTupleGraph.pick]
    rw [(occurrenceIds q).decode_encode,(CompactGraphMap.candidateIds q).decode_encode,
      (CompactGraphMap.candidateIds q).decode_encode]
    exact occurrence_check p well f o
  constructor
  · intro ok e
    let o := (occurrenceIds q).decode e
    have proved := (check o).mpr (ok o.1 o.2)
    change (layout q).bit e _=(layout q).bit e _
    have index : (occurrenceIds q).encode o=e := (occurrenceIds q).encode_decode e
    rwa [index] at proved
  · intro ok j c
    exact (check ⟨j,c⟩).mp (ok ((occurrenceIds q).encode ⟨j,c⟩))

def witnesses (p : ScopedTables.Instance) (normal : HiddenTableLayout.Normalized (boolInstance p))
    (two : Bool) (preferred : Fin (layout (boolInstance p)).links → Bool) :
    WitnessEquiv (Solutions ScopedTables.problem p)
      (Solutions IndexedExactCover.problem (ExactCoverPorts.output (layout (boolInstance p)) two preferred)) :=
  let q := boolInstance p
  (((boolWitnesses p).trans (entries q normal)).trans ((LocalTupleGraph.assignments q).restrict _ _
    (compatibility p (TableTyping.boolean p normal)))).trans (ExactCoverPorts.codec (layout q) two preferred)

end NPFormal.TableExactCover

namespace NPFormal.SatExactCover

def dead : IndexedExactCover.Instance := ⟨1,0,fun _ _ => false⟩

theorem deadImpossible (w : Solutions IndexedExactCover.problem dead) : False :=
  (by decide : ¬(0 : Nat)=1) (w.property ⟨0,by decide⟩)

def output (p : CNF) (two : Bool)
    (preferred : Fin (TableExactCover.layout (SatIndependentSet.sourceTables p)).links → Bool) :
    IndexedExactCover.Instance :=
  if ([] : List (Literal p.n))∈LocalTupleClauses.clauses p then dead
  else ExactCoverPorts.output (TableExactCover.layout (SatIndependentSet.sourceTables p)) two preferred

def witnesses (p : CNF) (two : Bool) (preferred : Fin (TableExactCover.layout (SatIndependentSet.sourceTables p)).links → Bool) :
    WitnessEquiv (Solutions satProblem p) (Solutions IndexedExactCover.problem (output p two preferred)) := by
  unfold output
  split
  · next empty =>
    exact ⟨fun w => (SatIndependentSet.impossible p empty w).elim,fun w => (deadImpossible w).elim,
      fun w => (SatIndependentSet.impossible p empty w).elim,fun w => (deadImpossible w).elim⟩
  · exact (LocalTupleClauses.scopes p).trans (TableExactCover.witnesses _ (LocalTupleClauses.normal p) two preferred)

def reduction : ParsimoniousReduction NumericRoutes.threeSatProblem IndexedExactCover.problem where
  map p := output p.val true (fun _ => false)
  witnesses p := witnesses p.val true (fun _ => false)

end NPFormal.SatExactCover
