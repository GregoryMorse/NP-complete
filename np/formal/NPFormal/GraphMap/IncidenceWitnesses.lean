import NPFormal.CSP.HiddenTableLayout
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.IncidenceWitnesses
open FiniteDomainTables HiddenTableCodec

abbrev VariableChoice (p : Instance) := (i : Fin p.n) → Fin (p.domain i).length
abbrev TableChoice (p : Instance) := (j : Fin p.tables.length) → Fin (p.tables.get j).tuples.length
abbrev Choice (p : Instance) := VariableChoice p × TableChoice p

def consistent (p : Instance) (choices : Choice p) : Prop :=
  ∀ j : Fin p.tables.length, ∀ column : Fin (p.tables.get j).scope.length,
    let label := (labelCodes p).decode choices.1
    (label.val ((p.tables.get j).scope.get column),(choices.2 j).val) ∈ tuplesAt (p.tables.get j) column

theorem present (p : Instance) (well : HiddenTableLayout.Normalized p) (choices : Choice p)
    (ok : consistent p choices) : InTables p ((labelCodes p).decode choices.1).val := by
  intro t included
  obtain ⟨j,found⟩ := List.mem_iff_get.mp included
  subst t
  let table := p.tables.get j
  have tablePresent := List.get_mem p.tables j
  have same := (constraint_iff table (well table tablePresent).2.2 _ (choices.2 j)).mp (ok j)
  exact same ▸ List.get_mem _ _

def chosenIndex (p : Instance) (w : Solutions problem p) (j : Fin p.tables.length) :
    Fin (p.tables.get j).tuples.length :=
  let t := p.tables.get j
  ⟨t.tuples.idxOf (t.scope.map w.val),
    List.idxOf_lt_length_of_mem (w.property.2 t (List.get_mem _ _))⟩

def encode (p : Instance) (well : HiddenTableLayout.Normalized p) (w : Solutions problem p) :
    {c : Choice p // consistent p c} := by
  let labels := (labelCodes p).encode ⟨w.val,w.property.1⟩
  refine ⟨(labels,chosenIndex p w),?_⟩
  intro j column
  change (((labelCodes p).decode labels).val ((p.tables.get j).scope.get column),
    (chosenIndex p w j).val)∈tuplesAt (p.tables.get j) column
  rw [show (labelCodes p).decode labels=⟨w.val,w.property.1⟩ from (labelCodes p).decode_encode _]
  exact (constraint_iff _ (well _ (List.get_mem _ _)).2.2 w.val (chosenIndex p w j)).mpr
    (List.getElem_idxOf (chosenIndex p w j).isLt) column

def decode (p : Instance) (well : HiddenTableLayout.Normalized p) (w : {c : Choice p // consistent p c}) :
    Solutions problem p :=
  let labels := (labelCodes p).decode w.val.1
  ⟨labels.val,labels.property,present p well w.val w.property⟩

theorem decode_encode (p : Instance) (well : HiddenTableLayout.Normalized p) (w : Solutions problem p) :
    decode p well (encode p well w)=w := by
  apply Subtype.ext
  change ((labelCodes p).decode ((labelCodes p).encode ⟨w.val,w.property.1⟩)).val=w.val
  rw [(labelCodes p).decode_encode]

theorem encode_decode (p : Instance) (well : HiddenTableLayout.Normalized p)
    (w : {c : Choice p // consistent p c}) : encode p well (decode p well w)=w := by
  apply Subtype.ext
  apply Prod.ext
  · change (labelCodes p).encode ((labelCodes p).decode w.val.1)=w.val.1
    exact (labelCodes p).encode_decode _
  · funext j
    let t := p.tables.get j
    have good := well t (List.get_mem _ j)
    have same := (constraint_iff t good.2.2 ((labelCodes p).decode w.val.1).val
      (w.val.2 j)).mp (w.property j)
    apply Fin.ext
    change t.tuples.idxOf (t.scope.map ((labelCodes p).decode w.val.1).val)=(w.val.2 j).val
    rw [← same]
    exact good.2.1.idxOf_getElem _ (w.val.2 j).isLt

def witnesses (p : Instance) (well : HiddenTableLayout.Normalized p) :
    WitnessEquiv (Solutions problem p) {c : Choice p // consistent p c} :=
  ⟨encode p well,decode p well,decode_encode p well,encode_decode p well⟩

end NPFormal.IncidenceWitnesses
