import NPFormal.GraphMap.BlockRanks
import NPFormal.GraphMap.TableIncidence
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphVertexCodec
open TypedSpine FiniteDomainTables

def slots {s : Nat} {V W : Fin s → Type} (e : ∀ i,WitnessEquiv (V i) (W i)) :
    WitnessEquiv (Slot s V) (Slot s W) where
  encode
    | .anchor i => .anchor i
    | .value i x => .value i ((e i).encode x)
  decode
    | .anchor i => .anchor i
    | .value i x => .value i ((e i).decode x)
  decode_encode x := by
    cases x with
    | anchor _ => rfl
    | value i data => exact congrArg (Slot.value i) ((e i).decode_encode data)
  encode_decode x := by
    cases x with
    | anchor _ => rfl
    | value i data => exact congrArg (Slot.value i) ((e i).encode_decode data)

def castTypes {A B : Type} (same : A=B) : WitnessEquiv A B := by
  subst B
  exact WitnessEquiv.refl A

def unitFin : WitnessEquiv Unit (Fin 1) where
  encode _ := 0
  decode _ := ()
  decode_encode x := by cases x; rfl
  encode_decode x := by apply Fin.ext; have h := x.isLt; change 0=x.val; omega

def capacities (p : Instance) : Fin (TableIncidence.order p) → Nat :=
  Fin.addCases (fun v => (p.domain v).length) (fun t => (p.tables.get t).tuples.length)

theorem variable_capacity (p : Instance) (v : Fin p.n) :
    capacities p (TableIncidence.variableId p v)=(p.domain v).length :=
  Fin.addCases_left (motive:=fun _ => Nat) v

theorem table_capacity (p : Instance) (t : Fin p.tables.length) :
    capacities p (TableIncidence.tableId p t)=(p.tables.get t).tuples.length :=
  Fin.addCases_right (motive:=fun _ => Nat) t

theorem capacities_type (p : Instance) (i : Fin (TableIncidence.order p)) :
    TableIncidence.labelType p i=Fin (capacities p i) := by
  refine Fin.addCases (motive:=fun j => TableIncidence.labelType p j=Fin (capacities p j)) ?_ ?_ i
  · intro v
    rw [show v.castAdd p.tables.length=TableIncidence.variableId p v from rfl,variable_capacity]
    exact SplitProduct.left_type _ _ v
  · intro t
    rw [show t.natAdd p.n=TableIncidence.tableId p t from rfl,table_capacity]
    exact SplitProduct.right_type _ _ t

def hostSize (p : Instance) : Nat :=
  TableIncidence.order p+3+SequentialSlots.size (TableIncidence.order p) (capacities p)

def host (p : Instance) :
    WitnessEquiv (Slot (TableIncidence.order p) (TableIncidence.labelType p)) (Fin (hostSize p)) :=
  (slots (fun i => castTypes (capacities_type p i))).trans
    (BlockRanks.vertices (TableIncidence.order p) (capacities p))

def patternSize (s : Nat) : Nat := s+3+SequentialSlots.size s (fun _ => 1)

def pattern (s : Nat) : WitnessEquiv (TypedIncidence.Pattern s) (Fin (patternSize s)) :=
  (slots (fun _ => unitFin)).trans (BlockRanks.vertices s (fun _ => 1))

theorem pattern_shape (s : Nat) : patternSize s=2*s+3 := by
  unfold patternSize
  rw [SequentialSlots.size_eq_sum]
  simp only [List.map_const',List.length_finRange,List.sum_replicate_nat,Nat.mul_one]
  omega

theorem host_shape (p : Instance) : hostSize p=TableIncidence.order p+3+
    ((List.finRange p.n).map (fun i => (p.domain i).length)).sum+
    (p.tables.map (fun t => t.tuples.length)).sum := by
  unfold hostSize
  rw [SequentialSlots.size_eq_sum]
  simp only [List.finRange,List.map_ofFn,Function.comp_def,id_eq]
  have separate : List.ofFn (capacities p)=List.ofFn (fun i : Fin p.n => (p.domain i).length)++
      List.ofFn (fun j : Fin p.tables.length => (p.tables.get j).tuples.length) := by
    have left : (fun i : Fin p.n => capacities p (i.castAdd p.tables.length))=
        (fun i : Fin p.n => (p.domain i).length) := funext (variable_capacity p)
    have right : (fun i : Fin p.tables.length => capacities p (i.natAdd p.n))=
        (fun i : Fin p.tables.length => (p.tables.get i).tuples.length) := funext (table_capacity p)
    rw [List.ofFn_add]
    change List.ofFn (fun i : Fin p.n => capacities p (i.castAdd p.tables.length)) ++
      List.ofFn (fun i : Fin p.tables.length => capacities p (i.natAdd p.n))=_
    rw [left,right]
  have read : List.ofFn p.tables.get=p.tables := List.ofFn_getElem
  have tuples : List.ofFn (fun i : Fin p.tables.length => (p.tables.get i).tuples.length)=
      p.tables.map (fun t => t.tuples.length) := by
    change List.ofFn ((fun t : Table p.n => t.tuples.length) ∘ p.tables.get)=_
    rw [← List.map_ofFn,read]
  rw [separate,List.sum_append,tuples]
  omega

end NPFormal.GraphVertexCodec
