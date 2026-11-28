import NPFormal.GraphMap.GraphMapRelations
import NPFormal.GraphMap.ActiveTables
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SmallGraphMap
open FiniteDomainTables

private theorem one_index {s : Nat} (small : s≤1) (i j : Fin s) : i=j := by
  have a := i.isLt
  have b := j.isLt
  exact Fin.ext (by omega)

def pin {s : Nat} (small : s≤1) (d : Fin s → Nat) (i : Fin s)
    (x : Σ j : Fin s,Fin (d j)) : Fin (d i) :=
  one_index small x.1 i ▸ x.2

theorem pin_pair {s : Nat} (small : s≤1) (d : Fin s → Nat) (i : Fin s)
    (x : Σ j : Fin s,Fin (d j)) : (⟨i,pin small d i x⟩ : Σ j : Fin s,Fin (d j))=x := by
  obtain ⟨j,a⟩ := x
  have eq := one_index small j i
  subst j
  rfl

def ranks {s : Nat} (small : s≤1) (d : Fin s → Nat) :
    WitnessEquiv ((i : Fin s) → Fin (d i)) (Fin s → Fin (SequentialSlots.size s d)) where
  encode w i := (BlockRanks.blocks s d).encode ⟨i,w i⟩
  decode w i := pin small d i ((BlockRanks.blocks s d).decode (w i))
  decode_encode w := by
    funext i
    rw [(BlockRanks.blocks s d).decode_encode]
    rfl
  encode_decode w := by
    funext i
    rw [pin_pair,(BlockRanks.blocks s d).encode_decode]

def graph (p : Instance) : GraphMapRelations.Pair :=
  ⟨TableIncidence.order p,SequentialSlots.size (TableIncidence.order p) (GraphVertexCodec.capacities p),
    fun _ _ => False,fun _ _ => False⟩

theorem every_map (mode : GraphMapRelations.Mode) (p : Instance) (small : TableIncidence.order p≤1)
    (w : Fin (graph p).sources → Fin (graph p).targets) : GraphMapRelations.Valid mode (graph p) w :=
  ⟨fun _ _ h => h,fun _ a b _ => one_index small a b,fun _ _ _ h => h⟩

def labels (p : Instance) (small : TableIncidence.order p≤1) :
    WitnessEquiv {c : IncidenceWitnesses.Choice p // IncidenceWitnesses.consistent p c}
      ((i : Fin (TableIncidence.order p)) → TableIncidence.labelType p i) where
  encode x := (TableIncidence.layout p).encode x.val
  decode w := ⟨(TableIncidence.layout p).decode w,(TableIncidence.indexed p w).mpr (by
    intro i j ordered _
    have eq := congrArg Fin.val (one_index small i j)
    omega)⟩
  decode_encode x := Subtype.ext ((TableIncidence.layout p).decode_encode x.val)
  encode_decode w := (TableIncidence.layout p).encode_decode w

def typedRanks (p : Instance) :
    WitnessEquiv ((i : Fin (TableIncidence.order p)) → TableIncidence.labelType p i)
      ((i : Fin (TableIncidence.order p)) → Fin (GraphVertexCodec.capacities p i)) where
  encode w i := (GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p i)).encode (w i)
  decode w i := (GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p i)).decode (w i)
  decode_encode w := funext (fun i => (GraphVertexCodec.castTypes
    (GraphVertexCodec.capacities_type p i)).decode_encode (w i))
  encode_decode w := funext (fun i => (GraphVertexCodec.castTypes
    (GraphVertexCodec.capacities_type p i)).encode_decode (w i))

def exact (mode : GraphMapRelations.Mode) (p : Instance) (norm : HiddenTableLayout.Normalized p)
    (small : TableIncidence.order p≤1) :
    WitnessEquiv (Solutions problem p) (Solutions (GraphMapRelations.problem mode) (graph p)) :=
  (IncidenceWitnesses.witnesses p norm).trans ((labels p small).trans ((typedRanks p).trans
    ((ranks small (GraphVertexCodec.capacities p)).trans
      ⟨fun w => ⟨w,every_map mode p small w⟩,Subtype.val,fun _ => rfl,fun _ => Subtype.ext rfl⟩)))

end NPFormal.SmallGraphMap

namespace NPFormal.TypedGraphMap
open FiniteDomainTables

def impossible : GraphMapRelations.Pair :=
  ⟨1,0,fun _ _ => False,fun _ _ => False⟩

def output (p : Instance) : GraphMapRelations.Pair :=
  if CSPCNF.bad p then impossible else
    let core := ActiveTables.output p
    if TableIncidence.order core≤1 then SmallGraphMap.graph core else GraphMapRelations.graph core

def witnesses (mode : GraphMapRelations.Mode) (p : Instance) (norm : HiddenTableLayout.Normalized p)
    (typed : TableLabels.WellTyped p) :
    WitnessEquiv (Solutions problem p) (Solutions (GraphMapRelations.problem mode) (output p)) := by
  unfold output
  split
  · next localFalse =>
    let noSource := CSPCNF.bad_impossible p localFalse
    let noTarget : Solutions (GraphMapRelations.problem mode) impossible → False :=
      fun w => Fin.elim0 (w.val (0 : Fin 1))
    exact ⟨fun u => (noSource u).elim,fun u => (noTarget u).elim,
      fun u => (noSource u).elim,fun u => (noTarget u).elim⟩
  · let core := ActiveTables.output p
    let coreNorm := ActiveTables.normal p norm
    let same := (WitnessEquiv.refl _).restrict _ _ (ActiveTables.accepts p norm typed)
    let result := fun g : GraphMapRelations.Pair =>
      WitnessEquiv (Solutions problem p) (Solutions (GraphMapRelations.problem mode) g)
    change result (if TableIncidence.order core≤1 then SmallGraphMap.graph core else GraphMapRelations.graph core)
    by_cases small : TableIncidence.order core≤1
    · have outputEq : (if TableIncidence.order core≤1 then SmallGraphMap.graph core else
          GraphMapRelations.graph core)=SmallGraphMap.graph core := ite_eq_left small
      exact cast (congrArg result outputEq.symm) (same.trans (SmallGraphMap.exact mode core coreNorm small))
    · have outputEq : (if TableIncidence.order core≤1 then SmallGraphMap.graph core else
          GraphMapRelations.graph core)=GraphMapRelations.graph core := ite_eq_right small
      exact cast (congrArg result outputEq.symm) (same.trans (GraphMapRelations.witnesses mode core coreNorm))

def finite (mode : GraphMapRelations.Mode) :
    ParsimoniousReduction CSPCNF.finiteProblem (GraphMapRelations.problem mode) :=
  ⟨fun p => output p.val.val,fun p => witnesses mode p.val.val p.val.property p.property⟩

end NPFormal.TypedGraphMap
