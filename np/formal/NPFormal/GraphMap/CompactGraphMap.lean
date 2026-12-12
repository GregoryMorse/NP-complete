import NPFormal.GraphMap.PermutationRanks
import NPFormal.GraphMap.SmallGraphMap
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompactGraphMap
open FiniteDomainTables TableIncidence CompactMapWitnesses

abbrev Candidate (p : Instance) := Σ i : Fin (order p),labelType p i
abbrev targetSize (p : Instance) := SequentialSlots.size (order p) (GraphVertexCodec.capacities p)

def candidateTypes (p : Instance) :
    WitnessEquiv (Candidate p) (Σ i : Fin (order p),Fin (GraphVertexCodec.capacities p i)) where
  encode w := ⟨w.1,(GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p w.1)).encode w.2⟩
  decode w := ⟨w.1,(GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p w.1)).decode w.2⟩
  decode_encode w := by
    exact congrArg (fun z => (⟨w.1,z⟩ : Candidate p))
      ((GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p w.1)).decode_encode w.2)
  encode_decode w := by
    exact congrArg (fun z => (⟨w.1,z⟩ : Σ i : Fin (order p),Fin (GraphVertexCodec.capacities p i)))
      ((GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p w.1)).encode_decode w.2)

def candidateIds (p : Instance) : WitnessEquiv (Candidate p) (Fin (targetSize p)) :=
  (candidateTypes p).trans (BlockRanks.orderedBlocks (order p) (GraphVertexCodec.capacities p))

def graph (p : Instance) : GraphMapRelations.Pair :=
  ⟨order p,targetSize p,(·≠·),fun a b =>
    Compatible (needed p) (links p) ((candidateIds p).decode a) ((candidateIds p).decode b)⟩

def images (p : Instance) : WitnessEquiv (Fin (order p) → Candidate p)
    (Fin (graph p).sources → Fin (graph p).targets) :=
  GraphMapRelations.mapCodec (WitnessEquiv.refl (Fin (order p))) (candidateIds p)

theorem no_loop (p : Instance) (a : Candidate p) : ¬Compatible (needed p) (links p) a a := by
  intro h
  rcases h with h|h <;> exact (Nat.lt_irrefl _) h.1

theorem image_relation (p : Instance) (f : Fin (order p) → Candidate p)
    (a b : Fin (order p)) :
    (graph p).host ((images p).encode f a) ((images p).encode f b) ↔
      Compatible (needed p) (links p) (f a) (f b) := by
  let e := candidateIds p
  change Compatible (needed p) (links p) (e.decode (e.encode (f a))) (e.decode (e.encode (f b))) ↔ _
  rw [e.decode_encode,e.decode_encode]

theorem valid (mode : GraphMapRelations.Mode) (p : Instance) (f : Fin (order p) → Candidate p) :
    Clique (needed p) (links p) f ↔ GraphMapRelations.Valid mode (graph p) ((images p).encode f) := by
  constructor
  · intro clique
    refine ⟨?_,?_,?_⟩
    · intro a b different
      exact (image_relation p f a b).mpr (clique a b different)
    · intro _ a b same
      by_cases sameSource : a=b
      · exact sameSource
      · have edge := (image_relation p f a b).mpr (clique a b sameSource)
        have bad := (image_relation p f a a).mp (by simpa only [same] using edge)
        exact False.elim (no_loop p (f a) bad)
    · intro _ a b edge same
      subst b
      exact no_loop p (f a) ((image_relation p f a a).mp edge)
  · intro target a b different
    exact (image_relation p f a b).mp (target.1 a b different)

def liveWitnesses (mode : GraphMapRelations.Mode) (p : Instance) (normal : HiddenTableLayout.Normalized p) :
    WitnessEquiv (Solutions FiniteDomainTables.problem p × Fin (PermutationRanks.factorial (order p)))
      (Solutions (GraphMapRelations.problem mode) (graph p)) :=
  (((entries p normal).product (PermutationRanks.rank (order p)).symm).trans
    (tagged (needed p) (links p))).trans
      ((images p).restrict _ _ (valid mode p))

structure Result (mode : GraphMapRelations.Mode) (p : Instance) where
  target : GraphMapRelations.Pair
  factor : Nat
  positive : 0<factor
  witness : WitnessEquiv (Solutions (GraphMapRelations.problem mode) target)
    (Solutions FiniteDomainTables.problem p × Fin factor)

def compile (mode : GraphMapRelations.Mode) (p : Instance) (normal : HiddenTableLayout.Normalized p)
    (typed : TableLabels.WellTyped p) : Result mode p :=
  if bad : CSPCNF.bad p=true then
    let noTarget : Solutions (GraphMapRelations.problem mode) TypedGraphMap.impossible → False :=
      fun w => Fin.elim0 (w.val (0 : Fin 1))
    let noSource := CSPCNF.bad_impossible p bad
    ⟨TypedGraphMap.impossible,1,Nat.one_pos,
      ⟨fun w => (noTarget w).elim,fun w => (noSource w.1).elim,
        fun w => (noTarget w).elim,fun w => (noSource w.1).elim⟩⟩
  else
    let core := ActiveTables.output p
    let same := (WitnessEquiv.refl _).restrict _ _ (ActiveTables.accepts p normal typed)
    ⟨graph core,PermutationRanks.factorial (order core),PermutationRanks.positive (order core),
      (liveWitnesses mode core (ActiveTables.normal p normal)).symm.trans
        (same.symm.product (WitnessEquiv.refl _))⟩

def finite (mode : GraphMapRelations.Mode) :
    UniformReduction CSPCNF.finiteProblem (GraphMapRelations.problem mode) where
  map p := (compile mode p.val.val p.val.property p.property).target
  factor p := (compile mode p.val.val p.val.property p.property).factor
  positive p := (compile mode p.val.val p.val.property p.property).positive
  witnesses p := (compile mode p.val.val p.val.property p.property).witness

theorem factor (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance) :
    (finite mode).factor p=if CSPCNF.bad p.val.val then 1
      else PermutationRanks.factorial (order (ActiveTables.output p.val.val)) := by
  change (compile mode p.val.val p.val.property p.property).factor=_
  unfold compile
  split <;> simp_all

end NPFormal.CompactGraphMap
