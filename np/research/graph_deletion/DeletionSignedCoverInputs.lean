import DeletionSignedCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSignedCoverInputs
open DeletionCycleGraph (Edges)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean)
open DeletionSignedCNF (CliqueView CoverView)
open DeletionBidirectedView (Walk)
open DeletionDirectedInit (ArcPresent)

theorem arc_walk {n : Nat} (raw : Edges n) (w : Fin raw.length → Bool)
    {a b : Fin n} :
    DeletionPortRaw.RawWalk raw w a b ↔ Walk (ArcPresent raw w) (fun _ => false) a b := by
  constructor
  · intro path
    induction path with
    | step i retained => exact .step ⟨i,rfl,retained⟩ rfl rfl
    | append _ _ first last => exact .append first last
  · intro path
    induction path with
    | step link _ _ =>
      obtain ⟨i,ends,retained⟩ := link
      have step := DeletionPortRaw.RawWalk.step (raw:=raw) (mask:=w) i retained
      rw [ends] at step
      exact step
    | append _ _ first last => exact .append first last

theorem arc_hits {n : Nat} (raw : Edges n) (shape : Clean .directedArc raw)
    (w : Fin raw.length → Bool) :
    DeletionCycleCNF.HitsCycles .directedArc raw w ↔ DeletionPortRaw.RawDAG raw w := by
  refine (DeletionDirectedCycleBridge.arc raw shape.loopless w).trans ?_
  exact ⟨fun dag a walk => dag a ((arc_walk raw w).mp walk),
    fun dag a walk => dag a ((arc_walk raw w).mpr walk)⟩

def ports {n m q : Nat} {p : DeletionFan.Fan n} (layout : DeletionAsymmetricPorts.Layout p)
    (raw : Edges m) (shape : Clean .directedArc raw)
    (vertex : DeletionAsymmetricPorts.Vertex layout → Fin m)
    (arc : DeletionAsymmetricPorts.Arc layout → Fin raw.length) (k : Nat)
    (owner : Option (Fin n → Fin q))
    (accepted : DeletionProductionViews.portCheck layout raw vertex arc k owner=true)
    (partition : Option (CliqueView p.edges)) :
    CoverView (Source .directedArc raw k) raw.length k := by
  let cert := DeletionProductionViews.portCertificates layout raw vertex arc k owner accepted
  let labels := DeletionPortRaw.arcEquiv cert.1
  have injective : Function.Injective (fun i => arc (.internal i)) := by
    intro a b same
    change labels.encode (.internal a)=labels.encode (.internal b) at same
    have recovered := congrArg labels.decode same
    rw [labels.decode_encode,labels.decode_encode] at recovered
    exact DeletionAsymmetricPorts.Arc.internal.inj recovered
  let graph : WitnessEquiv (Source .directedArc raw k) (DeletionPortRaw.RawWords raw k) :=
    (WitnessEquiv.refl _).restrict _ _ (fun w => and_comm.trans (and_congr (arc_hits raw shape w) Iff.rfl))
  exact ⟨n,p.edges,fun i => arc (.internal i),injective,
    graph.trans (DeletionProductionViews.portWitnesses layout raw vertex arc k owner accepted),partition⟩

def oddFan {m q : Nat} (raw : Edges m) (shape : Clean .odd raw) (k : Nat)
    (owner : Option (Fin (DeletionFanParser.coreLabels raw).length → Fin q))
    (accepted : DeletionFanParser.checked raw k owner=true)
    (partition : Option (CliqueView (DeletionFanParser.base raw))) :
    CoverView (Source .odd raw k) m k := by
  let cert := DeletionFanParser.certificates raw k owner accepted
  have injective : Function.Injective (DeletionFanParser.coreLabels raw).get := by
    intro a b same
    have labeled : (Sum.inl a : DeletionFan.Vertex _) = Sum.inl b :=
      DeletionFanRaw.labels_injective cert.1 same
    exact Sum.inl.inj labeled
  let graph : WitnessEquiv (Source .odd raw k) (DeletionFanRaw.RawWords raw .oddCycle k) :=
    (WitnessEquiv.refl _).restrict _ _ (fun w => and_comm.trans
      (and_congr (DeletionParityCycleBridge.odd raw shape.loopless w) Iff.rfl))
  exact ⟨_,DeletionFanParser.base raw,(DeletionFanParser.coreLabels raw).get,injective,
    graph.trans (DeletionFanParser.witnesses raw k owner accepted .oddCycle),partition⟩

end NPFormal.DeletionSignedCoverInputs
