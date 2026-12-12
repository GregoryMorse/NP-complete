import TightCoverCNF
import DeletionFanParser
import DeletionPortParser
import DeletionBidirectedView
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionTightCNF
open TightCoverBudget DeletionCliqueBudget

/-- At a positive tight budget, the expensive shortcut or the explicit
    clique test supplies the same guard for the partition selected by the caller. -/
def partitionOfCheck {n q : Nat} (p : DeletionFan.Fan n) (owner : Fin n → Fin q) (budget : Nat)
    (positive : 1≤budget) (exact : budget=n-q) (fits : q≤n) (complete : cliques p.edges owner)
    (checked : DeletionCoverGuard.check p budget (some owner)=true) : DeletionCliqueAdapters.Partition p q := by
  apply DeletionCliqueAdapters.checkedPartition p owner
  apply (DeletionCliqueAdapters.partition_check_iff p owner).mpr
  have both := (Bool.and_eq_true _ _).mp checked
  refine ⟨fits,complete,fun i => of_decide_eq_true (List.all_eq_true.mp both.1 _ (List.mem_finRange i)),?_⟩
  rcases Bool.or_eq_true_iff.mp both.2 with expensive | partition
  · intro i thin _
    have high : budget<p.width i := of_decide_eq_true (List.all_eq_true.mp expensive _ (List.mem_finRange i))
    omega
  · have condition := ((Bool.and_eq_true _ _).mp partition).2
    rcases Bool.or_eq_true_iff.mp condition with low | tight
    · have impossible : budget<n-q := of_decide_eq_true low
      omega
    · have guards := ((Bool.and_eq_true _ _).mp tight).2
      exact fun i => (DeletionCliqueAdapters.edge_check_iff p owner i).mp
        (List.all_eq_true.mp guards _ (List.mem_finRange i))

def fan {n m q : Nat} {p : DeletionFan.Fan n} {raw : Edges m}
    {label : DeletionFan.Vertex p → Fin m} (shape : DeletionFanRaw.Shape p raw label)
    (partition : DeletionCliqueAdapters.Partition p q) (mode : DeletionFan.Mode) :
    WitnessEquiv (DeletionFanRaw.RawWords raw mode (n-q))
      (Solutions satProblem (TightCoverCNF.output p.edges partition.owner)) :=
  (DeletionFanRaw.tightWitnesses shape partition mode).trans
    (TightCoverCNF.witnesses p.edges partition.owner partition.complete partition.fits)

def ports {n m q : Nat} {p : DeletionFan.Fan n} {l : DeletionAsymmetricPorts.Layout p}
    {raw : Edges m} {v : DeletionAsymmetricPorts.Vertex l → Fin m}
    {a : DeletionAsymmetricPorts.Arc l → Fin raw.length}
    (shape : DeletionPortRaw.Shape l raw v a)
    (partition : DeletionCliqueAdapters.Partition (DeletionAsymmetricPorts.costs l) q) :
    WitnessEquiv (DeletionPortRaw.RawWords raw (n-q))
      (Solutions satProblem (TightCoverCNF.output (DeletionAsymmetricPorts.costs l).edges partition.owner)) :=
  (DeletionPortRaw.tightWitnesses shape partition).trans
    (TightCoverCNF.witnesses _ partition.owner partition.complete partition.fits)

def parsedFan {m q : Nat} (raw : Edges m) (owner : Fin (DeletionFanParser.coreLabels raw).length → Fin q)
    (fits : q≤(DeletionFanParser.coreLabels raw).length) (complete : cliques (DeletionFanParser.base raw) owner)
    (positive : 1≤(DeletionFanParser.coreLabels raw).length-q)
    (ok : DeletionFanParser.checked raw ((DeletionFanParser.coreLabels raw).length-q) (some owner)=true)
    (mode : DeletionFan.Mode) :
    WitnessEquiv (DeletionFanRaw.RawWords raw mode ((DeletionFanParser.coreLabels raw).length-q))
      (Solutions satProblem (TightCoverCNF.output (DeletionFanParser.base raw) owner)) :=
  let cert := DeletionFanParser.certificates raw _ (some owner) ok
  let graphCheck := ((Bool.and_eq_true _ _).mp ok).2
  let guard := ((Bool.and_eq_true _ _).mp graphCheck).2
  fan cert.1 (partitionOfCheck _ owner _ positive rfl fits complete guard) mode

def parsedPorts {m q : Nat} (raw : Edges m) (owner : Fin (DeletionPortParser.pairs raw).length → Fin q)
    (fits : q≤(DeletionPortParser.pairs raw).length) (complete : cliques (DeletionPortParser.base raw) owner)
    (positive : 1≤(DeletionPortParser.pairs raw).length-q)
    (ok : DeletionPortParser.checked raw ((DeletionPortParser.pairs raw).length-q) (some owner)=true) :
    WitnessEquiv (DeletionPortRaw.RawWords raw ((DeletionPortParser.pairs raw).length-q))
      (Solutions satProblem (TightCoverCNF.output (DeletionPortParser.base raw) owner)) := by
  let budget := (DeletionPortParser.pairs raw).length-q
  have existsArc := DeletionPortParser.nonempty_of_checked raw budget (some owner) ok
  have acceptance : DeletionPortParser.checkWithArcs raw existsArc budget (some owner)=true := by
    simpa [DeletionPortParser.checked,existsArc] using ok
  let cert := DeletionPortParser.certificates raw budget (some owner) ok
  let graphCheck := ((Bool.and_eq_true _ _).mp acceptance).2
  let guard := ((Bool.and_eq_true _ _).mp graphCheck).2
  exact ports cert.1 (partitionOfCheck _ owner budget positive rfl fits complete
    guard)

def bidirected {n q : Nat} (arcs : Edges n) (valid : DeletionBidirectedView.checked arcs=true)
    (owner : Fin n → Fin q) (complete : cliques (DeletionBidirectedView.base arcs) owner) (fits : q≤n) :
    WitnessEquiv
      {w // DeletionBidirectedView.Acyclic (fun a b => (a,b)∈arcs) w ∧ (selectedCount w : Int)≤((n-q : Nat) : Int)}
      (Solutions satProblem (TightCoverCNF.output (DeletionBidirectedView.base arcs) owner)) := by
  let edges := DeletionBidirectedView.base arcs
  have tight (w : Fin n → Bool) :
      covers edges w ∧ (selectedCount w : Int)≤((n-q : Nat) : Int) ↔ covers edges w ∧ selectedCount w=n-q := by
    apply and_congr_right
    intro cover
    exact ⟨fun h => Nat.le_antisymm (Int.ofNat_le.mp h) (cover_floor edges owner complete w cover),
      fun h => Int.ofNat_le.mpr (Nat.le_of_eq h)⟩
  exact ((DeletionBidirectedView.witnesses arcs valid ((n-q : Nat) : Int)).trans
    ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ tight)).trans
    (TightCoverCNF.witnesses edges owner complete fits)

def narrowed {W : Type} {f : CNF} (reduce : WitnessEquiv W (Solutions satProblem f)) :
    WitnessEquiv W (Solutions NumericRoutes.threeSatProblem (TypedCNF.exactPrefix.map f)) :=
  reduce.trans (TypedCNF.exactPrefix.witnesses f)

end NPFormal.DeletionTightCNF
