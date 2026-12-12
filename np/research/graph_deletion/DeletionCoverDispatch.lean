import DeletionTightCNF
import DeletionTableParser
import NPFormal.OrdinaryCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCoverDispatch
open TightCoverBudget DeletionCliqueBudget

structure Encoding (W : Type) where
  table : Bool
  flat : CNF
  narrow : NumericRoutes.threeSatProblem.Instance
  flatWitnesses : WitnessEquiv W (Solutions satProblem flat)
  narrowWitnesses : WitnessEquiv W (Solutions NumericRoutes.threeSatProblem narrow)

theorem flat_count {W : Type} (e : Encoding W) (source : Enumeration W) :
    EncodingBounds.modelCount e.flat.n (PalomarBridge.formula e.flat)=source.values.length :=
  OrdinaryCNF.count_of_equiv e.flat e.flatWitnesses source

theorem narrow_count {W : Type} (e : Encoding W) (source : Enumeration W) :
    EncodingBounds.modelCount e.narrow.val.n (PalomarBridge.formula e.narrow.val)=source.values.length :=
  OrdinaryCNF.count_of_equiv e.narrow.val e.narrowWitnesses source

/-- Choose the same two branches as the checked tight clique path. Keep the
    table's narrow tape verbatim and use unique prefix extensions for block rows. -/
def tight {W : Type} {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q)
    (cl : cliques edges owner)
    (start : WitnessEquiv W (Solutions satProblem (TightCoverCNF.output edges owner))) : Encoding W :=
  match DeletionTableParser.recognize edges owner with
  | some table =>
    ⟨true,DeletionTableParser.output table,DeletionTableParser.narrowed table,
      DeletionTableParser.witnesses table cl start,DeletionTableParser.narrowWitnesses table cl start⟩
  | none =>
    ⟨false,TightCoverCNF.output edges owner,TypedCNF.exactPrefix.map (TightCoverCNF.output edges owner),
      start,DeletionTightCNF.narrowed start⟩

def parsedFan {m q : Nat} (raw : Edges m) (owner : Fin (DeletionFanParser.coreLabels raw).length → Fin q)
    (fits : q≤(DeletionFanParser.coreLabels raw).length) (cl : cliques (DeletionFanParser.base raw) owner)
    (positive : 1≤(DeletionFanParser.coreLabels raw).length-q)
    (ok : DeletionFanParser.checked raw ((DeletionFanParser.coreLabels raw).length-q) (some owner)=true)
    (mode : DeletionFan.Mode) : Encoding (DeletionFanRaw.RawWords raw mode ((DeletionFanParser.coreLabels raw).length-q)) :=
  tight (DeletionFanParser.base raw) owner cl (DeletionTightCNF.parsedFan raw owner fits cl positive ok mode)

def parsedPorts {m q : Nat} (raw : Edges m) (owner : Fin (DeletionPortParser.pairs raw).length → Fin q)
    (fits : q≤(DeletionPortParser.pairs raw).length) (cl : cliques (DeletionPortParser.base raw) owner)
    (positive : 1≤(DeletionPortParser.pairs raw).length-q)
    (ok : DeletionPortParser.checked raw ((DeletionPortParser.pairs raw).length-q) (some owner)=true) :
    Encoding (DeletionPortRaw.RawWords raw ((DeletionPortParser.pairs raw).length-q)) :=
  tight (DeletionPortParser.base raw) owner cl (DeletionTightCNF.parsedPorts raw owner fits cl positive ok)

def certifiedPorts {n m q : Nat} {p : DeletionFan.Fan n} (layout : DeletionAsymmetricPorts.Layout p)
    (raw : Edges m) (vertex : DeletionAsymmetricPorts.Vertex layout → Fin m)
    (arc : DeletionAsymmetricPorts.Arc layout → Fin raw.length) (owner : Fin n → Fin q)
    (fits : q≤n) (cl : cliques p.edges owner) (positive : 1≤n-q)
    (ok : DeletionProductionViews.portCheck layout raw vertex arc (n-q) (some owner)=true) :
    Encoding (DeletionPortRaw.RawWords raw (n-q)) :=
  let cert := DeletionProductionViews.portCertificates layout raw vertex arc _ (some owner) ok
  let guard := ((Bool.and_eq_true _ _).mp ok).2
  tight p.edges owner cl (DeletionTightCNF.ports cert.1
    (DeletionTightCNF.partitionOfCheck _ owner _ positive rfl fits cl guard))

def bidirected {n q : Nat} (arcs : Edges n) (valid : DeletionBidirectedView.checked arcs=true)
    (owner : Fin n → Fin q) (cl : cliques (DeletionBidirectedView.base arcs) owner) (fits : q≤n) :
    Encoding {w // DeletionBidirectedView.Acyclic (fun a b => (a,b)∈arcs) w ∧ (selectedCount w : Int)≤((n-q : Nat) : Int)} :=
  tight (DeletionBidirectedView.base arcs) owner cl (DeletionTightCNF.bidirected arcs valid owner cl fits)

end NPFormal.DeletionCoverDispatch
