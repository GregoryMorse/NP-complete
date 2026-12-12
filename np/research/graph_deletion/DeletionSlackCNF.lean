import DeletionCoverDispatch
import DeletionReachBudget
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSlackCNF
open TightCoverBudget DeletionBudgetAttach
open DeletionReachBudget (Mode)

/-- Cover rows refer to their original deletion slots. A budget network
    still sees all slots, including the ones outside the base graph. -/
def groups {n s : Nat} (edges : Edges n) (core : Fin n → Fin s) : Groups s :=
  edges.map (fun e => [core e.1,core e.2])

theorem hits_iff {n s : Nat} (edges : Edges n) (core : Fin n → Fin s) (w : Fin s → Bool) :
    hits (groups edges core) w ↔ covers edges (w ∘ core) := by
  constructor
  · intro hit e member
    have good := hit _ (List.mem_map.mpr ⟨e,member,rfl⟩)
    simpa [Function.comp_def] using good
  · intro cover row member
    obtain ⟨e,inEdges,rfl⟩ := List.mem_map.mp member
    simpa [Function.comp_def] using cover e inEdges

def budget {s : Nat} (g : Groups s) (k : Nat) (mode : Mode) :
    Σ f : CNF, WitnessEquiv (exposed g k) (Solutions satProblem f) :=
  if active : k<s then
    match mode with
    | .direct => ⟨direct g k,directWitnesses g k⟩
    | .unary => ⟨unary g k,unaryWitnesses g k⟩
    | .binary => ⟨DeletionBinaryBudget.attached g k,DeletionBinaryBudget.attachedWitnesses g k (Nat.le_of_lt active)⟩
  else ⟨direct g k,directWitnesses g k⟩

theorem inactive {s : Nat} (g : Groups s) (k : Nat) (mode : Mode) (full : s≤k) :
    (budget g k mode).1=direct g k := by
  simp [budget,Nat.not_lt_of_ge full]

/-- Reuse an already narrow tape and its witness codec. Split only if some
    clause requires a prefix variable. -/
def narrowLayout {W : Type} (f : CNF) (witnesses : WitnessEquiv W (Solutions satProblem f)) :
    Σ t : NumericRoutes.threeSatProblem.Instance,
      WitnessEquiv W (Solutions NumericRoutes.threeSatProblem t) :=
  if small : f.clauses.all (fun c => decide (c.length≤3))=true then
    ⟨⟨f,fun c member => of_decide_eq_true (List.all_eq_true.mp small c member)⟩,witnesses⟩
  else
    ⟨TypedCNF.exactPrefix.map f,witnesses.trans (TypedCNF.exactPrefix.witnesses f)⟩

/-- The two widths can choose different recipes. Each composition keeps the
    full raw mask and only introduces uniquely determined CNF variables. -/
def compile {W : Type} {n s : Nat} (edges : Edges n) (core : Fin n → Fin s) (k : Nat)
    (view : WitnessEquiv W {w // covers edges (w ∘ core) ∧ selectedCount w≤k})
    (flatMode narrowMode : Mode) : DeletionCoverDispatch.Encoding W :=
  let slots : WitnessEquiv {w // covers edges (w ∘ core) ∧ selectedCount w≤k} (exposed (groups edges core) k) :=
    (WitnessEquiv.refl (Fin s → Bool)).restrict _ _ (fun w => and_comm.trans (and_congr Iff.rfl (hits_iff edges core w).symm))
  let flat := budget (groups edges core) k flatMode
  let narrow := budget (groups edges core) k narrowMode
  let fromRaw := view.trans slots
  let out := narrowLayout narrow.1 (fromRaw.trans narrow.2)
  ⟨false,flat.1,out.1,fromRaw.trans flat.2,out.2⟩

def parsedFan {m q : Nat} (raw : Edges m) (k : Nat)
    (owner : Option (Fin (DeletionFanParser.coreLabels raw).length → Fin q))
    (ok : DeletionFanParser.checked raw k owner=true) (mode : DeletionFan.Mode)
    (flat narrow : Mode) : DeletionCoverDispatch.Encoding (DeletionFanRaw.RawWords raw mode k) :=
  compile (DeletionFanParser.base raw) (DeletionFanParser.coreLabels raw).get k
    (DeletionFanParser.witnesses raw k owner ok mode) flat narrow

def certifiedPorts {n m q : Nat} {p : DeletionFan.Fan n} (layout : DeletionAsymmetricPorts.Layout p)
    (raw : Edges m) (vertex : DeletionAsymmetricPorts.Vertex layout → Fin m)
    (arc : DeletionAsymmetricPorts.Arc layout → Fin raw.length) (k : Nat)
    (owner : Option (Fin n → Fin q))
    (ok : DeletionProductionViews.portCheck layout raw vertex arc k owner=true) (flat narrow : Mode) :
    DeletionCoverDispatch.Encoding (DeletionPortRaw.RawWords raw k) :=
  compile p.edges (fun v => arc (.internal v)) k
    (DeletionProductionViews.portWitnesses layout raw vertex arc k owner ok) flat narrow

def bidirectedView {n : Nat} (arcs : Edges n) (valid : DeletionBidirectedView.checked arcs=true)
    (k : Nat) : WitnessEquiv
      {w // DeletionBidirectedView.Acyclic (fun a b => (a,b)∈arcs) w ∧ (selectedCount w : Int)≤(k : Int)}
      {w // covers (DeletionBidirectedView.base arcs) w ∧ selectedCount w≤k} :=
  (DeletionBidirectedView.witnesses arcs valid (k : Int)).trans
    ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun _ => and_congr Iff.rfl Int.ofNat_le))

def bidirected {n : Nat} (arcs : Edges n) (valid : DeletionBidirectedView.checked arcs=true)
    (k : Nat) (flat narrow : Mode) :
    DeletionCoverDispatch.Encoding
      {w // DeletionBidirectedView.Acyclic (fun a b => (a,b)∈arcs) w ∧ (selectedCount w : Int)≤(k : Int)} :=
  compile (DeletionBidirectedView.base arcs) id k (bidirectedView arcs valid k) flat narrow

end NPFormal.DeletionSlackCNF
