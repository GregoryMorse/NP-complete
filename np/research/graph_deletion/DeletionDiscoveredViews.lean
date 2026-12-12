import DeletionGreedyCliques
import DeletionSignedForestInput
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionDiscoveredViews
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean)
open DeletionFallbackSelector (BudgetRequest GraphRequest)
open DeletionSignedCNF (CliqueView CoverView Selection SignedSource)

def cliqueView {n : Nat} (edges : Edges n) : CliqueView edges :=
  let rows := DeletionGreedyCliques.partition edges
  let label := fun v : Fin n =>
    (DeletionGreedyCliques.locate v rows (DeletionGreedyCliques.vertex_present edges v)).val
  ⟨rows.length, label, DeletionGreedyCliques.partition_fits edges,
    DeletionGreedyCliques.owner_cliques edges⟩

theorem checked_first_fit {n : Nat} (edges : Edges n) :
    DeletionSignedCNF.checkedPartition edges (cliqueView edges).owner = some (cliqueView edges) := by
  have fits := (cliqueView edges).fits
  have law := (DeletionSignedCNF.clique_check_iff edges (cliqueView edges).owner).mpr
    (cliqueView edges).complete
  simp only [DeletionSignedCNF.checkedPartition, dite_eq_left fits, dite_eq_left law] <;> rfl

def reciprocal {n : Nat} (edges : Edges n) (shape : Clean .directedVertex edges) (k : Nat) :
    Option (CoverView (Source .directedVertex edges k) n k) :=
  if checked : DeletionBidirectedView.checked edges = true then
    let blocks := cliqueView (DeletionBidirectedView.base edges)
    some (DeletionSignedCNF.bidirected edges shape checked k (some blocks))
  else none

def forestFan {n : Nat} (edges : Edges n) (shape : Clean .forest edges) (k : Nat) :
    Option (CoverView (Source .forest edges k) n k) :=
  let blocks := cliqueView (DeletionFanParser.base edges)
  let owner := some blocks.owner
  if checked : DeletionFanParser.checked edges k owner = true then
    some (DeletionSignedForestInput.forestFan edges shape k owner checked (some blocks))
  else none

def oddFan {n : Nat} (edges : Edges n) (shape : Clean .odd edges) (k : Nat) :
    Option (CoverView (Source .odd edges k) n k) :=
  let blocks := cliqueView (DeletionFanParser.base edges)
  let owner := some blocks.owner
  if checked : DeletionFanParser.checked edges k owner = true then
    some (DeletionSignedCoverInputs.oddFan edges shape k owner checked (some blocks))
  else none

def ports {n : Nat} (raw : Edges n) (shape : Clean .directedArc raw) (k : Nat) :
    Option (CoverView (Source .directedArc raw k) raw.length k) :=
  let blocks := cliqueView (DeletionPortParser.base raw)
  let owner := some blocks.owner
  if checked : DeletionPortParser.checked raw k owner = true then
    let someArc := DeletionPortParser.nonempty_of_checked raw k owner checked
    have allChecks : DeletionPortParser.checkWithArcs raw someArc k owner = true := by
      simpa [DeletionPortParser.checked, someArc] using checked
    have accepted := ((Bool.and_eq_true _ _).mp allChecks).2
    some (DeletionSignedCoverInputs.ports (DeletionPortParser.layout raw) raw shape
      (DeletionPortParser.vertexName raw) (DeletionPortParser.arcName raw someArc)
      k owner accepted (some blocks))
  else none

/-- Every successful discovery carries the exact witness map on raw labels. -/
def discover {n : Nat} (edges : Edges n) (k : Nat) :
    (kind : Kind) → Clean kind edges → Option (CoverView (Source kind edges k) (slots n edges.length kind) k)
  | .directedVertex, shape => reciprocal edges shape k
  | .forest, shape => forestFan edges shape k
  | .odd, shape => oddFan edges shape k
  | .directedArc, shape => ports edges shape k

def compile {n : Nat} (kind : Kind) (edges : Edges n) (shape : Clean kind edges)
    (k : Int) (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind edges k) narrow :=
  DeletionSignedCNF.compile kind edges shape k (fun _ => discover edges k.toNat kind shape)
    budget graph narrow

theorem reciprocal_recognizes {n : Nat} (edges : Edges n) (shape : Clean .directedVertex edges) (k : Nat) :
    (reciprocal edges shape k).isSome = true ↔
      ∀ e ∈ edges, e.1 ≠ e.2 ∧ (e.2,e.1) ∈ edges := by
  rw [← DeletionBidirectedView.checked_iff]
  by_cases valid : DeletionBidirectedView.checked edges = true <;> simp [reciprocal, valid]

theorem forest_recognizes {n : Nat} (edges : Edges n) (shape : Clean .forest edges) (k : Nat) :
    (forestFan edges shape k).isSome = true ↔
      DeletionFanParser.checked edges k (some (cliqueView (DeletionFanParser.base edges)).owner) = true := by
  by_cases valid : DeletionFanParser.checked edges k (some (cliqueView (DeletionFanParser.base edges)).owner) = true
  <;> simp [forestFan, valid]

theorem odd_recognizes {n : Nat} (edges : Edges n) (shape : Clean .odd edges) (k : Nat) :
    (oddFan edges shape k).isSome = true ↔
      DeletionFanParser.checked edges k (some (cliqueView (DeletionFanParser.base edges)).owner) = true := by
  by_cases valid : DeletionFanParser.checked edges k (some (cliqueView (DeletionFanParser.base edges)).owner) = true
  <;> simp [oddFan, valid]

theorem ports_recognizes {n : Nat} (edges : Edges n) (shape : Clean .directedArc edges) (k : Nat) :
    (ports edges shape k).isSome = true ↔
      DeletionPortParser.checked edges k (some (cliqueView (DeletionPortParser.base edges)).owner) = true := by
  by_cases valid : DeletionPortParser.checked edges k (some (cliqueView (DeletionPortParser.base edges)).owner) = true
  <;> simp [ports, valid]

end NPFormal.DeletionDiscoveredViews
