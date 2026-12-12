import BlockRanks
import RankedFifteenFrontier
import LaminarSparseRank
import MatchingTransfers
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FifteenChoiceRoutes
open RankedFifteenBounds (amount)
open SubsetDuality (Kind)
open NumericRoutes (threeSatProblem)

abbrev Independent := SubsetDuality.problem .independent

theorem cluster_word (p : SubsetDuality.Instance) {s : Nat}
    (owner : Fin p.graph.n → Fin s) (threshold : p.bound=(s : Int))
    (adjacency : ∀ u v,u≠v → (p.graph.adjacent u v=true ↔ owner u=owner v))
    (w : Fin p.graph.n → Bool) :
    SubsetDuality.valid .independent p w ↔
      s≤VertexSubsets.card w ∧ BlockTransversals.unique owner w := by
  change p.bound≤(VertexSubsets.card w : Int) ∧ VertexSubsets.independent p.graph w ↔ _
  rw [threshold]
  constructor
  · intro valid
    refine ⟨by have h := valid.1; omega,?_⟩
    intro u v left right same
    by_cases equal : u=v
    · exact equal
    · exact (valid.2 u v equal ((adjacency u v equal).mpr same) ⟨left,right⟩).elim
  · intro picked
    refine ⟨by have h := picked.1; omega,?_⟩
    rintro u v distinct joined ⟨wa,wb⟩
    exact distinct (picked.2 u v wa wb ((adjacency u v distinct).mp joined))

structure ClusterCase {P : Problem} (view : ParsimoniousReduction P Independent) where
  source : P.Instance
  blocks : Nat
  owner : Fin (view.map source).graph.n → Fin blocks
  live : ∀ i, ∃ v,owner v=i
  threshold : (view.map source).bound=(blocks : Int)
  adjacency : ∀ u v,u≠v → ((view.map source).graph.adjacent u v=true ↔ owner u=owner v)
  exponent : Nat
  count_eq : BlockRanks.count owner=amount exponent

def certify {P : Problem} (view : ParsimoniousReduction P Independent) (source : P.Instance)
    (groups : Nat) (owner : Fin (view.map source).graph.n → Fin groups) (exponent : Nat) :
    Option (ClusterCase view) :=
  if live : ∀ i,∃ v,owner v=i then
    if threshold : (view.map source).bound=(groups : Int) then
      if adjacency : ∀ u v,u≠v → ((view.map source).graph.adjacent u v=true ↔ owner u=owner v) then
        if count : BlockRanks.count owner=amount exponent then
          some ⟨source,groups,owner,live,threshold,adjacency,exponent,count⟩
        else none
      else none
    else none
  else none

def clusterProblem {P : Problem} (view : ParsimoniousReduction P Independent) : Problem where
  Instance := ClusterCase view
  Witness p := P.Witness p.source
  valid p w := P.valid p.source w

def clusterRank {P : Problem} (view : ParsimoniousReduction P Independent)
    (p : (clusterProblem view).Instance) :
    WitnessEquiv (Solutions (clusterProblem view) p) (Fin (amount p.exponent)) :=
  (view.witnesses p.source).trans
    (((WitnessEquiv.refl _).restrict _ _
      (cluster_word (view.map p.source) p.owner p.threshold p.adjacency)).trans
      ((BlockRanks.rank p.owner p.live).trans (WitnessEquiv.finCast p.count_eq)))

def subsetView (kind : Kind) : ParsimoniousReduction (SubsetDuality.problem kind) Independent :=
  SubsetDuality.reduction kind .independent

def packingView : ParsimoniousReduction SetPackingBridge.problem Independent :=
  SetPackingBridge.toIndependent

def matchingView : ParsimoniousReduction MatchingPorts.thresholdProblem Independent :=
  MatchingTransfers.thresholdToPacking.trans packingView

structure CoverCase where
  source : SparseCover.Instance
  blocks : List (LaminarSupports.Support source.rows.length)
  recognized : LaminarSparseRank.analyzeSparse source=.ranked blocks
  exponent : Nat
  count_eq : LaminarRank.sourceCount (LaminarSupports.indexedColumns (SparseCover.indexed source)) blocks=
    amount exponent

def certifyCover (source : SparseCover.Instance) (exponent : Nat) : Option CoverCase :=
  match h : LaminarSparseRank.analyzeSparse source with
  | .ranked blocks =>
    if count : LaminarRank.sourceCount (LaminarSupports.indexedColumns (SparseCover.indexed source)) blocks=
        amount exponent then some ⟨source,blocks,h,exponent,count⟩
    else none
  | _ => none

def coverProblem : Problem where
  Instance := CoverCase
  Witness p := SparseCover.problem.Witness p.source
  valid p w := SparseCover.problem.valid p.source w

def coverRank (p : coverProblem.Instance) : WitnessEquiv (Solutions coverProblem p) (Fin (amount p.exponent)) :=
  (LaminarSparseRank.sparseRank p.source p.blocks p.recognized).trans (WitnessEquiv.finCast p.count_eq)

def exact {P : Problem} (view : ParsimoniousReduction P Independent) :
    ParsimoniousReduction (clusterProblem view) threeSatProblem :=
  RankedFifteenCNF.exact ClusterCase.exponent (clusterRank view)

def strict {P : Problem} (view : ParsimoniousReduction P Independent) :
    UniformReduction (clusterProblem view) threeSatProblem :=
  RankedFifteenCNF.strict ClusterCase.exponent (clusterRank view)

def decision {P : Problem} (view : ParsimoniousReduction P Independent) :
    DecisionReduction (clusterProblem view) threeSatProblem :=
  RankedFifteenCNF.decision ClusterCase.exponent (clusterRank view)

def exactCover : ParsimoniousReduction coverProblem threeSatProblem :=
  RankedFifteenCNF.exact CoverCase.exponent coverRank

def strictCover : UniformReduction coverProblem threeSatProblem :=
  RankedFifteenCNF.strict CoverCase.exponent coverRank

def decisionCover : DecisionReduction coverProblem threeSatProblem :=
  RankedFifteenCNF.decision CoverCase.exponent coverRank

end NPFormal.FifteenChoiceRoutes
