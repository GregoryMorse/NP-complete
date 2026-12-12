import WordBudget
import NPFormal.SubsetChecked
import GuardedCoverage
import SetRelationILP
import CoverToDirectedDeletion
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.WitnessWidth
open SubsetDuality (Kind)
open VertexSubsets

def subsets (k : Kind) : Space :=
  ⟨SubsetDuality.problem k, fun p => p.graph.n,fun _ => WitnessEquiv.refl _⟩
def packing : Space :=
  ⟨SetPackingBridge.problem, fun p => p.rows,fun _ => WitnessEquiv.refl _⟩
def covering : Space :=
  ⟨coverProblem,fun p => p.rows,fun _ => WitnessEquiv.refl _⟩
def hitting : Space :=
  ⟨hittingProblem,fun p => p.elements,fun _ => WitnessEquiv.refl _⟩
def deletion : Space :=
  ⟨CoverToDirectedDeletion.problem,fun p => p.graph.n,fun _ => WitnessEquiv.refl _⟩
def ilp : Space :=
  ⟨BinaryILP.problem,fun p => p.n,fun _ => WitnessEquiv.refl _⟩

def dual (k l : Kind) : Plan (subsets k) (subsets l) 0 :=
  Plan.exact (SubsetDuality.reduction k l) (fun _ => Nat.le_refl _)
def independentPacking : Plan (subsets .independent) packing 0 :=
  Plan.exact SetPackingBridge.toPacking (fun _ => Nat.le_refl _)
def packingIndependent : Plan packing (subsets .independent) 0 :=
  Plan.exact SetPackingBridge.toIndependent (fun _ => Nat.le_refl _)
def graphCover : Plan (subsets .cover) covering 0 :=
  Plan.exact SetCoverILP.graphToCover (fun _ => Nat.le_refl _)
def graphHitting : Plan (subsets .cover) hitting 0 :=
  Plan.exact SetCoverILP.graphToHitting (fun _ => Nat.le_refl _)
def graphDeletion : Plan (subsets .cover) deletion 0 :=
  Plan.exact CoverToDirectedDeletion.reduction (fun _ => Nat.le_refl _)
def transposeCover : Plan covering hitting 0 :=
  Plan.exact coverToHitting (fun _ => Nat.le_refl _)
def transposeHitting : Plan hitting covering 0 :=
  Plan.exact hittingToCover (fun _ => Nat.le_refl _)

theorem graph_columns (k : Kind) (p : SubsetDuality.Instance) (e : SubsetPolarity.Encoding) :
    (SubsetChecked.production k p e).n≤p.graph.n := by
  unfold SubsetChecked.production SubsetChecked.output
  split
  · exact Nat.le_refl _
  · change (SubsetILP.output k p true).n≤p.graph.n
    simp only [SubsetILP.output,ite_true]
    split
    · exact Nat.zero_le _
    · split
      · split <;> exact Nat.zero_le _
      · exact Nat.le_refl _

def graphILP (k : Kind) (e : SubsetPolarity.Encoding) : Plan (subsets k) ilp 0 :=
  Plan.exact (SubsetChecked.reduction k e) (fun p => graph_columns k p e)

theorem cover_columns (p : SetInstance) : (GuardedCoverage.output p).n≤p.rows := by
  unfold GuardedCoverage.output
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · split <;> exact Nat.le_refl _

def coverILP : Plan covering ilp 0 :=
  Plan.exact GuardedCoverage.coverILP cover_columns
def hittingILP : Plan hitting ilp 0 :=
  Plan.exact GuardedCoverage.hittingILP (fun p => cover_columns (transpose p))
def packingILP : Plan packing ilp 0 :=
  Plan.exact SetRelationILP.packing (by
    intro p
    change (SetRelationILP.packingOutput p _).n≤p.rows
    unfold SetRelationILP.packingOutput
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _)

def freeGraph (n : Nat) : SubsetDuality.Instance :=
  ⟨⟨n,fun _ _ => false,fun _ _ => rfl⟩,0⟩

theorem independent_full : (subsets .independent).Saturated := by
  apply Space.saturate _ freeGraph (fun _ => rfl)
  intro n w
  exact ⟨Int.natCast_nonneg _,fun _ _ _ edge => Bool.noConfusion edge⟩

theorem graph_full (k : Kind) : (subsets k).Saturated :=
  (dual .independent k).inherit_full independent_full
theorem packing_full : packing.Saturated := independentPacking.inherit_full independent_full
theorem covering_full : covering.Saturated := graphCover.inherit_full (graph_full .cover)
theorem hitting_full : hitting.Saturated := graphHitting.inherit_full (graph_full .cover)
theorem ilp_full : ilp.Saturated := coverILP.inherit_full covering_full

end NPFormal.WitnessWidth
