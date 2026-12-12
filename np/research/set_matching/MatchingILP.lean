import SetRelationILP
import MatchingTransfers
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MatchingILP
open MatchingPorts SetRelationILP

def sparseExact : ParsimoniousReduction SparseCover.problem BinaryILP.problem :=
  SparseCover.preflight exact BinaryILP.falseInstance BinaryILP.false_empty

def x3c : ParsimoniousReduction UniformThreeCover.problem BinaryILP.problem :=
  UniformThreeCover.exactCover.trans sparseExact

def perfect : ParsimoniousReduction perfectProblem BinaryILP.problem :=
  toX3C.trans x3c

def activeLabels (p : Threshold) : List (Fin (MatchingTransfers.packing p).elements) :=
  (p.layout.rows.map offsetRow).flatten

theorem label_present (p : Threshold) (r : Fin (MatchingTransfers.packing p).rows)
    (e : Fin (MatchingTransfers.packing p).elements) (hit : (MatchingTransfers.packing p).has r e=true) :
    e ∈ activeLabels p :=
  List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.get_mem p.layout.rows r),List.contains_iff_mem.mp hit⟩

def matching : ParsimoniousReduction thresholdProblem BinaryILP.problem where
  map p := packingOutput (MatchingTransfers.packing p) (activeLabels p)
  witnesses p := (MatchingTransfers.thresholdToPacking.witnesses p).trans
    (packingWitnesses (MatchingTransfers.packing p) (activeLabels p) (label_present p))

end NPFormal.MatchingILP
