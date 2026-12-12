import PartitionBinaryCNF
import CliquePartitionCosts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionBinaryMinima
open CliquePartitionWords PartitionBinaryCNF
open CliquePartitionCosts (tagBit tag_bit_injective)

theorem cube_capacity (n : Nat) (f : CNF) (encode : (Fin n → Bool) → Solutions satProblem f)
    (injective : Function.Injective encode) : n≤f.n := by
  let source := BitCodes.equivalence n
  let target := BitCodes.equivalence f.n
  let rank := fun i => target.encode (encode (source.decode i)).val
  have enough := FiniteGraphCounts.retained_vertices rank (fun _ _ same => by
    apply source.symm.encode_injective
    apply injective
    exact Subtype.ext (target.encode_injective same))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2 : Nat))).mp enough

theorem exact_minimum (p : CliquePartitionWords.Instance) (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (f : CNF)
    (codec : WitnessEquiv (Solutions problem p) (Solutions satProblem f)) :
    p.graph.n-1≤f.n := by
  let map := (twoCodec p sign two complete).symm.trans codec
  exact cube_capacity _ f map.encode (fun _ _ h => map.encode_injective h)

theorem strict_minimum (p : CliquePartitionWords.Instance) (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (f : CNF) (q : Nat) (positive : 1<q)
    (codec : WitnessEquiv (Solutions satProblem f) (Solutions problem p × Fin q)) :
    p.graph.n-1+1≤f.n := by
  let h := MatchingPartitions.bitsHead (p.graph.n-1)
  let source := twoCodec p sign two complete
  let encode := fun w => codec.decode (source.decode (h.encode w).2,tagBit q positive (h.encode w).1)
  apply cube_capacity _ f encode
  intro a b same
  have equal := codec.symm.encode_injective same
  apply h.encode_injective
  exact Prod.ext (tag_bit_injective q positive (congrArg Prod.snd equal))
    (source.symm.encode_injective (congrArg Prod.fst equal))

def boolTag : WitnessEquiv Bool (Fin 2) where
  encode := tagBit 2 (by decide)
  decode i := decide (i.val=1)
  decode_encode b := by cases b <;> rfl
  encode_decode i := by
    apply Fin.ext
    have fit := i.isLt
    change (tagBit 2 (by decide) (decide (i.val=1))).val=i.val
    by_cases one : i.val=1 <;> simp [tagBit,one] <;> omega

def strict_attained (p : CliquePartitionWords.Instance) (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) :
    WitnessEquiv (Solutions satProblem (cube (p.graph.n-1+1))) (Solutions problem p × Fin 2) :=
  (cubeWitnesses _).symm.trans <| (MatchingPartitions.bitsHead _).trans {
    encode w := ((twoCodec p sign two complete).decode w.2,boolTag.encode w.1)
    decode w := (boolTag.decode w.2,(twoCodec p sign two complete).encode w.1)
    decode_encode w := Prod.ext (boolTag.decode_encode w.1) ((twoCodec p sign two complete).encode_decode w.2)
    encode_decode w := Prod.ext ((twoCodec p sign two complete).decode_encode w.1) (boolTag.encode_decode w.2) }

theorem two_blocks_attains (p : CliquePartitionWords.Instance) (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (narrow : Bool) :
    (build p narrow).target=cube (p.graph.n-1) := by
  have nfit : p.graph.n≥2 := two ▸ Nat.min_le_left _ _
  have hasEdge : edges p.graph≠[] := by
    intro empty
    let a : Fin p.graph.n := ⟨0,by omega⟩
    let b : Fin p.graph.n := ⟨1,by omega⟩
    have prior : a.val<b.val := by change 0<1; decide
    have found := (mem_edges p.graph a b).mpr ⟨prior,all_edge p.graph complete a b prior⟩
    rw [empty] at found
    cases found
  have nonempty : p.graph.n≠0 := by omega
  simp [build,Int.not_lt.mpr sign,nonempty,hasEdge,two,complete,twoBlocks]

theorem false_clause_minimum (f : CNF) (rejects : Solutions satProblem f → False) :
    1≤f.clauses.length := by
  by_cases none : f.clauses=[]
  · exact False.elim (rejects ⟨fun _ => false,(PalomarBridge.satisfied_iff_all f _).mpr (by rw [none]; rfl)⟩)
  · exact List.length_pos_iff.mpr none

end NPFormal.PartitionBinaryMinima
