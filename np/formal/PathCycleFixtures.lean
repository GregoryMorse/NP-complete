import NPFormal.Hamiltonian.PathCycleSelector
import NPFormal.Testing.GraphCases
import Lean.Data.Json.FromToJson.Basic
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal
open NPFormal.PermutationMatrix NPFormal.Testing.GraphCases
open NPFormal.PathCycleSemantics

private def pathDecision (g : HamiltonianEncoding.Instance) (p : Permutation g.n) :
    Decidable (steps g.adjacent p ∧ direction g.directed p) := by
  unfold steps direction
  infer_instance

private def encodeSource (g target : HamiltonianEncoding.Instance)
    (e : WitnessEquiv (Solutions problem g) (Solutions HamiltonianEncoding.problem target)) : Array Json := Id.run do
  let mut seen := #[]
  for index in List.range (g.n^g.n) do
    let p := orders g.n index
    let _ := bijDecision p
    if isPermutation : Bijection g.n p then
      let value : Permutation g.n := ⟨p,isPermutation⟩
      let _ := pathDecision g value
      if accepted : steps g.adjacent value ∧ direction g.directed value then
        let source : Solutions problem g := ⟨value,accepted⟩
        let image := e.encode source
        let inverse := e.decode image
        seen := seen.push (toJson [codeOrder p,codeOrder image.val.val,codeOrder inverse.val.val])
  return seen

private def decodeTarget (g target : HamiltonianEncoding.Instance)
    (e : WitnessEquiv (Solutions problem g) (Solutions HamiltonianEncoding.problem target)) : Array Json := Id.run do
  let mut seen := #[]
  for index in List.range (target.n^target.n) do
    let p := orders target.n index
    let _ := bijDecision p
    if isPermutation : Bijection target.n p then
      let value : Permutation target.n := ⟨p,isPermutation⟩
      let _ := acceptDecision target value
      if accepted : HamiltonianEncoding.accepts target value then
        let witness : Solutions HamiltonianEncoding.problem target := ⟨value,accepted⟩
        let preimage := e.decode witness
        let inverse := e.encode preimage
        seen := seen.push (toJson [codeOrder p,codeOrder preimage.val.val,codeOrder inverse.val.val])
  return seen

private def profile (source target : HamiltonianEncoding.Instance)
    (e : WitnessEquiv (Solutions problem source) (Solutions HamiltonianEncoding.problem target)) : Json :=
  let edges := (positions target.n target.directed).filter (fun e => target.adjacent e.1 e.2)
  Json.mkObj [
    ("target_n",toJson target.n),("target_directed",toJson target.directed),
    ("target_edges",toJson (edges.map (fun e => [e.1.val,e.2.val]))),
    ("source",Json.arr (encodeSource source target e)),("target",Json.arr (decodeTarget source target e))
  ]

private def sample (n : Nat) (directed : Bool) (mask : Nat) : IO Unit := do
  let source := graph n directed mask
  let symmetric : HamiltonianVariants.Instance := ⟨source,by
    intro undirected
    cases directed
    · exact graph_symmetric n mask
    · contradiction⟩
  IO.println (Json.mkObj [
    ("n",toJson n),("directed",toJson directed),("mask",toJson mask),
    ("fixed",profile source (output source) (reduction.witnesses source)),
    ("selected",profile source (selectedOutput symmetric) (selectedReduction.witnesses symmetric))
  ]).compress

def main : IO Unit := do
  for directed in [true,false] do
    for n in List.range 4 do
      for mask in List.range (2^(positions n directed).length) do
        sample n directed mask
    let edges := positions 4 directed
    let chain := (edges.zipIdx.filter (fun e => e.1.2.val=e.1.1.val+1)).foldl
      (fun bits e => bits+2^e.2) 0
    for mask in [0,2^edges.length-1,chain,chain/2] do
      sample 4 directed mask
