import NPFormal.TwoPortObstruction
import NPFormal.Testing.GraphCases
import Lean.Data.Json.FromToJson.Basic
open Lean NPFormal NPFormal.PermutationMatrix NPFormal.Testing.GraphCases

def orderCode {n : Nat} (p : Fin n → Fin n) : Nat :=
  (List.finRange n).foldl (fun code i => code+(p i).val*n^i.val) 0

def splitSamples (n : Nat) : List Nat := Id.run do
  if n<2 then return [0]
  if n=2 then return List.range (6^6)
  let mut codes : Array Nat := #[0]
  for u in List.range (n^n) do
    let p := orders n u
    let q : Fin (n*3) → Fin (n*3) := fun i =>
      let coordinate := (SplitPathGraph.coordinates n).decode i
      (SplitPathGraph.coordinates n).encode (p coordinate.1,coordinate.2)
    codes := codes.push (orderCode q)
    let _ := bijDecision p
    if _ : Bijection n p then
      for a in List.finRange (n*3) do
        for b in List.finRange (n*3) do
          if a.val<b.val then
            codes := codes.push (orderCode (fun i => q (if i=a then b else if i=b then a else i)))
      for offset in List.range (n*3) do
        codes := codes.push (orderCode (fun i =>
          q ⟨(i.val+offset)%(n*3),Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))
      for mask in List.range (2^n) do
        codes := codes.push (orderCode (fun i =>
          let coordinate := (SplitPathGraph.coordinates n).decode i
          let slot : Fin 3 := if mask.testBit coordinate.1.val then
            ⟨2-coordinate.2.val,by have := coordinate.2.isLt; omega⟩ else coordinate.2
          (SplitPathGraph.coordinates n).encode (p coordinate.1,slot)))
  return uniqueCodes codes.toList

def emitSplit (n mask : Nat) (codes : List Nat) : IO Unit := do
  let base := graph n true mask
  let g : DirectedSplit.Instance := ⟨n,base.adjacent⟩
  let target := DirectedSplit.targetGraph g
  let e := DirectedSplit.reduction.witnesses g
  let mut source : Array Json := #[]
  for u in List.range (n^n) do
    let p := orders n u
    let mut fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson false)]
    let _ := bijDecision p
    if bij : Bijection n p then
      let permutation : Permutation n := ⟨p,bij⟩
      let _ := acceptDecision (DirectedSplit.sourceGraph g) permutation
      if valid : HamiltonianEncoding.accepts (DirectedSplit.sourceGraph g) permutation then
        let w : Solutions DirectedSplit.problem g := ⟨permutation,valid⟩
        let image := e.encode w
        let back := e.decode image
        fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson true),
          ("image",toJson (codeOrder image.val.val)),("back",toJson (codeOrder back.val.val))]
    source := source.push (Json.mkObj fields)
  let mut destination : Array Json := #[]
  for u in codes do
    let p := orders target.n u
    let mut fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson false)]
    let _ := bijDecision p
    if bij : Bijection target.n p then
      let permutation : Permutation target.n := ⟨p,bij⟩
      let _ := acceptDecision target permutation
      if valid : HamiltonianEncoding.accepts target permutation then
        let w : Solutions HamiltonianEncoding.problem target := ⟨permutation,valid⟩
        let original := e.decode w
        let back := e.encode original
        fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson true),
          ("source",toJson (codeOrder original.val.val)),("back",toJson (codeOrder back.val.val))]
    destination := destination.push (Json.mkObj fields)
  IO.println (Json.mkObj [("kind",toJson "split"),("n",toJson n),("mask",toJson mask),
    ("target_n",toJson target.n),("target_edges",toJson ((FiniteGraphCounts.edges target.adjacent).map
      (fun edge => [edge.1.val,edge.2.val]))),("source",Json.arr source),("target",Json.arr destination)]).compress

def accepted (g : HamiltonianEncoding.Instance) (p : Fin g.n → Fin g.n) : Bool :=
  let _ : Decidable (Bijection g.n p) := bijDecision p
  if bij : Bijection g.n p then
    @decide (HamiltonianEncoding.accepts g ⟨p,bij⟩) (acceptDecision g ⟨p,bij⟩) else false

def acceptedCount (g : HamiltonianEncoding.Instance) : Nat :=
  ((List.range (g.n^g.n)).filter (fun u => accepted g (orders g.n u))).length

def emitTwoPort (linked : Bool) : IO Unit := do
  let g := if linked then TwoPortObstruction.star else TwoPortObstruction.twoCycle
  let original := DirectedSplit.sourceGraph g
  let target := TwoPortObstruction.targetGraph linked g
  IO.println (Json.mkObj [("kind",toJson "two-port"),("linked",toJson linked),("n",toJson g.n),
    ("source_arcs",toJson ((HamiltonianBounds.arcs g.adjacent).map (fun e => [e.1.val,e.2.val]))),
    ("target_edges",toJson ((FiniteGraphCounts.edges target.adjacent).map (fun e => [e.1.val,e.2.val]))),
    ("source_count",toJson (acceptedCount original)),("target_count",toJson (acceptedCount target))]).compress

def main : IO Unit := do
  for n in List.range 4 do
    let samples := splitSamples n
    for mask in List.range (2^(positions n true).length) do emitSplit n mask samples
  let n := 4
  let samples := splitSamples n
  let cycle := ((positions n true).zipIdx.filter (fun p => p.1.2.val=(p.1.1.val+1)%n)).foldl
    (fun mask p => mask+2^p.2) 0
  for mask in [0,2^(positions n true).length-1,cycle] do emitSplit n mask samples
  emitTwoPort false
  emitTwoPort true
