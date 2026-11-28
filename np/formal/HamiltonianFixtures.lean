import NPFormal.Testing.GraphCases
import NPFormal.BitCodes
import Lean.Data.Json
open NPFormal NPFormal.GadgetSubstitution NPFormal.PermutationMatrix
open NPFormal.HamiltonianEncoding NPFormal.HamiltonianBounds NPFormal.Testing.GraphCases Lean

def emitGraph (n : Nat) (directed : Bool) (mask : Nat) : IO Unit := do
  let g := graph n directed mask
  let f := output g
  let exact := reduction.witnesses g
  let three := threeReduction.witnesses g
  let compiled := FlatCompiler.output f
  let mut sourceValues : Array Json := #[]
  for u in List.range (n^n) do
    let p := orders n u
    let mut fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson false)]
    let _ : Decidable (Bijection n p) := bijDecision p
    if bij : Bijection n p then
      let permutation : Permutation n := ⟨p,bij⟩
      let _ : Decidable (accepts g permutation) := acceptDecision g permutation
      if valid : accepts g permutation then
        let w : Solutions problem g := ⟨permutation,valid⟩
        let image := exact.encode w
        let image3 := three.encode w
        fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson true),
          ("image",toJson (BitCodes.encode f.n image.val)),
          ("back",toJson (codeOrder (exact.decode image).val.val)),
          ("image3",toJson (BitCodes.encode compiled.1 image3.val)),
          ("back3",toJson (codeOrder (three.decode image3).val.val))]
    sourceValues := sourceValues.push (Json.mkObj fields)
  let mut targetValues : Array Json := #[]
  for u in samples g f false do
    let a := bits f.n u
    let accepted := Complexity.SAT.evalCNF (PalomarBridge.extend a) (PalomarBridge.formula f)
    let mut fields := [("u",toJson u),("accepted",toJson accepted)]
    if valid : accepted=true then
      let w : Solutions satProblem f := ⟨a,by
        change f.Satisfied a
        have h := (PalomarBridge.eval_iff f (PalomarBridge.extend a)).mp valid
        simpa only [PalomarBridge.restrict_extend] using h⟩
      let p := exact.decode w
      fields := fields++[("order",toJson (codeOrder p.val.val)),
        ("back",toJson (BitCodes.encode f.n (exact.encode p).val))]
    targetValues := targetValues.push (Json.mkObj fields)
  let mut threeValues : Array Json := #[]
  for u in samples g f true do
    let a := bits compiled.1 u
    let accepted := Complexity.SAT.evalCNF (PalomarBridge.extend a) compiled.2
    let mut fields := [("u",toJson u),("accepted",toJson accepted)]
    if valid : accepted=true then
      let p := three.decode ⟨a,valid⟩
      fields := fields++[("order",toJson (codeOrder p.val.val)),
        ("back",toJson (BitCodes.encode compiled.1 (three.encode p).val))]
    threeValues := threeValues.push (Json.mkObj fields)
  IO.println (Json.mkObj [("kind",toJson "graph"),("n",toJson n),("directed",toJson directed),
    ("mask",toJson mask),("arcs",toJson ((arcs g.adjacent).map (fun e => [e.1.val,e.2.val]))),
    ("nonarcs",toJson (HamiltonianMatrix.forbidden g.adjacent).length),
    ("nvars",toJson f.n),("rows",toJson (codeFormula f)),
    ("three_nvars",toJson compiled.1),("three_rows",toJson (codeUpstream compiled.2)),
    ("source",Json.arr sourceValues),("target",Json.arr targetValues),("three",Json.arr threeValues)]).compress

def main : IO Unit := do
  for n in List.range 4 do
    for u in List.range (2^(n*n)) do
      let a := fun v p : Fin n => u.testBit (v.val*n+p.val)
      let _ : Decidable (MatrixValid n a) := matrixDecision n a
      let accepted := decide (MatrixValid n a)
      let mut fields := [("kind",toJson "matrix"),("n",toJson n),("u",toJson u),("accepted",toJson accepted),
        ("rows",toJson ((interleaved n).map (List.map (fun l =>
          let i := l.var.1.val*n+l.var.2.val+1
          if l.positive then Int.ofNat i else -Int.ofNat i))))]
      if valid : MatrixValid n a then
        let p := (witnesses n).decode ⟨a,valid⟩
        let back := (witnesses n).encode p
        fields := fields++[("order",toJson (codeOrder p.val)),
          ("back",toJson ((List.finRange n).flatMap (fun v => (List.finRange n).map (fun p => back.val v p))))]
      IO.println (Json.mkObj fields).compress
  for n in List.range 4 do
    for directed in [false,true] do
      for mask in List.range (2^(positions n directed).length) do emitGraph n directed mask
  for directed in [false,true] do
    let n := 4
    let all := positions n directed
    let cycle := all.foldl (fun mask e => if e.2.val==(e.1.val+1)%n ||
      (!directed && e.1.val==(e.2.val+1)%n) then mask ||| 2^(all.idxOf e) else mask) 0
    for mask in ([0,2^all.length-1,cycle]).eraseDups do emitGraph n directed mask
