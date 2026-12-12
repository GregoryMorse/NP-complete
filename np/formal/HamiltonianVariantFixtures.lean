import NPFormal.HamiltonianVariants
import NPFormal.Testing.GraphCases
import Lean.Data.Json
open NPFormal NPFormal.PermutationMatrix NPFormal.Testing.GraphCases Lean

def emitVariant (n : Nat) (directed root : Bool) (mask : Nat) (rawCodes threeCodes : List Nat) : IO Unit := do
  let graph := graph n directed mask
  let g : HamiltonianVariants.Instance := ⟨graph,by
    intro flag u v
    have same : directed=false := flag
    subst directed
    exact graph_symmetric n mask u v⟩
  let f := HamiltonianVariants.output root g
  let rawFormula := PalomarBridge.formula f
  let compiled := FlatCompiler.output f
  let q := HamiltonianVariants.factor root g
  let e := (HamiltonianVariants.reduction root).witnesses g
  let e3 := (HamiltonianVariants.threeReduction root).witnesses g
  let mut source : Array Json := #[]
  for u in List.range (n^n) do
    let p := orders n u
    let mut fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson false)]
    let _ := bijDecision p
    if bij : Bijection n p then
      let permutation : Permutation n := ⟨p,bij⟩
      let _ := acceptDecision graph permutation
      if valid : HamiltonianEncoding.accepts graph permutation then
        let w : Solutions HamiltonianVariants.problem g := ⟨permutation,valid⟩
        let images := (List.finRange q).map (fun tag =>
          let image := e.decode (w,tag)
          let tag3 : Fin ((HamiltonianVariants.threeReduction root).factor g) :=
            ⟨tag.val,by rw [HamiltonianVariants.three_factor]; exact tag.isLt⟩
          let image3 := e3.decode (w,tag3)
          let back := e.encode image
          let back3 := e3.encode image3
          Json.mkObj [("tag",toJson tag.val),("image",toJson (BitCodes.encode f.n image.val)),
            ("image3",toJson (BitCodes.encode compiled.1 image3.val)),
            ("back",toJson (codeOrder back.1.val.val)),("back_tag",toJson back.2.val),
            ("back3",toJson (codeOrder back3.1.val.val)),("back_tag3",toJson back3.2.val)])
        fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson true),("images",toJson images)]
    source := source.push (Json.mkObj fields)
  let mut target : Array Json := #[]
  for u in rawCodes do
    let a := bits f.n u
    let accepted := Complexity.SAT.evalCNF (PalomarBridge.extend a) rawFormula
    let mut fields := [("u",toJson u),("accepted",toJson accepted)]
    if valid : accepted=true then
      let w : Solutions satProblem f := ⟨a,by
        change f.Satisfied a
        have h := (PalomarBridge.eval_iff f (PalomarBridge.extend a)).mp valid
        simpa only [PalomarBridge.restrict_extend] using h⟩
      let tagged := e.encode w
      fields := fields++[("source",toJson (codeOrder tagged.1.val.val)),("tag",toJson tagged.2.val),
        ("back",toJson (BitCodes.encode f.n (e.decode tagged).val))]
    target := target.push (Json.mkObj fields)
  let mut three : Array Json := #[]
  for u in threeCodes do
    let a := bits compiled.1 u
    let accepted := Complexity.SAT.evalCNF (PalomarBridge.extend a) compiled.2
    let mut fields := [("u",toJson u),("accepted",toJson accepted)]
    if valid : accepted=true then
      let tagged := e3.encode ⟨a,valid⟩
      fields := fields++[("source",toJson (codeOrder tagged.1.val.val)),("tag",toJson tagged.2.val),
        ("back",toJson (BitCodes.encode compiled.1 (e3.decode tagged).val))]
    three := three.push (Json.mkObj fields)
  IO.println (Json.mkObj [("kind",toJson "variant"),("n",toJson n),("directed",toJson directed),
    ("root",toJson root),("mask",toJson mask),("factor",toJson q),
    ("three_factor",toJson ((HamiltonianVariants.threeReduction root).factor g)),
    ("nvars",toJson f.n),("rows",toJson (codeFormula f)),
    ("three_nvars",toJson compiled.1),("three_rows",toJson (codeUpstream compiled.2)),
    ("source",Json.arr source),("target",Json.arr target),("three",Json.arr three)]).compress

def variantMasks (n : Nat) (directed : Bool) : List Nat :=
  let all := positions n directed
  if n < 4 then List.range (2^all.length)
  else
    let cycle := all.foldl (fun mask e => if e.2.val==(e.1.val+1)%n ||
      (!directed && e.1.val==(e.2.val+1)%n) then mask ||| 2^(all.idxOf e) else mask) 0
    ([0,2^all.length-1,cycle]).eraseDups

def emitVariantGroup (n : Nat) (directed : Bool) (masks : List Nat) : IO Unit := do
  let g := graph n (n == 4 || directed) 0
  let f := HamiltonianEncoding.output g
  let rawCodes := samples g f false
  let threeCodes := samples g f true
  for mask in masks do
    for root in [false,true] do emitVariant n directed root mask rawCodes threeCodes

def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    for n in List.range 5 do
      for directed in [false,true] do emitVariantGroup n directed (variantMasks n directed)
  | [order, direction, offset, length] =>
    match order.toNat?, direction.toNat?, offset.toNat?, length.toNat? with
    | some n, some d, some start, some count =>
      let directed := d == 1
      let masks := variantMasks n directed
      if n > 4 || d > 1 || count == 0 || start + count > masks.length then
        throw (IO.userError "Hamiltonian variant batch outside the fixture range")
      emitVariantGroup n directed ((masks.drop start).take count)
    | _, _, _, _ => throw (IO.userError "Hamiltonian variant batch requires four natural numbers")
  | _ => throw (IO.userError "expected order, direction, mask offset and batch length")
