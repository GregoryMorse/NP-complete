import NPFormal.SubsetILPBounds
import NPFormal.Testing.SubsetCases
import NPFormal.Testing.IntegerCases
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.Testing.ILPCases
open SubsetDuality SubsetRows SubsetKernels

def acceptDecision (p : BinaryILP.Instance) (w : Fin p.n → Bool) : Decidable (BinaryILP.accepts p w) := by
  unfold BinaryILP.accepts
  infer_instance

def mode (kind : Kind) (p : Instance) (compact : Bool) : String :=
  if compact then if impossible kind p then "false" else
    if extreme kind p then if (conflicts kind p).length=0 then "unique" else "false"
    else "rows"
  else "reference"

def cardinalPresent (kind : Kind) (p : Instance) (compact : Bool) : Bool :=
  if compact then if impossible kind p || extreme kind p then false else keepCard kind p else true

def matrix (p : BinaryILP.Instance) : List (List Int) :=
  p.rows.map (fun r => (List.finRange p.n).map r.coefficient)

def linearProfiles : List (String × BinaryILP.Instance) := Id.run do
  let mut result : Array (String × BinaryILP.Instance) := #[]
  for n in List.range 3 do
    for code in List.range (5^n) do
      for r in List.range 9 do
        let row : BinaryILP.Row n := ⟨fun i => Int.ofNat (code/5^i.val%5)-2,Int.ofNat r-4⟩
        result := result.push (s!"single/{n}/{code}/{r}",BinaryILP.pack n [row])
  for n in List.range 4 do result := result.push (s!"free/{n}",BinaryILP.pack n [])
  let row2 (a b rhs : Int) : BinaryILP.Row 2 := ⟨fun i => if i.val=0 then a else b,rhs⟩
  result := result.push ("repeated",BinaryILP.pack 2 [row2 1 0 0,row2 1 0 0])
  result := result.push ("contradictory",BinaryILP.pack 2 [row2 1 0 0,row2 (-1) 0 (-1)])
  result := result.push ("zero-true",BinaryILP.pack 3 [⟨fun _ => 0,0⟩])
  result := result.push ("zero-false",BinaryILP.pack 3 [⟨fun _ => 0,-1⟩])
  result := result.push ("empty-repeated",BinaryILP.pack 0 [⟨Fin.elim0,0⟩,⟨Fin.elim0,-1⟩])
  result := result.push ("wide",BinaryILP.pack 2
    [row2 (Int.ofNat (2^127)) (-Int.ofNat (2^126)) (Int.ofNat (2^125))])
  return result.toList

end NPFormal.Testing.ILPCases
