import NPFormal.WeightedRowCosts
import NPFormal.BinaryWidths
import NPFormal.Testing.ILPCases
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.Testing.WeightedRowCases

def row (n code : Nat) (rhs : Int) : BinaryILP.Row n :=
  ⟨fun i => Int.ofNat (code/7^i.val%7)-3,rhs⟩

def className : ClausalFrontend.RowKind → String
  | .vacuous => "true"
  | .impossible => "false"
  | .clause => "clause"
  | .arithmetic => "general"

def signed {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)
def flatSigned (l : Complexity.SAT.Literal) : Int :=
  if l.positive then Int.ofNat (l.var+1) else -Int.ofNat (l.var+1)

def satDecision (f : CNF) (w : Fin f.n → Bool) : Decidable (f.Satisfied w) :=
  decidable_of_iff (f.clauses.all (fun c => c.any (fun l => l.eval w))=true)
    (PalomarBridge.satisfied_iff_all f w).symm

def clauseRow (n code : Nat) : BinaryILP.Row n :=
  ⟨fun i => if code/3^i.val%3=0 then 0 else if code/3^i.val%3=1 then -1 else 1,
    Int.ofNat (((List.finRange n).filter (fun i => decide (code/3^i.val%3=2))).length)-1⟩

def profiles : List (String × BinaryILP.Instance) := Id.run do
  let mut result := ILPCases.linearProfiles.toArray
  for n in List.range 3 do
    for mask in List.range (2^(3^n)) do
      let rows := ((List.range (3^n)).filter (fun i => mask/2^i%2==1)).map (clauseRow n)
      result := result.push (s!"cnf/{n}/{mask}",BinaryILP.pack n rows)
  for n in List.range 9 do
    result := result.push (s!"or/{n}",BinaryILP.pack n [⟨fun _ => -1,-1⟩])
  result := result.push ("light-support",BinaryILP.pack 3 [⟨fun i => if i.val=0 then 100 else if i.val=1 then 1 else 0,1⟩])
  result := result.push ("general-plus-false",BinaryILP.pack 3 [⟨fun _ => 1,1⟩,⟨fun _ => 0,-1⟩])
  return result.toList

end NPFormal.Testing.WeightedRowCases
