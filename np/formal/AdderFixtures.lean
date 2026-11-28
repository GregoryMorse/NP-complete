import Lean.Data.Json
import NPFormal.FullAdderCell
import NPFormal.FullAdder.Catalogue5
import NPFormal.FullAdder.Catalogue6
import NPFormal.FullAdder.Catalogue7
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal

def adderValues (n u : Nat) : Fin n → Bool := fun i => u/2^i.val%2==1
def adderCodes {n : Nat} (w : Fin n → Bool) : List Bool := (List.finRange n).map w
def adderLiteral {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)

def emitAdder {A : Type} (n : Nat) (a b c : Int) (division : Bool) (f : CNF)
    (equivalence : WitnessEquiv A (Solutions satProblem f)) (sources : List A)
    (describe : A → Json) : IO Unit := do
  let mut sourceRows : Array Json := #[]
  for source in sources do
    let target := equivalence.encode source
    sourceRows := sourceRows.push (Json.mkObj [("source",describe source),
      ("image",toJson (adderCodes target.val)),("source_back",describe (equivalence.decode target))])
  let mut targetRows : Array Json := #[]
  for u in List.range (2^f.n) do
    let w := adderValues f.n u
    let _ : Decidable (f.Satisfied w) := decidable_of_iff
      (f.clauses.all (fun row => row.any (fun l => l.eval w))=true) (PalomarBridge.satisfied_iff_all f w).symm
    let mut item := [("u",toJson u),("accepted",toJson (decide (f.Satisfied w)))]
    if accepted : f.Satisfied w then
      let target : Solutions satProblem f := ⟨w,accepted⟩
      let source := equivalence.decode target
      item := item++[("decoded",describe source),("target_back",toJson (adderCodes (equivalence.encode source).val))]
    targetRows := targetRows.push (Json.mkObj item)
  IO.println (Json.mkObj [("kind",toJson "cell"),("n",toJson n),("a",toJson a),("b",toJson b),("c",toJson c),
    ("division",toJson division),("target_n",toJson f.n),
    ("clauses",toJson (f.clauses.map (List.map adderLiteral))),
    ("sources",Json.arr sourceRows),("targets",Json.arr targetRows)]).compress

def emitAdderCatalogue (n pool rawCodes : Nat) (mask weight alias : Nat → Nat) : IO Unit := do
  for id in List.range pool do
    IO.println (Json.mkObj [("kind",toJson "catalogue"),("n",toJson n),("id",toJson id),
      ("mask",toJson (mask id)),("weight",toJson (weight id))]).compress
  for code in List.range rawCodes do
    IO.println (Json.mkObj [("kind",toJson "alias"),("n",toJson n),("code",toJson code),
      ("representative",toJson (alias code))]).compress

def main : IO Unit := do
  emitAdderCatalogue 5 131 1111 FullAdder.Catalogue5.mask FullAdder.Catalogue5.weight FullAdder.Catalogue5.alias
  emitAdderCatalogue 6 233 1885 FullAdder.Catalogue6.mask FullAdder.Catalogue6.weight FullAdder.Catalogue6.alias
  emitAdderCatalogue 7 379 2955 FullAdder.Catalogue7.mask FullAdder.Catalogue7.weight FullAdder.Catalogue7.alias
  for n in [1,2,3] do
    for i in List.finRange n do
      for j in List.finRange n do
        for k in List.finRange n do
          for sa in [false,true] do
            for sb in [false,true] do
              for sc in [false,true] do
                let a : GadgetSubstitution.Signed (Fin n) := ⟨i,sa⟩
                let b : GadgetSubstitution.Signed (Fin n) := ⟨j,sb⟩
                let c : GadgetSubstitution.Signed (Fin n) := ⟨k,sc⟩
                let x := if sa then Int.ofNat (i.val+1) else -Int.ofNat (i.val+1)
                let y := if sb then Int.ofNat (j.val+1) else -Int.ofNat (j.val+1)
                let z := if sc then Int.ofNat (k.val+1) else -Int.ofNat (k.val+1)
                let sources := (List.range (2^n)).map (adderValues n)
                emitAdder n x y z false (FullAdderCell.output a b c) (FullAdderCell.ordinaryWitnesses a b c)
                  sources (fun w => Json.mkObj [("bits",toJson (adderCodes w)),("tag",Json.null)])
                emitAdder n x y z true (FullAdderCell.strictOutput a b c) (FullAdderCell.strictWitnesses a b c)
                  (sources.flatMap (fun w => [(w,false),(w,true)]))
                  (fun pair => Json.mkObj [("bits",toJson (adderCodes pair.1)),("tag",toJson pair.2)])
