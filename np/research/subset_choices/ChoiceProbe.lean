import CliqueCompiler
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open Lean

def sources (p : CNF) : Enumeration (Solutions satProblem p) :=
  (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (SatSubsetSum.satTruth p)).map
    ((WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (PalomarBridge.satisfied_iff_all p)).symm

def image (q : SubsetDuality.Instance) :=
  Json.arr #[toJson q.graph.n,toJson q.bound,
    toJson ((SetPackingBridge.edgeList q.graph).map fun e => (e.1.val,e.2.val))]

def cliqueImages (p : CNF) (xs : List (Solutions satProblem p)) : Json :=
  let fixed := CliqueCost.exact.witnesses p
  let exactWords := xs.map fun x =>
    let y := fixed.encode x
    toJson (List.ofFn x.val,List.ofFn y.val,List.ofFn (fixed.decode y).val)
  let endpoint := fun b =>
    let e := (CliqueCost.strict b).witnesses p
    let pairs := xs.flatMap fun x => (List.finRange 2).map fun i =>
      let y := e.decode (x,i)
      let w := e.encode y
      toJson (List.ofFn x.val,i.val,List.ofFn y.val,List.ofFn w.1.val,w.2.val)
    Json.arr #[toJson ((CliqueCost.pick p b).map Fin.val),
      image ((CliqueCost.strict b).map p),toJson pairs]
  Json.arr #[image (CliqueCost.exact.map p),toJson exactWords,endpoint false,endpoint true]

def cliqueProbe (p : CNF) : IO Unit := do
  IO.println (cliqueImages p (sources p).values).compress

def probe (p : CNF) : IO Unit := do
  let xs := (sources p).values
  let loose := xs.map fun x =>
    let y := forward p x
    toJson (List.ofFn x.val,List.ofFn y.val,List.ofFn (back p y).val)
  let fixed := xs.map fun x =>
    let y := (plain.witnesses p).encode x
    toJson (List.ofFn x.val,List.ofFn y.val,List.ofFn ((plain.witnesses p).decode y).val)
  let tagged := xs.flatMap fun x => (List.finRange 2).map fun i =>
    let y := (twice.witnesses p).decode (x,i)
    let w := (twice.witnesses p).encode y
    toJson (List.ofFn x.val,i.val,List.ofFn y.val,List.ofFn w.1.val,w.2.val)
  let units := (List.finRange (LocalTupleClauses.clauses p).length).filterMap fun u =>
    if h : width p u=1 then
      let e := unitWitnesses p u h
      let pairs := xs.flatMap fun x => (List.finRange 2).map fun i =>
        let y := e.decode (x,i)
        let w := e.encode y
        toJson (List.ofFn x.val,i.val,List.ofFn y.val,List.ofFn w.1.val,w.2.val)
      some (Json.arr #[toJson u.val,image (unitGraph p u h),toJson pairs])
    else none
  IO.println (Json.arr #[image (decision.map p),toJson loose,image (plain.map p),toJson fixed,
    image (twice.map p),toJson tagged,toJson units,cliqueImages p xs]).compress

end SubsetChoices
