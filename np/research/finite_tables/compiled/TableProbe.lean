import TableCompiler
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

open Lean

def sources (p : CNF) : Enumeration (Solutions satProblem p) :=
  (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (SatSubsetSum.satTruth p)).map
    ((WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (PalomarBridge.satisfied_iff_all p)).symm

def serial (p : Instance) : Json :=
  let v := measure p
  Json.arr #[toJson (List.ofFn p.domain),
    toJson (p.tables.map fun t => (t.scope.map Fin.val,t.tuples)),
    toJson [v.vars,v.domain,v.constraints,v.incidence,v.tuples,v.cells]]

def images (p : CNF) (c : Nat) (xs : List (Solutions satProblem p)) : Json :=
  let e := plainEquiv p c
  let plain := xs.map fun x =>
    let y := e.encode x
    toJson (List.ofFn x.val,List.ofFn y.val,List.ofFn (e.decode y).val)
  let endpoint := fun b =>
    let f := strictEquiv p c b
    let ys := xs.flatMap fun x => (List.finRange 2).map fun t =>
      let y := f.decode (x,t)
      let w := f.encode y
      toJson (List.ofFn x.val,t.val,List.ofFn y.val,List.ofFn w.1.val,w.2.val)
    Json.arr #[serial (tagged p c b).emit,toJson ys]
  Json.arr #[toJson ((shortest p c).map Fin.val),
    Json.arr #[serial (baseline p c 0).emit,toJson plain],endpoint false,endpoint true]

def probe (p : CNF) : IO Unit := do
  let xs := (sources p).values
  IO.println (Json.arr #[images p 2 xs,images p 3 xs]).compress

end ClauseTables
