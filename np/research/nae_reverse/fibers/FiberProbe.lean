import FiberCosts
import NPFormal.FiniteModels
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeFibers
open NPFormal

open Lean TripleBridge NaeWitnesses

def sources (f : CNF) : Enumeration (Solutions satProblem f) :=
  (FiniteModels.filterEnumeration (CanonicalColumns.columns f.n) (SatSubsetSum.satTruth f)).map
    ((WitnessEquiv.refl (Fin f.n → Bool)).restrict _ _ (PalomarBridge.satisfied_iff_all f)).symm

def serial (p : Input) : Json :=
  let rows := p.tape.map fun t => t.literals.map fun l => (l.index.val+1,l.positive)
  toJson (p.n,rows)

def images (f : CNF) : Json :=
  let xs := (sources f).values
  let a := (normalized true).witnesses f
  let b := (counted true).witnesses f
  let decisions := xs.map fun x =>
    let y := build true f x.val false
    toJson (List.ofFn x.val,List.ofFn y,List.ofFn (decode true f y))
  let exacts := xs.map fun x =>
    let y := a.encode x
    toJson (List.ofFn x.val,List.ofFn y.val,List.ofFn (a.decode y).val)
  let tags := xs.flatMap fun x => (List.finRange 2).map fun t =>
    let y := b.decode (x,t)
    let w := b.encode y
    toJson (List.ofFn x.val,t.val,List.ofFn y.val,List.ofFn w.1.val,w.2.val)
  Json.arr #[Json.arr #[serial (construct false f),toJson decisions],
    Json.arr #[serial (construct true f),toJson exacts],
    Json.arr #[serial (construct true f),toJson tags]]

def probe (p : CNF) : IO Unit := IO.println (images p).compress
end NaeFibers
