import TileRoutes
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal Lean
def sources (p : Input) : Enumeration (Solutions NumericRoutes.threeSatProblem p) :=
  (FiniteModels.filterEnumeration (CanonicalColumns.columns p.val.n) (SatSubsetSum.satTruth p.val)).map
    ((WitnessEquiv.refl (Fin p.val.n → Bool)).restrict _ _ (PalomarBridge.satisfied_iff_all p.val)).symm

def serial (p : IndexedExactCover.Instance) : Json :=
  let v := measure p
  let rs := (List.finRange p.rows).map fun i =>
    ((List.finRange p.elements).filter (p.has i)).map Fin.val
  Json.arr #[toJson [v.rows,v.cols,v.marks],toJson rs]

def images (p : Input) : Json :=
  let xs := (sources p).values
  let pairs := xs.map fun x =>
    let w := push p false false x.val false
    toJson (List.ofFn x.val,List.ofFn w,List.ofFn (pull p false false w))
  let a := exactReduction.witnesses p
  let exacts := xs.map fun x =>
    let y := a.encode x
    toJson (List.ofFn x.val,List.ofFn y.val,List.ofFn (a.decode y).val)
  let b := twice.witnesses p
  let tags := xs.flatMap fun x => (List.finRange 2).map fun t =>
    let y := b.decode (x,t)
    let w := b.encode y
    toJson (List.ofFn x.val,t.val,List.ofFn y.val,List.ofFn w.1.val,w.2.val)
  Json.arr #[Json.arr #[serial (solve.map p),toJson pairs],
    Json.arr #[serial (exactReduction.map p),toJson exacts],
    Json.arr #[serial (twice.map p),toJson tags]]

def probe (p : Input) : IO Unit := IO.println (images p).compress
end CoverTiles
