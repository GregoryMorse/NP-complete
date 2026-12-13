import RankRoutes
import SteinerProbes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverRank
open NPFormal SteinerBridge FiniteRegions

open Lean
def data (q : Network) : Json :=
  let p := q.cover
  let tape := edges p
  let b_w := BinaryWidths.width (rank p)
  let b_B := BinaryWidths.width q.budget
  Json.mkObj [
    ("n_v", toJson (1 + p.rows + p.elements)),
    ("m_e", toJson tape.length),
    ("r", toJson (p.elements + 1)),
    ("B", toJson q.budget),
    ("b_w", toJson b_w),
    ("b_B", toJson b_B),
    ("integer_payload_bits", toJson (tape.length * b_w + b_B)),
    ("witness_bits", toJson tape.length),
    ("edges", toJson (tape.map endpoints)),
    ("terminals", toJson (0 :: (List.finRange p.elements).map (fun e => 1 + p.rows + e.val))),
    ("weights", toJson (tape.map (weight q)))]

def word (p : Cover) (w : Edge p → Bool) := (edges p).map w

def images (p : Cover) : Json :=
  let xs := (allSources p).values
  let pairs := xs.map fun x =>
    let w := encode p x.val
    toJson (List.ofFn x.val,word p w,List.ofFn (project p w))
  let a := exactPath.witnesses p
  let exacts := xs.map fun x =>
    let y := a.encode x
    toJson (List.ofFn x.val,word (exactPath.map p).cover y.val,List.ofFn (a.decode y).val)
  let b := twice.witnesses p
  let tags := xs.flatMap fun x => (List.finRange 2).map fun t =>
    let y := b.decode (x,t)
    let w := b.encode y
    toJson (List.ofFn x.val,t.val,word (twice.map p).cover y.val,List.ofFn w.1.val,w.2.val)
  Json.arr #[Json.arr #[data (solve.map p),toJson pairs],
    Json.arr #[data (exactPath.map p),toJson exacts],
    Json.arr #[data (twice.map p),toJson tags]]

def probe (p : Cover) : IO Unit := IO.println (images p).compress
end CoverRank
