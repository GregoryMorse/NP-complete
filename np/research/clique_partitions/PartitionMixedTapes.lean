import PartitionMixedProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.PartitionMixedTapes
open Lean
open CliquePartitionWords (Instance)
open NumericPrefixPortfolio (Plan Suffix allowed)
open PartitionMixedPortfolio (Key head)
open PartitionMixedProbes (label)
open PartitionNumericProbes (sumFields sackFields partFields)

/-- Large tape-only probes share each CNF across its suffixes and skip
    constructing codecs, which the probes with small witnesses exercise. -/
def tapes {Q : Problem} (p : Instance) (tail : Suffix Q) (start count : Nat) :
    List (Plan Key × Q.Instance) :=
  ((PartitionNumericFrontier.recipes.drop start).take count).flatMap fun key =>
    let cnf := (head p key).formula
    SatMixedRoutes.recipes.map fun recipe => ((key,recipe),(tail.route recipe).map cnf)

theorem tape_eq {Q : Problem} (p : Instance) (tail : Suffix Q) (r : Plan Key) :
    (tail.route r.2).map (head p r.1).formula =
      (NumericPrefixPortfolio.complete (head p) tail r).instanceData := rfl

def report {Q : Problem} (tail : Suffix Q) (fields : Q.Instance → List Json)
    (rows : List (Plan Key × Q.Instance)) : List Json :=
  rows.map fun (r,q) =>
    Json.mkObj [("recipe",toJson (label r)),("instance",toJson (fields q)),
      ("size",toJson (tail.metrics.map (· q))),("words",Json.arr #[])]

def factors (rows : List (Plan Key × PartitionSum.Instance)) : List Json :=
  rows.map fun (r,q) =>
    Json.mkObj [("recipe",toJson (label r)),("factor",toJson (PartitionOrientation.factor q.n)),
      ("words",Json.arr #[])]

def profile (p : Instance) (destination start count : Nat) : IO Unit := do
  let data := match destination with
    | 0 =>
      let tail := CachedDigitColumns.subsetSum
      [("recipes",toJson (report tail sumFields (tapes p tail start count)))]
    | 1 =>
      let tail := CachedDigitColumns.knapsack
      [("recipes",toJson (report tail sackFields (tapes p tail start count)))]
    | _ =>
      let tail := CachedDigitColumns.partition
      let rows := tapes p tail start count
      [("recipes",toJson (report tail partFields rows)),("raw",toJson (factors rows))]
  IO.println (Json.mkObj (("source",PartitionProbes.partitionView.data p)::data)).compress

abbrev Scored := List String × List Nat × Nat

def select (coordinates : Nat) (rows : List Scored) (divisor : Option Nat)
    (mixedOnly : Bool) : List (List String) :=
  let eligible := rows.filter fun (label,_,factor) =>
    allowed divisor factor && (!mixedOnly || label[1]? == some "mixed")
  let metrics := (List.range coordinates).map fun i => fun r : Scored => r.2.1[i]?.getD 0
  (FiniteRouteFrontier.frontier metrics eligible).map Prod.fst

/-- Select across all finished vectors after tape emission has been split
    into batches. The vectors and divisor tags come from the tape probes. -/
def frontiers (coordinates : Nat) (rows : List Scored) (raw : Bool) : IO Unit := do
  let selections := if raw then ([none,some 1,some 2] : List (Option Nat)).map fun d =>
    [select coordinates rows d false,select coordinates rows d true]
    else []
  IO.println (Json.mkObj [("frontier",toJson (select coordinates rows none false)),
    ("mixed",toJson (select coordinates rows none true)),("rawFrontiers",toJson selections)]).compress

end NPFormal.PartitionMixedTapes
