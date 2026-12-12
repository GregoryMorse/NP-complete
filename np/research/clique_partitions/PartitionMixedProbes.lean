import PartitionMixedPortfolio
import PartitionNumericProbes
import CachedDigitColumns
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.PartitionMixedProbes
open Lean
open CliquePartitionWords (Instance problem)
open NumericPrefixPortfolio (Plan Suffix Candidate allowed)
open PartitionMixedPortfolio
open PartitionNumericProbes (bits sumFields sackFields partFields)

def label (r : Plan Key) : List String :=
  [PartitionNumericProbes.label r.1,SatMixedProbesName r.2]
where
  SatMixedProbesName : SatMixedRoutes.Recipe → String
    | .uniform => "uniform"
    | .mixed => "mixed"

def mixed {R : Type} (r : Plan R) : Bool :=
  match r.2 with | .uniform => false | .mixed => true

def doc {Q : Problem} (p : Instance) (originals : List (Solutions problem p))
    (tail : Suffix Q) (fields : Q.Instance → List Json)
    (mask : (q : Q.Instance) → Solutions Q q → Json)
    (entry : Plan Key × Candidate (Solutions problem p) Q) : Json :=
  let view := PartitionProbes.partitionView
  let (r,c) := entry
  let out := c.instanceData
  let words := originals.map fun w =>
    let b := c.codecs.encode w
    Json.arr #[view.word p w,mask out b,view.word p (c.codecs.decode b)]
  Json.mkObj [("recipe",toJson (label r)),("instance",toJson (fields out)),
    ("size",toJson (tail.metrics.map (· out))),("words",toJson words)]

def rawDoc (p : Instance) (originals : List (Solutions problem p))
    (entry : Plan Key × Candidate (Solutions problem p) PartitionSum.problem) : Json :=
  let view := PartitionProbes.partitionView
  let (r,c) := entry
  let factor := PartitionOrientation.factor c.instanceData.n
  let codec := NumericPrefixPortfolio.oriented c
  let words := originals.flatMap fun w => (List.finRange factor).map fun tag =>
    let b := codec.encode (w,tag)
    let back := codec.decode b
    Json.arr #[view.word p w,toJson tag.val,bits b.val,view.word p back.1,toJson back.2.val]
  Json.mkObj [("recipe",toJson (label r)),("factor",toJson factor),("words",toJson words)]

def selection {p : Instance} {Q : Problem} (tail : Suffix Q) (entries : List (Plan Key × Candidate (Solutions problem p) Q))
    (mixedOnly : Bool) : List (List String) :=
  let menu := if mixedOnly then entries.filter (mixed ∘ Prod.fst) else entries
  let compiled := FiniteRouteFrontier.after tail.metrics (·.2.instanceData) menu
  compiled.map (label ∘ Prod.fst)

def report {Q : Problem} (p : Instance) (originals : List (Solutions problem p))
    (tail : Suffix Q) (fields : Q.Instance → List Json)
    (mask : (q : Q.Instance) → Solutions Q q → Json)
    (entries : List (Plan Key × Candidate (Solutions problem p) Q)) : Json :=
  Json.mkObj [("recipes",toJson (entries.map (doc p originals tail fields mask))),
    ("frontier",toJson (selection tail entries false)),("mixed",toJson (selection tail entries true))]

def completed {Q : Problem} (p : Instance) (tail : Suffix Q) :
    List (Plan Key × Candidate (Solutions problem p) Q) :=
  PartitionNumericFrontier.recipes.flatMap fun key =>
    let pre := head p key
    SatMixedRoutes.recipes.map fun recipe =>
      ((key,recipe),NumericPrefixPortfolio.withSuffix pre (tail.route recipe))

def rawMenu {W : Type} (entries : List (Plan Key × Candidate W PartitionSum.problem)) (factor : Option Nat) :
    List (Plan Key × Candidate W PartitionSum.problem) :=
  entries.filter (fun c => allowed factor (PartitionOrientation.factor c.2.instanceData.n))

def profile (p : Instance) (destination witnessLimit : Nat) : IO Unit := do
  let view := PartitionProbes.partitionView
  let originals := if witnessLimit=0 then [] else (view.models p).take witnessLimit
  let data := match destination with
    | 0 =>
      let tail := CachedDigitColumns.subsetSum
      [("target",report p originals tail sumFields (fun _ w => bits w.val) (completed p tail))]
    | 1 =>
      let tail := CachedDigitColumns.knapsack
      [("target",report p originals tail sackFields (fun _ w => bits w.val) (completed p tail))]
    | _ =>
      let tail := CachedDigitColumns.partition
      let entries := completed p tail
      let factors := ([none,some 1,some 2] : List (Option Nat)).map fun d =>
        [selection tail (rawMenu entries d) false,selection tail (rawMenu entries d) true]
      [("target",report p originals tail partFields (fun _ w => bits w.val) entries),
        ("raw",toJson (entries.map (rawDoc p originals))),("rawFrontiers",toJson factors)]
  IO.println (Json.mkObj (("source",view.data p)::data)).compress

end NPFormal.PartitionMixedProbes
