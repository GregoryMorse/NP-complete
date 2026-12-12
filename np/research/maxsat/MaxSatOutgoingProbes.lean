import MaxSatCNFBounds
import MaxSatProbes
import RawColorProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.MaxSatOutgoingProbes
open Lean CSPRouteProbes MaxSatBridge

def soft (cases : List Threshold) : View maxsatProblem :=
  {MaxSatProbes.softView with samples := cases}

def weighted (cases : List Weighted) : View weightedProblem :=
  {MaxSatProbes.weightedView with samples := cases}

def profile {P : Problem} (id : String) (view : View P) (p : P.Instance) (narrow : Bool)
    (build : MaxSatCNF.Result (Solutions P p) narrow) : IO Unit := do
  let pairs := (view.models p).map (fun w =>
    let dest := build.witnesses.encode w
    Json.arr #[view.word p w,toJson (List.ofFn dest.val),view.word p (build.witnesses.decode dest)])
  IO.println (Json.mkObj [("id",toJson id),("source",view.data p),
    ("target",NumericRouteProbes.dataCNF build.formula),("witnesses",toJson pairs)]).compress

def softDirect (id : String) (narrow : Bool) (cases : List Threshold) : IO Unit := do
  for p in cases do
    profile id (soft []) p narrow (MaxSatCNF.unweightedBuild p narrow)

def weightedDirect (id : String) (narrow : Bool) (cases : List Weighted) : IO Unit := do
  for p in cases do
    profile id (weighted []) p narrow (MaxSatCNF.weightedBuild p narrow)

def tagged (n : Nat) : IO Unit := do
  let p : Threshold := ⟨⟨n,[]⟩,-3⟩
  let view := soft []
  let codec := MaxSatCNFBounds.twoCode p (Int.le_of_lt (by decide : -3 < (0 : Int)))
  let pairs := (view.models p).flatMap (fun w => (List.finRange 2).map fun i =>
    let y := codec.encode (w,i)
    let (a,j) := codec.decode y
    Json.arr #[view.word p w,toJson i.val,toJson (List.ofFn y.val),view.word p a,toJson j.val])
  IO.println (Json.mkObj [("source",view.data p),
    ("target",NumericRouteProbes.dataCNF (MaxSatCNF.cube (n+1))),("witnesses",toJson pairs)]).compress

end NPFormal.MaxSatOutgoingProbes
