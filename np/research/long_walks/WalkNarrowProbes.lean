import WalkNarrowFrontier
import PairGuardCheck
import WalkCNFProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.WalkNarrowProbes
open Lean WalkWords
open NumericRouteProbes (dataCNF cnfModels)
open WalkNarrowFrontier (Recipe)

def names : Recipe → String
  | .compact => "compact"
  | .guarded => "guarded"
  | .full => "full"

def vector (f : CNF) : List Nat :=
  WalkNarrowFrontier.metrics.map (fun field => field (OneHotNarrowComparison.ofTape f))

def tagged {W : Type} (f : CNF) (codec : Unit → WitnessEquiv W (Solutions satProblem f))
    (words : List W) (render : W → Json) : Json :=
  let q := CNFIndependentTag.emit f
  let pairs := if words.isEmpty then [] else
    let e := CNFIndependentTag.lift f (codec ())
    words.flatMap (fun w => [false,true].map fun b =>
      let dest := e.encode (w,b)
      let back := e.decode dest
      Json.arr #[render w,toJson b,toJson (List.ofFn dest.val),render back.1,toJson back.2])
  Json.mkObj [("target",dataCNF q),("size",toJson (vector q)),("pairs",toJson pairs)]

def dispatched (cyclic : Bool) : Recipe → ParsimoniousReduction (boundedProblem cyclic) NumericRoutes.threeSatProblem
  | .compact => WalkDispatch.three cyclic true
  | .guarded => WalkGuardedPrefix.route cyclic
  | .full => (WalkDispatch.sat cyclic false).trans TypedCNF.exactPrefix

def profile (cyclic : Bool) (n mask k witnessOrder : Nat) : IO Unit := do
  let g := WalkCNFProbes.input n mask k
  let raw := WalkDispatch.build g cyclic false false
  let ws := if small : 0<n ∧ n≤witnessOrder then WalkCNFProbes.words g cyclic small.1 else []
  let built := WalkNarrowFrontier.recipes.map fun recipe =>
    let reduction := dispatched cyclic recipe
    let formula := (reduction.map g).val
    let exact := if ws.isEmpty then
      Json.mkObj [("target",dataCNF formula),("witnesses",Json.arr #[])]
      else WalkCNFProbes.profile g cyclic formula (reduction.witnesses g) ws
    (recipe,formula,Json.mkObj [
      ("recipe",toJson (names recipe)),("size",toJson (vector formula)),
      ("exact",exact),
      ("tagged",tagged formula (fun _ => reduction.witnesses g) ws (WalkCNFProbes.code ∘ Subtype.val))])
  let audit := if large : 2≤n then
    if fits : minimum g cyclic≤n then
      if raw.branch=.live then
        let p : WalkLiveCNF.Live cyclic := ⟨g,large,fits⟩
        let scored := built.map fun (r,f,_) => (r,OneHotNarrowComparison.ofTape f)
        let winners := FiniteRouteFrontier.after WalkNarrowFrontier.metrics Prod.snd scored
        Json.arr #[toJson (WalkNarrowFrontier.excess p),toJson (WalkNarrowFrontier.gap p),
          toJson (winners.map (names ∘ Prod.fst))]
      else Json.null
    else Json.null
  else Json.null
  IO.println (Json.mkObj [("menu",toJson (built.map fun (_,_,row) => row)),
    ("raw",dataCNF raw.formula),("pairGuard",toJson (PairGuardCheck.check raw.formula)),("live",audit)]).compress

def guard (p : CNF) : IO Unit := do
  let packet := if exact : PairGuardCheck.check p=true then
    let e := GuardedDecisionPrefix.asExact p (PairGuardCheck.sound p exact)
    let out := (TypedCNF.decisionPrefix.map p).val
    let ws := (List.finRange (2^p.n)).filterMap fun j =>
      let a := (BitCodes.equivalence p.n).decode j
      if sat : SatSubsetSum.satTruth p a=true then some ((cnfModels p).decode ⟨a,sat⟩) else none
    let rows := ws.map fun w =>
      let q := e.encode w
      [List.ofFn w.val,List.ofFn q.val,List.ofFn (e.decode q).val]
    Json.mkObj [("guard",toJson true),("target",dataCNF out),("pairs",toJson rows)]
  else Json.mkObj [("guard",toJson false)]
  IO.println packet.compress

end NPFormal.WalkNarrowProbes
