import DeletionRegisteredCompiler
import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionRegisteredProbes
open Lean CSPRouteProbes DeletionRegisteredCompiler
open DeletionCycleSearch (Kind slots)

def kindName : Kind → String
  | .forest => "feedback-vertex-set"
  | .directedVertex => "directed-feedback-vertex-set"
  | .directedArc => "directed-feedback-arc-set"
  | .odd => "odd-cycle-transversal"

def data (kind : Kind) (p : Instance kind) : Json := Json.mkObj [
  ("kind",toJson (kindName kind)), ("n",toJson p.n), ("bound",toJson p.bound),
  ("edges",toJson (p.edges.map (fun (u,v) => [u.val,v.val])))
]

def view (kind : Kind) (samples : List (Instance kind)) : View (problem kind) :=
  ofBoolean {
    samples := samples
    width p := slots p.n p.edges.length kind
    accepts p := decision kind p
    models p := (WitnessEquiv.refl _).restrict _ _ (fun w => (decision_iff kind p w).symm)
    data := data kind
  }

end NPFormal.DeletionRegisteredProbes
