import TourCNF
import SortedTourProbes
import RawColorProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.TourCNFProbes
open Lean CSPRouteProbes PermutationMatrix

def packet (g : WeightedTours.Instance) : Json :=
  Json.mkObj [("n",toJson g.n),("weights",toJson (List.ofFn fun u => List.ofFn (g.weight u))),
    ("budget",toJson g.budget),("weight_bits",toJson g.weightBits),("budget_bits",toJson g.budgetBits)]

def solution (g : WeightedTours.Instance) (p : Permutation g.n) : Option (Solutions WeightedTours.problem g) :=
  letI := Testing.TourCases.acceptDecision g p
  if h : WeightedTours.accepts g p then some ⟨p,h⟩ else none

def order (g : WeightedTours.Instance) (code : Nat) : Option (Solutions WeightedTours.problem g) :=
  let word := Testing.GraphCases.orders g.n code
  letI := Testing.GraphCases.bijDecision word
  if bijective : Bijection g.n word then solution g ⟨word,bijective⟩ else none

def all (g : WeightedTours.Instance) : List (Solutions WeightedTours.problem g) :=
  (SortedTourProbes.permutations g.n).filterMap (solution g)

def tour (g : WeightedTours.Instance) (w : Solutions WeightedTours.problem g) : Json :=
  toJson (Testing.GraphCases.codeOrder (n:=g.n) w.val.val)

def view (xs : List WeightedTours.Instance) : View WeightedTours.problem where
  samples := xs
  data := packet
  worlds g := g.n^g.n
  models := all
  word := tour

def replay (id : String) (narrow : Bool) (g : WeightedTours.Instance) (samples : Option (List Nat)) : IO Unit := do
  let build := TourCNF.compile g narrow
  let source := match samples with
    | none => all g
    | some codes => codes.filterMap (order g)
  let witness := source.map fun x =>
    let dest := build.witnesses.encode x
    Json.arr #[tour g x,toJson (List.ofFn dest.val),tour g (build.witnesses.decode dest)]
  IO.println (Json.mkObj [("id",toJson id),("source",packet g),
    ("target",NumericRouteProbes.dataCNF build.formula),("witnesses",toJson witness)]).compress

end NPFormal.TourCNFProbes
