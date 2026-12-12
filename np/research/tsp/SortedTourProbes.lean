import DegreeTwoWeights
import NPFormal.Testing.TourCases
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.SortedTourProbes
open Lean WeightedTours PermutationMatrix HamiltonianMatrix

def weights (n b seed budget : Nat) (positive : 0<b) : WeightedTours.Instance where
  n := n
  weight a c := if a=c then 0 else
    (seed / (2^b)^((pairs n).idxOf (SortedTourMask.key a c))) % (2^b)
  budget := budget
  weightBits := b
  budgetBits := BinaryWidths.width budget
  weightBitsPositive := positive
  budgetBitsPositive := BinaryWidths.positive _
  weightsFit a c := by
    split
    · exact Nat.two_pow_pos _
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  budgetFits := BinaryWidths.fits _
  symmetric a c := by simp [eq_comm,SortedTourMask.key_symm a c]
  diagonal a := by simp

def permutations (n : Nat) : List (Permutation n) :=
  (List.range (n^n)).filterMap fun index =>
    let order := Testing.GraphCases.orders n index
    letI := Testing.GraphCases.bijDecision order
    if h : Bijection n order then some ⟨order,h⟩ else none

def normalized (n : Nat) (large : 3≤n) : List (Permutation n) :=
  (permutations n).filter fun p =>
    p.val (zero n (by omega))==zero n (by omega) &&
      decide ((p.val (first n (by omega))).val<(p.val (last n (by omega))).val)

def record (g : WeightedTours.Instance) (p : Permutation g.n) : Json :=
  let tape := pairs g.n
  let model := SortedTourMask.edges p
  Json.mkObj [("tour",toJson (Testing.GraphCases.codeOrder p.val)),
    ("edges",toJson ((SortedTourMask.selected p).map fun (a,b) => (a.val,b.val))),
    ("word",toJson (tape.map (fun edge => model.contains edge))),
    ("cost",toJson (WeightedTours.cost g p)),
    ("accepted",toJson (@decide (WeightedTours.accepts g p) (Testing.TourCases.acceptDecision g p)))]

def replay (n b seed budget : Nat) (large : 3≤n) (positive : 0<b) : IO Unit := do
  let g := weights n b seed budget positive
  let mass := SortedTourMask.maxMass n b
  IO.println (Json.mkObj [("n",toJson n),("bits",toJson b),("seed",toJson seed),("budget",toJson budget),
    ("mass",toJson mass),("width",toJson (BinaryWidths.width mass)),
    ("rows",toJson ((normalized n large).map (record g)))]).compress

def degree (n b seed mask : Nat) (positive : 0<b) : IO Unit := do
  let g := weights n b seed 0 positive
  let adj := (Testing.GraphCases.graph n false mask).adjacent
  IO.println (Json.mkObj [("n",toJson n),("bits",toJson b),("seed",toJson seed),("mask",toJson mask),
    ("degree",toJson (List.ofFn (DegreeTwoWeights.degree adj))),
    ("edge_count",toJson (FiniteGraphCounts.edges adj).length),
    ("cost",toJson (DegreeTwoWeights.edgeCost g adj))]).compress

end NPFormal.SortedTourProbes
