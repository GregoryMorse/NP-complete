import TourEdgeWitnesses
import SmallDegreeTwo
import SortedTourProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.TourDecoderProbes
open Lean HamiltonianMatrix
open TourEdgeWitnesses (Bits Valid adj)

def decode {g : WeightedTours.Instance} (bits : Bits g.n)
    (valid : Valid g bits) : Json :=
  let w : Solutions TourEdgeWitnesses.problem g := ⟨bits,valid⟩
  let tour := TourEdgeWitnesses.fromMask g w
  let reencoded := TourEdgeWitnesses.toMask g tour
  Json.mkObj [("tour",toJson (Testing.GraphCases.codeOrder (n:=g.n) tour.val.val)),
    ("reencoded",toJson (List.ofFn reencoded.val)),("tour_cost",toJson (WeightedTours.cost g tour.val))]

def record (n b seed budget mask : Nat) (positive : 0<b) : Json :=
  let g := SortedTourProbes.weights n b seed budget positive
  let bits : Bits g.n := fun i => mask.testBit i.val
  let size := decide (3≤g.n)
  let fit := DegreeTwoWeights.edgeCost g (adj bits)
  let degrees := List.ofFn (DegreeTwoWeights.degree (adj bits))
  let frontier := if pos : 0<g.n then
    List.ofFn (BoundedFrontier.rounds (adj bits) ⟨0,pos⟩ (g.n-1))
    else []
  let result := if large : 3≤g.n then
    let active := BoundedFrontier.rounds (adj bits) (zero g.n (by omega)) (g.n-1)
    if two : ∀ v, DegreeTwoWeights.degree (adj bits) v=2 then
      if all : ∀ v, active v=true then
        if bound : fit≤g.budget then
          decode bits ⟨large,two,fun v =>
            (BoundedFrontier.exact_at_bound (adj bits) (TourEdgeWitnesses.symmetric bits) _ v).mp
              (all v),bound⟩
        else Json.null
      else Json.null
    else Json.null
  else Json.null
  Json.mkObj [("n",toJson n),("bits",toJson b),("seed",toJson seed),("budget",toJson budget),
    ("mask",toJson mask),("has_tour_order",toJson size),("degree",toJson degrees),
    ("reachable",toJson frontier),("cost",toJson fit),("inverse",result)]

def replay (n b seed budget limit : Nat) (positive : 0<b) : IO Unit := do
  for mask in List.range limit do
    IO.println (record n b seed budget mask positive).compress

def single (n b seed budget mask : Nat) (positive : 0<b) : IO Unit :=
  IO.println (record n b seed budget mask positive).compress

end NPFormal.TourDecoderProbes
