import FifteenChoiceProbes
import RankedFifteenKnapsack
import RankedFifteenSum
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.RankedNumericProbes
open Lean
open RankedFifteenBounds (amount)
open FifteenChoiceProbes (pairs)

def ordinals : Problem where
  Instance := Nat
  Witness b := Fin (amount b)
  valid _ _ := True

def rank (b : ordinals.Instance) : WitnessEquiv (Solutions ordinals b) (Fin (amount b)) where
  encode w := w.val
  decode i := ⟨i,True.intro⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def probe (b : Nat) (full : Bool) : IO Unit := do
  let words := FifteenChoiceProbes.sampleWords (P:=ordinals) b (amount b) (rank b) full
  let render (w : Solutions ordinals b) := toJson w.val.val
  let sack := pairs (P:=ordinals) b NumericRouteProbes.knapsack
    (RankedFifteenKnapsack.exact id rank) (RankedFifteenKnapsack.strict id rank)
    (RankedFifteenKnapsack.decision id rank) words render
  let sum (oneBit : Bool) := pairs (P:=ordinals) b NumericRouteProbes.sum
    (RankedFifteenSum.exact oneBit id rank) (RankedFifteenSum.strict oneBit id rank)
    (RankedFifteenSum.decision id rank) words render
  IO.println (Json.mkObj [("exponent",toJson b),("knapsack",sack),
    ("compact",sum false),("one_bit",sum true)]).compress

end NPFormal.RankedNumericProbes
