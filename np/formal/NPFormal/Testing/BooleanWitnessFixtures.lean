import Lean.Data.Json
import NPFormal.BitCodes
import NPFormal.EncodingBounds
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.Testing.BooleanWitnessFixtures
open Lean

def bits (n code : Nat) : Fin n → Bool := fun i => code.testBit i.val
def values {n : Nat} (w : Fin n → Bool) : List Bool := (List.finRange n).map w

/-- Execute actual typed inverse maps for an arbitrary Boolean target relation. -/
def emit {A : Type} {n : Nat} (metadata : List (String × Json))
    (truth : (Fin n → Bool) → Bool)
    (e : WitnessEquiv A {w : Fin n → Bool // truth w=true})
    (inputs : Enumeration A) (describe : A → Json) (forward : Array Json) : IO Unit := do
  let sources := inputs.values.map (fun source =>
    Json.mkObj [("source",describe source),("image",toJson (values (e.encode source).val)),
      ("source_back",describe (e.decode (e.encode source)))])
  let mut targets : Array Json := #[]
  for code in List.range (2^n) do
    let w := bits n code
    let mut fields := [("u",toJson code),("accepted",toJson (truth w))]
    if good : truth w=true then
      let target := (⟨w,good⟩ : {w : Fin n → Bool // truth w=true})
      let source := e.decode target
      fields := fields++[("decoded",describe source),("target_back",toJson (values (e.encode source).val))]
    targets := targets.push (Json.mkObj fields)
  IO.println (Json.mkObj (metadata++[("forward",Json.arr forward),("sources",toJson sources),
    ("targets",Json.arr targets)])).compress

end NPFormal.Testing.BooleanWitnessFixtures
