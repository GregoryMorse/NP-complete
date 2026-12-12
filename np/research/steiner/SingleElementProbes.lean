import SingleElementFibers
import SteinerProbes

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SingleElementProbes
open Lean SingleElementFibers ExactCoverRouteProbes

def oneProfile (t : Nat) (mask : Nat) : Json :=
  let populated : Fin t → Bool := fun i => mask.testBit i.val
  let p := cover t populated
  let q := SteinerBridge.withPenalty p 0
  let codec := productTags t populated
  let rows := (coverView.models p).flatMap (fun src =>
    (List.finRange (factor populated)).map (fun tag =>
      let out := codec.decode (src, tag)
      let original := codec.encode out
      [BitCodes.encode t src.val, tag.val, SteinerProbes.codeWord p out.val,
       BitCodes.encode t original.1.val, original.2.val]))
  Json.mkObj [("source",data p),("target",SteinerProbes.data q),
    ("factor",toJson (factor populated)),("pairs",toJson rows)]

def profiles : List Json := (List.range 6).flatMap fun t =>
  (List.range (2 ^ t)).map (oneProfile t)

end NPFormal.SingleElementProbes
