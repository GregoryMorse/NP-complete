import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CountedRouteRoundtrips
open Lean CSPRouteProbes ReductionRoute

def replay {P Q : Problem} (id : String) (route : Route P Q) (source : View P) : IO Unit := do
  for p in source.samples do
    let codec := witnessed route p
    let factors := factorTrace route p
    let originals := source.models p
    let tags := List.finRange factors.prod
    let inverses := originals.all (fun w => tags.all fun tag =>
      let back := codec.encode (codec.decode (w,tag))
      source.word p back.1 == source.word p w && back.2.val == tag.val)
    IO.println (Json.mkObj [("route",toJson id),("factors",toJson factors),("originals",toJson originals.length),
      ("tags",toJson tags.length),("inverses",toJson inverses)]).compress

end NPFormal.CountedRouteRoundtrips
