import NaeSizes
import TripleProbes

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.UniformNaeProbes
open Lean CSPRouteProbes ReductionRoute

def probes {P Q : Problem} (identifier : String) (route : Route P Q)
    (source : View P) (target : View Q) : IO Unit := do
  for p in source.samples do
    let q := evaluate route p
    let codec := witnessed route p
    let tags := List.finRange (factorTrace route p).prod
    let forward := (source.models p).flatMap (fun original => tags.map (fun tag =>
      let image := codec.decode (original,tag)
      let back := codec.encode image
      Json.arr #[source.word p original,toJson tag.val,target.word q image,
        source.word p back.1,toJson back.2.val]))
    let capacity := target.worlds q
    let completed := decide (capacity ≤ 256)
    let reverse := if completed then (target.models q).map (fun image =>
      let back := codec.encode image
      Json.arr #[target.word q image,source.word p back.1,toJson back.2.val,
        target.word q (codec.decode back)])
      else []
    IO.println (Json.mkObj [
      ("route",toJson identifier), ("source",source.data p), ("target",target.data q),
      ("factors",toJson (factorTrace route p)), ("source_worlds",toJson (source.worlds p)),
      ("target_worlds",toJson (if completed then capacity else 0)), ("complete",toJson completed),
      ("forward",toJson forward), ("reverse",toJson reverse)]).compress

def primitive {P Q : Problem} (identifier : String) (u : UniformReduction P Q)
    (source : View P) (target : View Q) : IO Unit :=
  probes identifier (.cons u (.identity _)) source target

end NPFormal.UniformNaeProbes
