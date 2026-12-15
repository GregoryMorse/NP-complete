import NormalizedColorCNF
import PartitionProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.NormalizedRouteProbes
open Lean ReductionRoute CSPRouteProbes

/-- A view of a fixed palette must still enumerate restricted-growth words. -/
def fixedView (samples : List SymmetricGraphs.Instance) : View NormalizedColorCNF.fixedThree where
  samples := samples
  data g := PartitionProbes.instanceData g 3
  worlds g := (min 3 g.n)^g.n
  models g := PartitionProbes.colorModels ⟨g,3⟩
  word _ w := toJson (List.ofFn w.val)

/-- Record both counting laws for any route with a checked constant product. -/
theorem countAndDivide {P Q : Problem} (path : Route P Q) (p : P.Instance)
    (k : Nat) (factor : (factorTrace path p).prod=k)
    [BEq (Solutions P p)] [LawfulBEq (Solutions P p)]
    (src : Enumeration (Solutions P p)) (dst : Enumeration (Solutions Q (evaluate path p))) :
    dst.values.length=src.values.length*k ∧ dst.values.length/k=src.values.length := by
  rw [← factor]
  exact ⟨counted path p src dst, recover path p src dst⟩

/-- Exercise the entire typed path for every input word and every tag.
    Return the words as well as the tags for independent enumeration in Python. -/
def replay {P Q : Problem} (id : String) (path : Route P Q) (v : View P) : IO Unit := do
  for p in v.samples do
    let eq := witnessed path p
    let trace := factorTrace path p
    let tags := List.finRange trace.prod
    let pairs := (v.models p).flatMap (fun w => tags.map (fun t =>
      let restored := eq.encode (eq.decode (w,t))
      Json.arr #[v.word p w,toJson t.val,v.word p restored.1,toJson restored.2.val]))
    IO.println (Json.mkObj [("id",toJson id),("source",v.data p),
      ("factors",toJson trace),("inverse",toJson pairs)]).compress

end NPFormal.NormalizedRouteProbes
