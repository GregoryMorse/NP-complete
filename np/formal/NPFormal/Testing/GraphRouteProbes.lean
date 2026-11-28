import NPFormal.Hamiltonian.TypedGraphRoutes
import NPFormal.Testing.GraphCases
import NPFormal.Testing.NumericRouteProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

namespace NPFormal.GraphRouteProbes
open Lean ReductionRoute TypedGraphRoutes NumericRouteProbes
open PermutationMatrix Testing.GraphCases

def cases (directed : Bool) : List (Nat × Nat) :=
  [(0,0),(1,0),(2,0),(2,2^(positions 2 directed).length-1),
    (3,0),(3,2^(positions 3 directed).length-1)]

private def probe {P Q : Problem} (identifier : String) (route : Route P Q)
    (target : View Q) (g : HamiltonianEncoding.Instance) (mask : Nat) (source : P.Instance)
    (bridge : WitnessEquiv (Solutions HamiltonianEncoding.problem g) (Solutions P source)) : Json :=
  let q := evaluate route source
  let factor := (factorTrace route source).prod
  let coding := (witnessed route source).trans (bridge.symm.product (WitnessEquiv.refl _))
  let forward := (List.range (g.n^g.n)).flatMap (fun i =>
    let p := orders g.n i
    let _ := bijDecision p
    if bij : Bijection g.n p then
      let permutation : Permutation g.n := ⟨p,bij⟩
      let _ := acceptDecision g permutation
      if valid : HamiltonianEncoding.accepts g permutation then
        let w : Solutions HamiltonianEncoding.problem g := ⟨permutation,valid⟩
        (List.finRange factor).map fun tag =>
          let mapped := coding.decode (w,tag)
          let back := coding.encode mapped
          Json.arr #[toJson (codeOrder p),toJson tag.val,
            toJson (BitCodes.encode _ ((target.models q).encode mapped).val),
            toJson (codeOrder back.1.val.val),toJson back.2.val]
      else []
    else [])
  let reverse := if target.width q≤8 then
    (List.finRange (2^target.width q)).map (fun i =>
      let w := (BitCodes.equivalence (target.width q)).decode i
      if valid : target.accepts q w=true then
        let encoded := coding.encode ((target.models q).decode ⟨w,valid⟩)
        Json.arr #[toJson i.val,toJson (codeOrder encoded.1.val.val),toJson encoded.2.val]
      else Json.arr #[toJson i.val])
    else []
  Json.mkObj [("route",toJson identifier),("n",toJson g.n),("directed",toJson g.directed),
    ("mask",toJson mask),("target",target.data q),("factors",toJson (factorTrace route source)),
    ("source",toJson forward),("target_rows",toJson reverse)]

def exactProbes {Q : Problem} (name : String) (directed : Bool)
    (route : Route (cycleProblem directed) Q) (target : View Q) : IO Unit := do
  let out ← IO.getStdout
  for (n,mask) in cases directed do
    let g := graph n directed mask
    out.putStrLn (probe name route target g mask ⟨g,rfl⟩ (WitnessEquiv.refl _)).compress
    out.flush

private def symmetricGraph (n : Nat) (directed : Bool) (mask : Nat) : HamiltonianVariants.Instance :=
  ⟨graph n directed mask,by
    intro notDirected
    cases directed
    · exact graph_symmetric n mask
    · contradiction⟩

private def orbitProbes (name : String) (directed root : Bool) : IO Unit := do
  let out ← IO.getStdout
  for (n,mask) in cases directed do
    let g := symmetricGraph n directed mask
    out.putStrLn (probe name (traversalSum root) sum g.graph mask g (WitnessEquiv.refl _)).compress
    out.flush

def traversalProbes : IO Unit := do
  orbitProbes "H01D-dhc-3sat" true false
  orbitProbes "H01D-uhc-3sat" false true
  orbitProbes "H01U-uhc-3sat" false false

end NPFormal.GraphRouteProbes
