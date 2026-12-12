import WalkDispatch
import WalkSparseMinimum
import WalkCNFProbes
import RawColorProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.WalkDispatchProbes
open Lean CSPRouteProbes WalkWords

def packet (g : WalkWords.Instance) : Json :=
  let edges := (HamiltonianBounds.arcs g.adjacent).filter (fun (u,v) => u.val<v.val)
  Json.mkObj [("n",toJson g.n),("edges",toJson (edges.map fun (u,v) => (u.val,v.val))),
    ("minimum",toJson g.minimum)]

def words (g : WalkWords.Instance) (cyclic : Bool) : List (Solutions (boundedProblem cyclic) g) :=
  if positive : 0<g.n then WalkCNFProbes.words g cyclic positive else []

def pathView (cases : List WalkWords.Instance) : View RegisteredLongestPath.problem where
  samples := cases
  data := packet
  worlds g := g.n^g.n
  models g := (words g false).map (sourcePath.witnesses g).decode
  word _ w := WalkCNFProbes.code w.val

def cycleView (cases : List WalkWords.Instance) : View SpanningLongestCycle.problem where
  samples := cases
  data := packet
  worlds g := g.n^g.n
  models g := (words g true).map (sourceCycle.witnesses g).decode
  word _ w := WalkCNFProbes.code w.val

def partition (n mask : Nat) : IO Unit := do
  let g := WalkCNFProbes.input n mask 0
  let labels := WalkComponents.labels g.adjacent
  IO.println (Json.mkObj [("n",toJson n),("mask",toJson mask),
    ("labels",toJson (List.ofFn fun a => (labels a).val)),
    ("forest",toJson (WalkForestCount.forest g.adjacent labels))]).compress

def direct (id : String) (cyclic narrow compact : Bool) (n mask threshold : Nat) : IO Unit := do
  let g := WalkCNFProbes.input n mask threshold
  let built := WalkDispatch.build g cyclic narrow compact
  IO.println (Json.mkObj [("id",toJson id),("source",packet g),
    ("branch",toJson ((reprStr built.branch).splitOn ".").getLast!),
    ("body",WalkCNFProbes.profile g cyclic built.formula built.codec (words g cyclic))]).compress

def two (width : Nat) : IO Unit := do
  let g : WalkWords.Instance := ⟨2^width,fun _ _ => false,0⟩
  let e := WalkSparseMinimum.twoCode g (Nat.zero_le 1) (fun _ _ => rfl) width rfl
  let pairs := (List.finRange g.n).flatMap (fun v =>
    let w := WalkSingletonCNF.singleton g (Nat.zero_le 1) v
    (List.finRange 2).map (fun i =>
      let output := e.encode (w,i)
      let (back,tag) := e.decode output
      Json.arr #[WalkCNFProbes.code w.val,toJson i.val,toJson (List.ofFn output.val),
        WalkCNFProbes.code back.val,toJson tag.val]))
  IO.println (Json.mkObj [("width",toJson width),("witnesses",toJson pairs),
    ("target",NumericRouteProbes.dataCNF (WalkSparseMinimum.cube (width+1)))]).compress

end NPFormal.WalkDispatchProbes
