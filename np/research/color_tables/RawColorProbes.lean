import RawColorSizes
import RawColorRank
import PartitionProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.RawColorProbes
open RawColorWords CSPRouteProbes ReductionRoute Lean

def packet (p : RawColorWords.Instance) : Json :=
  PartitionProbes.instanceData p.graph p.palette

instance (p : RawColorWords.Instance) (w : Fin p.graph.n → Nat) : Decidable (accepts p w) := by
  unfold accepts proper
  infer_instance

def words (p : RawColorWords.Instance) : List (Solutions problem p) :=
  (List.range (p.palette^p.graph.n)).filterMap (fun code =>
    let w : Fin p.graph.n → Nat := fun i => (code/p.palette^i.val)%p.palette
    if ok : accepts p w then some ⟨w,ok⟩ else none)

def rawView (inputs : List RawColorWords.Instance) : View problem where
  samples := inputs
  data := packet
  worlds p := p.palette^p.graph.n
  models := words
  word _ w := toJson (List.ofFn w.val)

def threeView (inputs : List SymmetricGraphs.Instance) : View three where
  samples := inputs
  data g := packet ⟨g,3⟩
  worlds g := 3^g.n
  models g := words ⟨g,3⟩
  word _ w := toJson (List.ofFn w.val)

def direct (id : String) (narrow : Bool) (cases : List RawColorWords.Instance) : IO Unit := do
  let view := rawView cases
  for p in cases do
    let built := RawColorCNF.build p narrow
    let pairs := if view.worlds p≤4096 then (view.models p).map (fun w =>
      let out := built.witnesses.encode w
      Json.arr #[view.word p w,toJson (List.ofFn out.val),view.word p (built.witnesses.decode out)])
      else []
    IO.println (Json.mkObj [("id",toJson id),("source",packet p),
      ("target",NumericRouteProbes.dataCNF built.target),("witnesses",toJson pairs)]).compress

def route {P Q : Problem} (id : String) (path : Route P Q)
    (one : ∀ a,(factorTrace path a).prod=1) (view : View P) : IO Unit := do
  for p in view.samples do
    let codec := exactWitnesses path p (one p)
    let pairs := (view.models p).map (fun w =>
      (view.word p w,view.word p (codec.decode (codec.encode w))))
    IO.println (Json.mkObj [("id",toJson id),("source",view.data p),
      ("factors",toJson (factorTrace path p)),("inverse",toJson pairs)]).compress

def reference (p : RawColorWords.Instance) (pos : 0<p.palette) (empty : RawColorCNF.edges p=[])
    (q : Nat) (qPos : 0<q) : IO Unit := do
  let codec := RawColorRank.tagged p pos empty q qPos
  let pairs := (words p).flatMap (fun w => (List.finRange q).map (fun i =>
    let out := codec.encode (w,i)
    let (back,j) := codec.decode out
    Json.arr #[toJson (List.ofFn w.val),toJson i.val,toJson (List.ofFn out.val),
      toJson (List.ofFn back.val),toJson j.val]))
  IO.println (Json.mkObj [("source",packet p),("target",NumericRouteProbes.dataCNF
    (RankedCNF.emit ((p.palette^p.graph.n)*q))),("witnesses",toJson pairs)]).compress

end NPFormal.RawColorProbes
