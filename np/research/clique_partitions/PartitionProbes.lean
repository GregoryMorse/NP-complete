import CliquePartitionCosts
import PartitionDomains
import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.PartitionProbes
open Lean CSPRouteProbes ReductionRoute CliquePartitionWords

def graphEdges (g : SymmetricGraphs.Instance) : List (Nat × Nat) :=
  (FiniteGraphCounts.edges g.adjacent).map (fun (u,v) => (u.val,v.val))

def instanceData (g : SymmetricGraphs.Instance) (k : Int) : Json :=
  Json.mkObj [("n",toJson g.n),("bound",toJson k),("edges",toJson (graphEdges g))]

def growing {n : Nat} (w : Word n) : Decidable (Growth w) :=
  decidable_of_iff (∀ i (c : Fin (w i)), ∃ j : Fin n,j.val<i.val ∧ w j=c.val) <|
    ⟨fun h i c low => h i ⟨c,low⟩,fun h i c => h i c.val c.isLt⟩

def partitionDecision (p : CliquePartitionWords.Instance) (w : Word p.graph.n) :
    Decidable (valid p w) := by
  letI : Decidable (Growth w) := growing w
  unfold valid Bounded Compatible
  infer_instance

def colorDecision (p : Coloring) (w : Word p.graph.n) : Decidable (colorValid p w) := by
  letI : Decidable (Growth w) := growing w
  unfold colorValid Bounded Proper
  infer_instance

def wordOf {n : Nat} (base code : Nat) : Word n :=
  fun i => (code/base^i.val)%base

def partitionCap (p : CliquePartitionWords.Instance) : Nat := min p.graph.n p.bound.toNat
def colorCap (p : Coloring) : Nat := min p.graph.n p.colors

def partitionView (samples : List CliquePartitionWords.Instance := []) : View problem where
  samples := samples
  data p := instanceData p.graph p.bound
  worlds p := (partitionCap p)^p.graph.n
  models p := (List.range ((partitionCap p)^p.graph.n)).filterMap (fun code =>
    let word : Word p.graph.n := wordOf (partitionCap p) code
    letI := partitionDecision p word
    if ok : valid p word then some ⟨word,ok⟩ else none)
  word _ w := toJson (List.ofFn w.val)

def colorModels (p : Coloring) : List (Solutions colorProblem p) :=
  (List.range ((colorCap p)^p.graph.n)).filterMap (fun code =>
    let word : Word p.graph.n := wordOf (colorCap p) code
    letI := colorDecision p word
    if ok : colorValid p word then some ⟨word,ok⟩ else none)

def colorView (samples : List Coloring := []) : View colorProblem where
  samples := samples
  data p := instanceData p.graph p.colors
  worlds p := (colorCap p)^p.graph.n
  models := colorModels
  word _ w := toJson (List.ofFn w.val)

def threeView (samples : List ColorTableBridge.Graph := []) : View PalettePermutations.normalizedProblem where
  samples := samples
  data p := instanceData (SatCliquePartitions.listed p) 3
  worlds p := (min 3 p.n)^p.n
  models p := (colorModels (SatCliquePartitions.listedColoring p)).map
    (SatCliquePartitions.paletteView.witnesses p).decode
  word _ w := toJson (List.ofFn (fun i => (w.val i).val))

def listedInput (n : Nat) (edges : List (Fin n × Fin n))
    (forward : edges.all (fun e => e.1.val<e.2.val)=true) (unique : edges.Nodup) :
    ColorTableBridge.Graph :=
  ⟨n,edges,fun e h => of_decide_eq_true (List.all_eq_true.mp forward e h),unique⟩

def edgeCount (matchFree : Bool) (f : CNF) : Nat :=
  if []∈f.clauses then 0
  else if SatCliquePartitions.useMatching matchFree f then f.n
  else
    let g := PalettePermutations.normalizedSat.map f
    g.n*(g.n-1)/2-g.edges.length

def probes {P A : Problem} (id : String) (matchFree : Bool) (edgeCap witnessCap : Nat) (path : Route P problem)
    (one : ∀ a,(factorTrace path a).prod=1) (prefixRoute : Route P A) (asCNF : A.Instance → CNF)
    (source : View P) : IO Unit := do
  for p in source.samples do
    let cnf := asCNF (evaluate prefixRoute p)
    let clean := PartitionNormalize.output cnf
    let target := evaluate path p
    let n := target.graph.n
    let e := exactWitnesses path p (one p)
    let pairs := if n≤witnessCap then (source.models p).map (fun w =>
      let out := e.encode w
      Json.arr #[source.word p w,toJson (List.ofFn out.val),source.word p (e.decode out)]) else []
    let edges := if n≤edgeCap then toJson (graphEdges target.graph) else Json.null
    IO.println (Json.mkObj [("route",toJson id),("source",source.data p),("factors",toJson (factorTrace path p)),
      ("cnf",NumericRouteProbes.dataCNF cnf),("normalized",NumericRouteProbes.dataCNF clean),
      ("n",toJson n),("bound",toJson target.bound),("m",toJson (edgeCount matchFree clean)),
      ("edges",edges),("witnesses",toJson pairs)]).compress

def binaryRows (domains : List Nat) : IO Unit := do
  for d in domains do
    let b := PartitionDomains.bits d
    let codec := PartitionDomains.bitCodec d
    let words := (List.finRange d).map (fun i =>
      let a := codec.encode i
      (List.ofFn a.val,(codec.decode a).val))
    IO.println (Json.mkObj [("labels",toJson d),("bits",toJson b),("words",toJson words)]).compress

def strictMatchings (orders : List Nat) : IO Unit := do
  for n in orders do
    let p := MatchingPartitions.target (n+1)
    let codec := CliquePartitionCosts.strict_witnesses n
    let words := (List.finRange (2^n)).flatMap (fun i => (List.finRange 2).map (fun tag =>
      let w := codec.decode ((BitCodes.equivalence n).decode i,tag)
      let (back,j) := codec.encode w
      Json.arr #[toJson (List.ofFn back),toJson j.val,toJson (List.ofFn w.val)]))
    IO.println (Json.mkObj [("instance",instanceData p.graph p.bound),("words",toJson words)]).compress

end NPFormal.PartitionProbes
