import NPFormal.Testing.TableFixtureInput
import NPFormal.Testing.GraphRouteProbes
import NPFormal.Testing.SubsetCases
import NPFormal.GraphMap.GraphMapTables
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

namespace NPFormal.CSPRouteProbes
open Lean ReductionRoute FiniteDomainTables TypedGraphRoutes

structure View (P : Problem) where
  samples : List P.Instance
  data : P.Instance → Json
  worlds : P.Instance → Nat
  models : (p : P.Instance) → List (Solutions P p)
  word : (p : P.Instance) → Solutions P p → Json

def ofBoolean {P : Problem} (v : NumericRouteProbes.View P) : View P where
  samples := v.samples
  data := v.data
  worlds p := 2^(v.width p)
  models p := (List.finRange (2^(v.width p))).filterMap (fun u =>
    let w := (BitCodes.equivalence (v.width p)).decode u
    if h : v.accepts p w=true then some ((v.models p).decode ⟨w,h⟩) else none)
  word p w := toJson (BitCodes.encode (v.width p) ((v.models p).encode w).val)

def graphData (g : HamiltonianEncoding.Instance) : Json := Json.mkObj [
  ("n",toJson g.n),("directed",toJson g.directed),
  ("edges",toJson (((Testing.GraphCases.positions g.n g.directed).filter
    (fun p => g.adjacent p.1 p.2)).map (fun p => (p.1.val,p.2.val))))]

def graphView (directed : Bool) : View (cycleProblem directed) where
  samples := (GraphRouteProbes.cases directed).map (fun (n,mask) =>
    ⟨Testing.GraphCases.graph n directed mask,rfl⟩)
  data g := graphData g.val
  worlds g := g.val.n^g.val.n
  models p :=
    let g := p.val
    (List.range (g.n^g.n)).filterMap (fun i =>
      let w := Testing.GraphCases.orders g.n i
      let _ := Testing.GraphCases.bijDecision w
      if bij : PermutationMatrix.Bijection g.n w then
        let p : PermutationMatrix.Permutation g.n := ⟨w,bij⟩
        let _ := Testing.GraphCases.acceptDecision g p
        if good : HamiltonianEncoding.accepts g p then some ⟨p,good⟩ else none
      else none)
  word _ w := toJson (Testing.GraphCases.codeOrder w.val.val)

def subsetCases : List (Nat × Nat × Int) :=
  [(0,0,0),(0,0,-1),(2,1,0),(2,0,0),(2,1,1),(2,0,2)]

def subsetView (kind : SubsetDuality.Kind) : View (SubsetDuality.problem kind) :=
  ofBoolean {
    width p := p.graph.n
    accepts p w := @decide (SubsetDuality.valid kind p w) (Testing.SubsetCases.validDecision kind p w)
    models p := (WitnessEquiv.refl (Fin p.graph.n → Bool)).restrict _ _ (fun w => by
      letI := Testing.SubsetCases.validDecision kind p w
      change SubsetDuality.valid kind p w ↔ decide (SubsetDuality.valid kind p w)=true
      exact ⟨fun accepted => decide_eq_true accepted,of_decide_eq_true⟩)
    data p := Json.mkObj [("n",toJson p.graph.n),("bound",toJson p.bound),
      ("edges",toJson ((PermutationMatrix.pairs p.graph.n).filter (fun pair => p.graph.adjacent pair.1 pair.2)
        |>.map (fun pair => (pair.1.val,pair.2.val))))]
    samples := subsetCases.map (fun (n,mask,cap) =>
      ⟨Testing.SubsetCases.graph n mask,if SubsetDuality.isCover kind then cap else (n : Int)-cap⟩) }

def graphArcs (n : Nat) (directed : Bool) (adjacent : Fin n → Fin n → Bool) : List (Nat × Nat) :=
  ((Testing.GraphCases.positions n directed).filter (fun e => adjacent e.1 e.2)).map
    (fun e => (e.1.val,e.2.val))

def mappingData (p : GraphMapData.Instance) : Json :=
  Json.mkObj [("directed",toJson p.directed),
    ("pattern",toJson (p.sources, graphArcs p.sources p.directed p.pattern)),
    ("host",toJson (p.targets, graphArcs p.targets p.directed p.host))]

theorem mask_simple (n mask : Nat) (directed : Bool) :
    GraphMapBits.Simple directed (Testing.GraphCases.graph n directed mask).adjacent :=
  ⟨fun i => by
    change Fin n at i
    simp [Testing.GraphCases.graph],
    fun undirected a b => undirected.symm ▸ Testing.GraphCases.graph_symmetric n mask a b⟩

def graphMapCase (directed : Bool) (n patMask h hostMask : Nat) : GraphMapData.Instance :=
  ⟨n,h,directed,(Testing.GraphCases.graph n directed patMask).adjacent,
    (Testing.GraphCases.graph h directed hostMask).adjacent,
    mask_simple n patMask directed,mask_simple h hostMask directed⟩

def mapSamples : List GraphMapData.Instance :=
  [graphMapCase false 0 0 0 0,graphMapCase false 1 0 0 0,
   graphMapCase false 1 0 2 0,graphMapCase false 2 0 2 1,
   graphMapCase false 2 1 3 3,graphMapCase true 2 1 2 2,
   graphMapCase true 2 3 2 1,graphMapCase true 3 1 2 3]

def mappingView (mode : GraphMapRelations.Mode) : View (GraphMapData.problem mode) where
  samples := mapSamples
  data := mappingData
  worlds p := p.targets^p.sources
  models p := (GraphMapData.enumerate mode p).values
  word p w := toJson (List.ofFn (fun i : Fin p.sources => (w.val i).val))

def tableData (p : Instance) : Json := Json.mkObj [
  ("domains",toJson (List.ofFn p.domain)),
  ("tables",toJson (p.tables.map (fun t => (t.scope.map Fin.val,t.tuples))))]

def sampleTables : List TableFixtureInput.Payload :=
  [([],[]), ([],[([],[])]), ([[4,9]],[]), ([[5,20]],[([0],[[20]])]), ([[]],[])]

def finiteSamples : Except String (List CSPCNF.finiteProblem.Instance) :=
  sampleTables.mapM TableFixtureInput.parseTyped

def binarySamples : Except String (List CSPCNF.binaryProblem.Instance) := do
  let finite ← finiteSamples
  finite.mapM TableFixtureInput.asBinary

def tableView {P : Problem} (samples : List P.Instance) (unwrap : P.Instance → Instance)
    (asCSP : ∀ p,WitnessEquiv (Solutions P p) (Solutions problem (unwrap p))) : View P where
  samples := samples
  data p := tableData (unwrap p)
  worlds p := PrivateBlocks.product (unwrap p).n (fun i => ((unwrap p).domain i).length)
  models p := ((enumerate (unwrap p)).values).map (asCSP p).decode
  word p w := toJson (List.ofFn ((asCSP p).encode w).val)

def finiteView (samples : List CSPCNF.finiteProblem.Instance) : View CSPCNF.finiteProblem :=
  tableView samples (fun p => p.val.val) (fun _ => WitnessEquiv.refl _)

def binaryView (samples : List CSPCNF.binaryProblem.Instance) : View CSPCNF.binaryProblem :=
  tableView samples (fun p => p.val.val.val) (fun _ => WitnessEquiv.refl _)

private def probe {P Q : Problem} (identifier : String) (route : Route P Q)
    (one : ∀ p,(factorTrace route p).prod=1) (source : View P) (target : View Q)
    (p : P.Instance) : Json :=
  let q := evaluate route p
  let coding := exactWitnesses route p (one p)
  let sourceRows := (source.models p).map (fun a =>
    let lifted := coding.encode a
    Json.arr #[source.word p a,target.word q lifted,source.word p (coding.decode lifted)])
  let capacity := target.worlds q
  let complete : Bool := decide (capacity≤256)
  let targetRows := if complete then (target.models q).map (fun b =>
    let original := coding.decode b
    Json.arr #[target.word q b,source.word p original,target.word q (coding.encode original)])
    else []
  Json.mkObj [("route",toJson identifier),("source",source.data p),("target",target.data q),
    ("factors",toJson (factorTrace route p)),("source_worlds",toJson (source.worlds p)),
    ("target_worlds",toJson (if complete then capacity else 0)),("complete",toJson complete),
    ("forward",toJson sourceRows),("reverse",toJson targetRows)]

def probes {P Q : Problem} (identifier : String) (route : Route P Q)
    (one : ∀ p,(factorTrace route p).prod=1) (source : View P) (target : View Q) : IO Unit := do
  let out ← IO.getStdout
  for p in source.samples do
    out.putStrLn (probe identifier route one source target p).compress
    out.flush

end NPFormal.CSPRouteProbes
