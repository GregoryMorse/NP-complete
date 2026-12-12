import PathVerifierDivision
import RawColorProbes
import SatCycleSuffixes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.PathVerifierProbes
open Lean CSPRouteProbes PathVerifierRows

def decision (g : Input) (p : PermutationMatrix.Permutation g.graph.n) : Decidable (accepts g p) := by
  unfold accepts PathCycleSemantics.problem PathCycleSemantics.steps PathCycleSemantics.direction
  cases g with
  | mk graph ends => cases ends <;> simp only [atEnds] <;> infer_instance

def words (g : Input) : List (Solutions problem g) :=
  (List.range (g.graph.n^g.graph.n)).filterMap (fun code =>
    let order := Testing.GraphCases.orders g.graph.n code
    letI := Testing.GraphCases.bijDecision order
    if bij : PermutationMatrix.Bijection g.graph.n order then
      let p : PermutationMatrix.Permutation g.graph.n := ⟨order,bij⟩
      letI := decision g p
      if ok : accepts g p then some ⟨p,ok⟩ else none
    else none)

def packet (g : Input) : Json := Json.mkObj [
  ("graph",graphData g.graph),
  ("ends",toJson (g.endpoints.map fun (s,t) => (s.val,t.val)))]

def order {g : Input} (w : Solutions problem g) : Json :=
  toJson (Testing.GraphCases.codeOrder w.val.val)

def view {P : Problem} (r : ParsimoniousReduction P problem) (cases : List P.Instance) : View P where
  samples := cases
  data p := packet (r.map p)
  worlds p := let n := (r.map p).graph.n; n^n
  models p := (words (r.map p)).map (r.witnesses p).decode
  word p w := order ((r.witnesses p).encode w)

def freeView (cases : List HamiltonianEncoding.Instance) : View PathCycleSemantics.problem := view freePath cases

def undirected : ParsimoniousReduction SatCycleSuffixes.undirectedPathProblem PathCycleSemantics.problem :=
  ⟨Subtype.val,fun _ => WitnessEquiv.refl _⟩

def undirectedView (cases : List SatCycleSuffixes.undirectedPathProblem.Instance) : View SatCycleSuffixes.undirectedPathProblem :=
  view (undirected.trans freePath) cases

def fixedView (cases : List FixedCyclePaths.Instance) : View FixedCyclePaths.problem := view fixedPath cases

def checked {Q : Problem} (g : Input) (r : ParsimoniousReduction problem Q) (cnf : Q.Instance → CNF)
    (bits : (p : Q.Instance) → Solutions Q p → List Bool) : Json :=
  let e := r.witnesses g
  let tape := (words g).map (fun w =>
    let o := e.encode w
    Json.arr #[order w,toJson (bits (r.map g) o),order (e.decode o)])
  Json.mkObj [("target",NumericRouteProbes.dataCNF (cnf (r.map g))),("witnesses",toJson tape)]

def direct (id : String) (narrow : Bool) (cases : List Input) : IO Unit := do
  for g in cases do
    let encode := fun compact => if narrow then
      checked g (PathVerifierCNF.threeSat compact) Subtype.val (fun _ w => List.ofFn w.val)
      else checked g (PathVerifierCNF.sat compact) idCNF (fun _ w => List.ofFn w.val)
    IO.println (Json.mkObj [("id",toJson id),("source",packet g),("registered",encode false),
      ("compact",encode true)]).compress
where
  idCNF (p : CNF) : CNF := p

def tagged {Q : Problem} (g : HamiltonianEncoding.Instance) (q : Q.Instance) (f : CNF)
    (e : WitnessEquiv (Solutions Q q) (Solutions PathCycleSemantics.problem g × Fin 2))
    (bits : Solutions Q q → List Bool) : Json :=
  let input := freePath.map g
  let src := freePath.witnesses g
  let records := (words input).flatMap (fun w => (List.finRange 2).map (fun i =>
    let dest := e.decode (src.decode w,i)
    let (back,j) := e.encode dest
    Json.arr #[order w,toJson i.val,toJson (bits dest),order (src.encode back),toJson j.val]))
  Json.mkObj [("source",packet input),("target",NumericRouteProbes.dataCNF f),("witnesses",toJson records)]

def divide (narrow : Bool) (n mask : Nat) (large : 2≤n) : IO Unit := do
  let g := Testing.GraphCases.graph n false mask
  let symm := Testing.GraphCases.graph_symmetric n mask
  let result := if narrow then
    @tagged NumericRoutes.threeSatProblem g (PathVerifierDivision.threeCNF g) (PathVerifierDivision.threeCNF g).val
      (PathVerifierDivision.strictThreeCodec g rfl symm large) (fun w => List.ofFn w.val)
    else @tagged satProblem g (PathVerifierDivision.cnf g) (PathVerifierDivision.cnf g)
      (PathVerifierDivision.strictCodec g rfl symm large) (fun w => List.ofFn w.val)
  IO.println result.compress

end NPFormal.PathVerifierProbes
