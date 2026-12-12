import FifteenChoiceRoutes
import RankedFifteenILP
import FifteenProbes
import MatchingProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.FifteenChoiceProbes
open Lean
open NumericRouteProbes (sat three ilp)
open FifteenChoiceRoutes (Independent ClusterCase clusterProblem)
open RankedFifteenBounds (amount)

def pairs {P Q : Problem} (p : P.Instance) (view : NumericRouteProbes.View Q)
    (exact : ParsimoniousReduction P Q) (strict : UniformReduction P Q) (d : DecisionReduction P Q)
    (words : List (Solutions P p)) (render : Solutions P p → Json) : Json :=
  Json.mkObj [("decision",view.data (d.map p)),
    ("exact",CompleteRankProbes.exactRows p exact view words render),
    ("strict",CompleteRankProbes.taggedRows p strict view words render)]

def sampleWords {P : Problem} (p : P.Instance) (q : Nat)
    (rank : WitnessEquiv (Solutions P p) (Fin q)) (full : Bool) : List (Solutions P p) :=
  let samples := if full then List.range q else [0,1,2,q/2,q-2,q-1]
  samples.filterMap fun i => if h : i<q then some (rank.decode ⟨i,h⟩) else none

def profile {P : Problem} (p : P.Instance) (b : P.Instance → Nat)
    (rank : ∀ a : P.Instance,WitnessEquiv (Solutions P a) (Fin (amount (b a))))
    (render : Solutions P p → Json) (full : Bool) (source : Json) : IO Unit := do
  let words := sampleWords p (amount (b p)) (rank p) full
  let q := fun a => amount (b a)
  let raw := pairs p sat (CompleteWalkSAT.exact q rank) (CompleteWalkSAT.strict q rank)
    (CompleteWalkSAT.decision q rank (fun a => RankedFifteenBounds.positive (b a))) words render
  let narrow := pairs p three (RankedFifteenCNF.exact b rank) (RankedFifteenCNF.strict b rank)
    (RankedFifteenCNF.decision b rank) words render
  let numeric := pairs p ilp (RankedFifteenILP.exact b rank) (RankedFifteenILP.strict b rank)
    (RankedFifteenILP.decision b rank) words render
  IO.println (Json.mkObj [("source",source),("exponent",toJson (b p)),
    ("sat",raw),("3sat",narrow),("binary-ilp",numeric)]).compress

def rejected : IO Unit := IO.println "{\"rejected\":true}"

def clustered {P : Problem} (view : ParsimoniousReduction P Independent) (p : P.Instance)
    (groups : Nat) (labels : List Nat) (b : Nat) (full : Bool)
    (data : P.Instance → Json) (render : ∀ p : P.Instance,Solutions P p → Json) : IO Unit := do
  if hn : labels.length=(view.map p).graph.n then
    if fits : ∀ i : Fin labels.length,labels.get i<groups then
      let owner := fun i : Fin (view.map p).graph.n =>
        ⟨labels.get (i.cast hn.symm),fits (i.cast hn.symm)⟩
      match FifteenChoiceRoutes.certify view p groups owner b with
      | none => rejected
      | some case' =>
        profile (P:=clusterProblem view) case' ClusterCase.exponent (FifteenChoiceRoutes.clusterRank view)
          (render case'.source) full (data case'.source)
    else rejected
  else rejected

def subsetInput (n : Nat) (edges : List (Nat × Nat)) (threshold : Int) : SubsetDuality.Instance :=
  ⟨⟨n,fun u v => edges.contains (min u.val v.val,max u.val v.val),fun u v => by
    rw [Nat.min_comm u.val v.val,Nat.max_comm u.val v.val]⟩,threshold⟩

def subsetData (p : SubsetDuality.Instance) : Json := Json.mkObj [
  ("n",toJson p.graph.n),("bound",toJson p.bound),
  ("edges",toJson (((PermutationMatrix.pairs p.graph.n).filter
    (fun e => p.graph.adjacent e.1 e.2)).map (fun e => [e.1.val,e.2.val])))]

def subset (k : SubsetDuality.Kind) (n : Nat) (edges : List (Nat × Nat)) (threshold : Int)
    (groups : Nat) (labels : List Nat) (b : Nat) (full : Bool) : IO Unit :=
  clustered (FifteenChoiceRoutes.subsetView k) (subsetInput n edges threshold) groups labels b full
    subsetData (fun _ w => FifteenProbes.bits w.val)

def packing (u : Nat) (sets : List (List Nat)) (threshold : Int)
    (groups : Nat) (labels : List Nat) (b : Nat) (full : Bool) : IO Unit :=
  clustered FifteenChoiceRoutes.packingView (SetPackingProbes.fromRows (u,sets,threshold)) groups labels b full
    SetPackingProbes.data (fun _ w => FifteenProbes.bits w.val)

def matchInput (x y z : Nat) (values : List (Nat × Nat × Nat)) : Option MatchingPorts.Layout := do
  let rows ← values.mapM fun (a,b,c) =>
    if ha : a<x then if hb : b<y then if hc : c<z then
      some ((⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩) : MatchingPorts.Triple x y z) else none else none else none
  if h : rows.Nodup then some ⟨x,y,z,rows,h⟩ else none

def matching (x y z : Nat) (rows : List (Nat × Nat × Nat)) (threshold : Int)
    (groups : Nat) (labels : List Nat) (b : Nat) (full : Bool) : IO Unit :=
  match matchInput x y z rows with
  | none => rejected
  | some layout =>
    clustered FifteenChoiceRoutes.matchingView ⟨layout,threshold⟩ groups labels b full
      (fun p => MatchingProbes.matchingData p.layout p.bound) (fun _ w => FifteenProbes.bits w.val)

def cover (u : Nat) (sets : List (List Nat)) (b : Nat) (full : Bool) : IO Unit :=
  match SparseCover.fromNumericRows u sets with
  | .error _ => rejected
  | .ok p =>
    match FifteenChoiceRoutes.certifyCover p b with
    | none => rejected
    | some case' =>
      let source := Json.mkObj [("universe",toJson case'.source.elements),
        ("sets",toJson (case'.source.rows.map (List.map Fin.val)))]
      profile (P:=FifteenChoiceRoutes.coverProblem) case' FifteenChoiceRoutes.CoverCase.exponent
        FifteenChoiceRoutes.coverRank (fun w => FifteenProbes.bits w.val) full source

def ilpOnly {P : Problem} (p : P.Instance)
    (rank : ∀ a : P.Instance,WitnessEquiv (Solutions P a) (Fin (amount 2)))
    (render : Solutions P p → Json) : IO Unit := do
  let words := sampleWords p (amount 2) (rank p) true
  IO.println (pairs p ilp (RankedFifteenILP.exact (fun _ => 2) rank) (RankedFifteenILP.strict (fun _ => 2) rank)
    (RankedFifteenILP.decision (fun _ => 2) rank) words render).compress

def walkPath : IO Unit :=
  ilpOnly (CompleteRankProbes.graph 5 : CompleteWalkFifteen.pathProblem.Instance)
    CompleteWalkFifteen.pathRank (WalkCNFProbes.code ∘ Subtype.val)

def walkCycle : IO Unit :=
  ilpOnly (CompleteRankProbes.graph 6 : CompleteWalkFifteen.cycleProblem.Instance)
    CompleteWalkFifteen.cycleRank (WalkCNFProbes.code ∘ Subtype.val)

def path : IO Unit :=
  ilpOnly (CompleteRankProbes.graph 5 : CompleteTourFifteen.pathProblem.Instance)
    CompleteTourFifteen.pathRank (FifteenProbes.perm ∘ Subtype.val)

def cycle : IO Unit :=
  ilpOnly (CompleteRankProbes.graph 6 : CompleteTourFifteen.cycleProblem.Instance)
    CompleteTourFifteen.cycleRank (FifteenProbes.perm ∘ Subtype.val)

def tour (weighted : Bool) : IO Unit :=
  ilpOnly (⟨FifteenProbes.tourData weighted,rfl,if weighted then 3 else 0,
    FifteenProbes.upper weighted,by cases weighted <;> decide⟩ : CompleteTourFifteen.tourProblem.Instance)
    CompleteTourFifteen.tourRank (FifteenProbes.perm ∘ Subtype.val)

end NPFormal.FifteenChoiceProbes
