import CompleteTourFifteen
import CompleteRankProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.FifteenProbes
open Lean
open NumericRouteProbes (sat three)
open RankedFifteenBounds (amount)
open RankedFifteenCNF (exactTarget strictTarget decisionTarget)
open RankedFifteenFrontier (vector)

def bits {n : Nat} (w : Fin n → Bool) : Json := toJson (List.ofFn w)

def ordinals (b : Nat) (samples : List Nat) : IO Unit := do
  let exact := RankedFifteenCNF.exactCode b
  let strict := RankedFifteenCNF.strictCode b
  let ranks := samples.filterMap fun i => if h : i<amount b then some (⟨i,h⟩ : Fin (amount b)) else none
  let one := ranks.map fun i =>
    let target := exact.encode i
    Json.arr #[toJson i.val,bits target.val,toJson (exact.decode target).val]
  let two := ranks.flatMap fun i => (List.finRange 2).map fun tag =>
    let target := strict.decode (i,tag)
    let back := strict.encode target
    Json.arr #[toJson i.val,toJson tag.val,bits target.val,toJson back.1.val,toJson back.2.val]
  IO.println (Json.mkObj [
    ("exact",three.data (exactTarget b)),("strict",three.data (strictTarget b)),
    ("raw",sat.data (RankedCNF.emit (amount b))),("rawStrict",sat.data (RankedCNF.emit (amount b*2))),
    ("exactVector",toJson (vector (exactTarget b).val)),("strictVector",toJson (vector (strictTarget b).val)),
    ("rawVector",toJson (vector (RankedCNF.emit (amount b)))),
    ("rawStrictVector",toJson (vector (RankedCNF.emit (amount b*2)))),
    ("exactPairs",toJson one),("strictPairs",toJson two)]).compress

def profile {P : Problem} (p : P.Instance)
    (rank : ∀ s : P.Instance,WitnessEquiv (Solutions P s) (Fin (amount 2)))
    (render : Solutions P p → Json) : IO Unit := do
  let words := (List.finRange (amount 2)).map (rank p).decode
  let exact := RankedFifteenCNF.exact (fun _ => 2) rank
  let strict := RankedFifteenCNF.strict (fun _ => 2) rank
  let raw := CompleteWalkSAT.exact (fun _ => amount 2) rank
  let rawStrict := CompleteWalkSAT.strict (fun _ => amount 2) rank
  let d := RankedFifteenCNF.decision (fun _ => 2) rank
  IO.println (Json.mkObj [
    ("decision",three.data (d.map p)),
    ("exact",CompleteRankProbes.exactRows p exact three words render),
    ("strict",CompleteRankProbes.taggedRows p strict three words render),
    ("raw",CompleteRankProbes.exactRows p raw sat words render),
    ("rawStrict",CompleteRankProbes.taggedRows p rawStrict sat words render)]).compress

def walkPath : IO Unit := do
  let p : CompleteWalkFifteen.pathProblem.Instance := CompleteRankProbes.graph 5
  profile p CompleteWalkFifteen.pathRank (WalkCNFProbes.code ∘ Subtype.val)

def walkCycle : IO Unit := do
  let p : CompleteWalkFifteen.cycleProblem.Instance := CompleteRankProbes.graph 6
  profile p CompleteWalkFifteen.cycleRank (WalkCNFProbes.code ∘ Subtype.val)

def perm {n : Nat} (w : PermutationMatrix.Permutation n) : Json :=
  toJson ((List.ofFn w.val).map Fin.val)

def path : IO Unit := do
  let p : CompleteTourFifteen.pathProblem.Instance := CompleteRankProbes.graph 5
  profile p CompleteTourFifteen.pathRank (perm ∘ Subtype.val)

def cycle : IO Unit := do
  let p : CompleteTourFifteen.cycleProblem.Instance := CompleteRankProbes.graph 6
  profile p CompleteTourFifteen.cycleRank (perm ∘ Subtype.val)

def weight (weighted : Bool) (i j : Fin 6) : Nat :=
  if i=j then 0 else if weighted then (if i.val+j.val≤2 then 3 else 1) else 0

theorem upper (weighted : Bool) (i j : Fin 6) : weight weighted i j≤(if weighted then 3 else 0) := by
  cases weighted
  · simp [weight]
  · by_cases same : i=j <;> by_cases heavy : i.val+j.val≤2 <;> simp [weight,same,heavy]

def tourData (weighted : Bool) : WeightedTours.Instance where
  n := 6
  weight := weight weighted
  budget := if weighted then 18 else 0
  weightBits := 2
  budgetBits := 5
  weightBitsPositive := by decide
  budgetBitsPositive := by decide
  weightsFit i j := by
    have h := upper weighted i j
    cases weighted <;> simp at h <;> omega
  budgetFits := by cases weighted <;> decide
  symmetric i j := by simp [weight,eq_comm,Nat.add_comm]
  diagonal i := by simp [weight]

def tour (weighted : Bool) : IO Unit := do
  let p : CompleteTourFifteen.tourProblem.Instance :=
    ⟨tourData weighted,rfl,if weighted then 3 else 0,upper weighted,by cases weighted <;> decide⟩
  profile p CompleteTourFifteen.tourRank (perm ∘ Subtype.val)

end NPFormal.FifteenProbes
