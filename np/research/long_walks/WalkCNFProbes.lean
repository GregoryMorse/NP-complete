import WalkWidth
import WalkSingletonCNF
import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192

namespace NPFormal.WalkCNFProbes
open Lean WalkWords WalkPadding

def decision (g : WalkWords.Instance) (cyclic : Bool) (w : Walk g.n) : Decidable (Rules g cyclic w) := by
  let facts := SpanningLongestPath.Simple w.2 ∧ SpanningLongestPath.Consecutive g.adjacent w.2 ∧
    (∀ i j : Fin w.1,i.val=first cyclic → j.val+1=w.1 → orientationLength cyclic≤w.1 → (w.2 i).val<(w.2 j).val) ∧
    (cyclic=true → ∀ i j : Fin w.1,i.val=0 → (w.2 i).val≤(w.2 j).val) ∧
    (cyclic=true → ∀ i j : Fin w.1,i.val=0 → j.val+1=w.1 → g.adjacent (w.2 j) (w.2 i)=true)
  have equivalent : facts ↔ Rules g cyclic w :=
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,fun h => ⟨h.simple,h.steps,h.order,h.root,h.close⟩⟩
  letI : Decidable facts := by unfold facts SpanningLongestPath.Simple SpanningLongestPath.Consecutive; infer_instance
  exact decidable_of_iff facts equivalent

def words (g : WalkWords.Instance) (cyclic : Bool) (pos : 0<g.n) : List (Solutions (boundedProblem cyclic) g) :=
  (List.finRange (g.n+1)).flatMap (fun n =>
    if lower : minimum g cyclic≤n.val then (List.range (g.n^n.val)).filterMap (fun code =>
      let word : Walk g.n := ⟨n.val,fun i => ⟨(code/g.n^i.val)%g.n,Nat.mod_lt _ pos⟩⟩
      letI := decision g cyclic word
      if ok : Rules g cyclic word then some ⟨word,⟨lower,Nat.le_of_lt_succ n.isLt⟩,ok⟩ else none)
    else [])

def code {n : Nat} (w : Walk n) : Json := toJson (List.ofFn fun i => (w.2 i).val)

def profile (g : WalkWords.Instance) (cyclic : Bool) (formula : CNF)
    (codec : WitnessEquiv (Solutions (boundedProblem cyclic) g) (Solutions satProblem formula))
    (source : List (Solutions (boundedProblem cyclic) g)) : Json :=
  let pairs := source.map (fun w =>
    let dest := codec.encode w
    Json.arr #[code w.val,toJson (List.ofFn dest.val),code (codec.decode dest).val])
  Json.mkObj [("target",NumericRouteProbes.dataCNF formula),("witnesses",toJson pairs)]

def input (n mask minimum : Nat) : WalkWords.Instance :=
  ⟨n,(Testing.GraphCases.graph n false mask).adjacent,minimum⟩

def live (id : String) (cyclic narrow compact : Bool) (n mask minimum : Nat)
    (large : 2≤n) (fits : WalkWords.minimum (input n mask minimum) cyclic≤n) : IO Unit := do
  let g := input n mask minimum
  let formula := WalkLiveCNF.output g cyclic narrow compact large
  let codec := WalkLiveCNF.codec g cyclic narrow compact large fits
  let source := if n≤4 then words g cyclic (by change 0<n; omega) else []
  IO.println (Json.mkObj [("id",toJson id),("n",toJson n),("mask",toJson mask),("minimum",toJson minimum),
    ("body",profile g cyclic formula codec source)]).compress

def sparse (id : String) (n : Nat) (narrow : Bool) (positive : 0<n) : IO Unit := do
  let g : WalkWords.Instance := ⟨n,fun _ _ => false,1⟩
  let vertices := (List.finRange n).map (WalkSingletonCNF.singleton g (Nat.le_refl _))
  let result := if narrow then
    profile g false (WalkSingletonCNF.narrow n).val
      (WalkSingletonCNF.exactThree g (Nat.le_refl _) (fun _ _ => rfl) positive) vertices
    else profile g false (WalkSingletonCNF.rankCNF n)
      (WalkSingletonCNF.exact g (Nat.le_refl _) (fun _ _ => rfl) positive) vertices
  IO.println (Json.mkObj [("id",toJson id),("n",toJson n),("body",result)]).compress

end NPFormal.WalkCNFProbes
