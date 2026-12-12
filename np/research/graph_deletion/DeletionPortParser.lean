import DeletionProductionViews
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionPortParser
open TightCoverBudget DeletionAsymmetricPorts
open DeletionFan (Fan edge)
open DeletionPorts (Direction origin destination)

def incoming {m : Nat} (raw : Edges m) (v : Fin m) : List (Fin m) :=
  (List.finRange m).filter (fun u => decide ((u,v)∈raw))

def outgoing {m : Nat} (raw : Edges m) (v : Fin m) : List (Fin m) :=
  (List.finRange m).filter (fun u => decide ((v,u)∈raw))

def used {m : Nat} (pairs : Edges m) (v : Fin m) : Bool :=
  pairs.any (fun (a,b) => decide (v=a ∨ v=b))

def initialStep {m : Nat} (raw : Edges m) (known : Option (Edges m)) (a : Fin m) : Option (Edges m) :=
  known.bind fun pairs =>
    match outgoing raw a with
    | [b] => if (incoming raw a).length=1 then some pairs
      else if (incoming raw b).length=1 ∧ (outgoing raw b).length≠1 ∧ used pairs a=false ∧ used pairs b=false then
        some (pairs ++ [(a,b)])
      else none
    | _ => some pairs

def addLeaf {m : Nat} (raw : Edges m) (parent : Fin m) (known : Edges m) (a : Fin m) : Edges m :=
  match outgoing raw a with
  | [b] =>
    if used known a=false ∧ (incoming raw a).length=1 ∧ used known b=false ∧
        (incoming raw b).length=1 ∧ outgoing raw b=[parent] then known ++ [(a,b)]
    else known
  | _ => known

/-- Unit-degree ports in pendant pairs are found by the three-arc return
    from a known exit port to its paired entry port. -/
def pairs {m : Nat} (raw : Edges m) : Edges m :=
  match (List.finRange m).foldl (initialStep raw) (some []) with
  | none => []
  | some seeds =>
    (seeds.foldl (fun found (a,b) => (outgoing raw b).foldl (addLeaf raw a) found) seeds).mergeSort
      (fun x y => decide (x.1≤y.1))

def direct {m : Nat} (raw : Edges m) (i j : Fin (pairs raw).length) : Bool :=
  decide ((((pairs raw).get i).2,((pairs raw).get j).1)∈raw)

def detoursAt {m : Nat} (raw : Edges m) (i j : Fin (pairs raw).length) : List (Fin m) :=
  let start := ((pairs raw).get i).2
  let finish := ((pairs raw).get j).1
  (List.finRange m).filter (fun v => !(used (pairs raw) v) && decide ((start,v)∈raw ∧ (v,finish)∈raw))

def connector {m : Nat} (raw : Edges m) (i j : Fin (pairs raw).length) : Bool :=
  direct raw i j || !(detoursAt raw i j).isEmpty

def base {m : Nat} (raw : Edges m) : Edges (pairs raw).length :=
  let ids := List.finRange (pairs raw).length
  (ids.flatMap (fun i => ids.map (fun j => (i,j)))).filter (fun (i,j) =>
    decide (i<j) && (connector raw i j || connector raw j i))

def proposedFan {m : Nat} (raw : Edges m) : Fan (pairs raw).length where
  edges := base raw
  width _ := 1
  loopless := by
    intro e member
    have distinct := (Bool.and_eq_true _ _).mp (List.mem_filter.mp member).2
    exact Nat.ne_of_lt (of_decide_eq_true distinct.1) ∘ congrArg Fin.val

def detourNames {m : Nat} (raw : Edges m) (d : Direction (proposedFan raw)) : List (Fin m) :=
  detoursAt raw (origin (proposedFan raw) d) (destination (proposedFan raw) d)

def layout {m : Nat} (raw : Edges m) : Layout (proposedFan raw) where
  direct d := direct raw (origin (proposedFan raw) d) (destination (proposedFan raw) d)
  detours d := (detourNames raw d).length

def vertexName {m : Nat} (raw : Edges m) : Vertex (layout raw) → Fin m
  | .entry i => ((pairs raw).get i).1
  | .exit i => ((pairs raw).get i).2
  | .detour d => (detourNames raw d.1).get d.2

def arcName {m : Nat} (raw : Edges m) (someArc : 0<raw.length) (a : Arc (layout raw)) : Fin raw.length :=
  let index := raw.idxOf (vertexName raw (start a),vertexName raw (finish a))
  if fit : index<raw.length then ⟨index,fit⟩ else ⟨0,someArc⟩

def checkWithArcs {m q : Nat} (raw : Edges m) (someArc : 0<raw.length) (budget : Nat)
    (owner : Option (Fin (pairs raw).length → Fin q)) : Bool :=
  decide (1≤budget) && decide (0<(pairs raw).length) && decide (0<(base raw).length) &&
    DeletionProductionViews.portCheck (layout raw) raw (vertexName raw) (arcName raw someArc) budget owner

def checked {m q : Nat} (raw : Edges m) (budget : Nat) (owner : Option (Fin (pairs raw).length → Fin q)) : Bool :=
  if someArc : 0<raw.length then checkWithArcs raw someArc budget owner else false

theorem nonempty_of_checked {m q : Nat} (raw : Edges m) (budget : Nat)
    (owner : Option (Fin (pairs raw).length → Fin q)) (ok : checked raw budget owner=true) : 0<raw.length := by
  by_cases h : 0<raw.length
  · exact h
  · simp [checked,h] at ok

theorem certificates {m q : Nat} (raw : Edges m) (budget : Nat)
    (owner : Option (Fin (pairs raw).length → Fin q)) (ok : checked raw budget owner=true) :
    DeletionPortRaw.Shape (layout raw) raw (vertexName raw) (arcName raw (nonempty_of_checked raw budget owner ok)) ∧
      DeletionCoverGuard.Guard (costs (layout raw)) budget := by
  have someArc := nonempty_of_checked raw budget owner ok
  have checkedEnough : checkWithArcs raw someArc budget owner=true := by simpa [checked,someArc] using ok
  exact DeletionProductionViews.portCertificates _ _ _ _ _ _ ((Bool.and_eq_true _ _).mp checkedEnough).2

def witnesses {m q : Nat} (raw : Edges m) (budget : Nat)
    (owner : Option (Fin (pairs raw).length → Fin q)) (ok : checked raw budget owner=true) :
    let someArc := nonempty_of_checked raw budget owner ok
    WitnessEquiv (DeletionPortRaw.RawWords raw budget)
      {w // covers (base raw) (fun i => w (arcName raw someArc (.internal i))) ∧ selectedCount w≤budget} := by
  let someArc := nonempty_of_checked raw budget owner ok
  have checkedEnough : checkWithArcs raw someArc budget owner=true := by simpa [checked,someArc] using ok
  exact DeletionProductionViews.portWitnesses _ _ _ _ _ _ ((Bool.and_eq_true _ _).mp checkedEnough).2

end NPFormal.DeletionPortParser
