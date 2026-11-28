import DeletionTableCodec
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionTableParser
open TightCoverBudget DeletionCliqueBudget DeletionTableLayout

def asPair {n q : Nat} (owner : Fin n → Fin q) (g : Fin q) : Option (Pair n q) :=
  match TightCoverCNF.block owner g with
  | [a,b] => some ⟨g,a,b⟩
  | _ => none

/-- Each adjacent pair vertex forbids that pair choice, and two adjacent
    vertices in one pair make this row unsuitable for the shortcut. -/
def restriction {n q : Nat} (edges : Edges n) (v : Fin n) (pair : Pair n q) : Option (Option Bool) :=
  match decide (adjacent edges v pair.zero),decide (adjacent edges v pair.one) with
  | false,false => some none
  | true,false => some (some true)
  | false,true => some (some false)
  | true,true => none

def requirements {n q p : Nat} (edges : Edges n) (pairs : Fin p → Pair n q) (v : Fin n) :
    List (Fin p) → Option (List (Fin p × Bool))
  | [] => some []
  | i::rest => do
    let rule ← restriction edges v (pairs i)
    let others ← requirements edges pairs v rest
    return match rule with
      | none => others
      | some b => (i,b)::others

def asTable {n q p : Nat} (edges : Edges n) (owner : Fin n → Fin q) (pairs : Fin p → Pair n q)
    (g : Fin q) : Option (Rows n q p) := do
  let rules ← (TightCoverCNF.block owner g).mapM (fun v => do
    let req ← requirements edges pairs v (List.finRange p)
    return (v,req))
  let first ← rules.head?
  let scope := first.2.map Prod.fst
  if scope.length≤3 && rules.all (fun r => decide (r.2.map Prod.fst=scope)) then
    some ⟨g,scope,rules.map (fun r => (r.1,r.2.map Prod.snd))⟩
  else none

def Recognized {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :=
  Σ p, {s : Layout n q p // check edges owner s=true}

def recognize {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :
    Option (Recognized edges owner) := do
  let groups := List.finRange q
  let pairs := groups.filterMap (asPair owner)
  let tables ← (groups.filter (fun g => (asPair owner g).isNone)).mapM (asTable edges owner pairs.get)
  let layout := (⟨pairs.get,tables⟩ : Layout n q pairs.length)
  if valid : check edges owner layout=true then
    return ⟨pairs.length,layout,valid⟩
  else none

def output {n q : Nat} {edges : Edges n} {owner : Fin n → Fin q}
    (r : Recognized edges owner) : CNF := DeletionTableCodec.output r.2.val

def narrowed {n q : Nat} {edges : Edges n} {owner : Fin n → Fin q} (r : Recognized edges owner) :
    NumericRoutes.threeSatProblem.Instance :=
  DeletionTableCodec.narrow r.2.val (check_sound _ _ _ r.2.property)

def witnesses {W : Type} {n q : Nat} {edges : Edges n} {owner : Fin n → Fin q}
    (r : Recognized edges owner) (cl : cliques edges owner)
    (start : WitnessEquiv W (Solutions satProblem (TightCoverCNF.output edges owner))) :
    WitnessEquiv W (Solutions satProblem (output r)) :=
  DeletionTableCodec.rawWitnesses cl (check_sound _ _ _ r.2.property) start

def narrowWitnesses {W : Type} {n q : Nat} {edges : Edges n} {owner : Fin n → Fin q}
    (r : Recognized edges owner) (cl : cliques edges owner)
    (start : WitnessEquiv W (Solutions satProblem (TightCoverCNF.output edges owner))) :
    WitnessEquiv W (Solutions NumericRoutes.threeSatProblem (narrowed r)) :=
  witnesses r cl start

end NPFormal.DeletionTableParser
