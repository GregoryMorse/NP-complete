import NPFormal.SubsetRows
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.SubsetGreedy
open SubsetDuality SubsetRows

def degree (g : SymmetricGraphs.Instance) (alive : List (Fin g.n)) (v : Fin g.n) : Nat :=
  (alive.filter (fun u => decide (u≠v) && g.adjacent v u)).length

def preferred (g : SymmetricGraphs.Instance) (alive : List (Fin g.n)) (reverse : Bool)
    (best candidate : Fin g.n) : Bool :=
  decide (degree g alive candidate<degree g alive best ∨
    (degree g alive candidate=degree g alive best ∧
      if reverse then best.val<candidate.val else candidate.val<best.val))

def step (g : SymmetricGraphs.Instance) (alive : List (Fin g.n)) (reverse : Bool)
    (first : Fin g.n) (rest : List (Fin g.n)) : Fin g.n :=
  rest.foldl (fun best candidate => if preferred g alive reverse best candidate then candidate else best) first

def loop (g : SymmetricGraphs.Instance) : Nat → List (Fin g.n) → Bool → List (Fin g.n)
  | 0,_,_ => []
  | _+1,[],_ => []
  | fuel+1,first::rest,reverse =>
    let chosen := step g (first::rest) reverse first rest
    chosen::loop g fuel ((first::rest).filter (fun v => decide (v≠chosen) && !(g.adjacent chosen v))) reverse

def hint (g : SymmetricGraphs.Instance) (reverse : Bool) : List (Fin g.n) :=
  loop g g.n (List.finRange g.n) reverse

def best (g : SymmetricGraphs.Instance) : List (Fin g.n) :=
  let first := hint g false
  let last := hint g true
  if first.length<last.length then last else first

def proposal (kind : Kind) (p : Instance) : Fin p.graph.n → Bool :=
  let vertices : List (Fin p.graph.n) := best (conflictGraph kind p.graph)
  let selected := vertices.take
    (if isCover kind then p.bound.toNat else p.graph.n-p.bound.toNat)
  fun i => if isCover kind then decide (i∈selected) else !(decide (i∈selected))

theorem materialized_proposal (kind : Kind) (p : Instance) (i : Fin p.graph.n) :
    (Vector.ofFn (proposal kind p))[i.val]=proposal kind p i := by
  simp only [Vector.getElem_ofFn]

theorem loop_length (g : SymmetricGraphs.Instance) (fuel : Nat) (alive : List (Fin g.n)) (reverse : Bool) :
    (loop g fuel alive reverse).length≤fuel := by
  induction fuel generalizing alive with
  | zero => simp [loop]
  | succ fuel ih =>
    cases alive with
    | nil => simp [loop]
    | cons first rest =>
      simp only [loop,List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem hint_length (g : SymmetricGraphs.Instance) (reverse : Bool) : (hint g reverse).length≤g.n :=
  loop_length g g.n _ reverse

end NPFormal.SubsetGreedy
