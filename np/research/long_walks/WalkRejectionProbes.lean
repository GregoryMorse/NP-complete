import WalkRejection
import WalkCNFProbes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkRejectionProbes
open Lean WalkRejection WalkWords

def values {A : Type} {n : Nat} (xs : List A) (size : xs.length=n) (i : Fin n) : A :=
  xs.get (i.cast size.symm)

def output (g : Instance) (cyclic : Bool) (reason : String)
    (_codec : WitnessEquiv (Solutions (boundedProblem cyclic) g) (Solutions satProblem impossible)) : IO Unit := do
  IO.println (Json.mkObj [("n",toJson g.n),("cyclic",toJson cyclic),("reason",toJson reason),
    ("target",NumericRouteProbes.dataCNF impossible)]).compress

def order (cyclic : Bool) (n mask raw : Nat) (tooLong : n<minimum (WalkCNFProbes.input n mask raw) cyclic) : IO Unit := do
  let g := WalkCNFProbes.input n mask raw
  output g cyclic "order" (reject g cyclic (over_order g cyclic tooLong))

def allPairs (n : Nat) (test : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all (fun a => (List.finRange n).all (test a))

theorem passed {n : Nat} {test : Fin n → Fin n → Bool} (valid : allPairs n test=true) (a b : Fin n) :
    test a b=true :=
  List.all_eq_true.mp (List.all_eq_true.mp valid a (List.mem_finRange a)) b (List.mem_finRange b)

def closedCheck (g : Instance) (labels : Fin g.n → Fin g.n) : Bool :=
  allPairs g.n (fun a b => !g.adjacent a b || labels a==labels b)

def smallCheck (g : Instance) (cyclic : Bool) (labels : Fin g.n → Fin g.n) : Bool :=
  (List.finRange g.n).all (fun r => decide (groupSize g.n labels r<minimum g cyclic))

def components (cyclic : Bool) (n mask raw : Nat) (labels : Fin n → Fin n)
    (closed : closedCheck (WalkCNFProbes.input n mask raw) labels=true)
    (small : smallCheck (WalkCNFProbes.input n mask raw) cyclic labels=true) : IO Unit := do
  let g := WalkCNFProbes.input n mask raw
  let cert : ComponentCertificate g cyclic := ⟨labels,fun a b edge => by
    have same := passed closed a b
    rw [edge] at same
    exact eq_of_beq same,
    fun r => of_decide_eq_true (List.all_eq_true.mp small r (List.mem_finRange r))⟩
  output g cyclic "component" (reject g cyclic (too_small g cyclic cert))

def parentCheck (g : Instance) (parent : Fin g.n → Fin g.n) (depth : Fin g.n → Nat) : Bool :=
  allPairs g.n (fun a b => !g.adjacent a b ||
    ((parent a==b) && decide (depth b<depth a) || (parent b==a) && decide (depth a<depth b)))

def forest (n mask raw : Nat) (parent : Fin n → Fin n) (depth : Fin n → Nat)
    (valid : parentCheck (WalkCNFProbes.input n mask raw) parent depth=true) : IO Unit := do
  let g := WalkCNFProbes.input n mask raw
  let cert : ForestCertificate g := ⟨parent,depth,fun a b edge => by
    have ok := passed valid a b
    rw [edge] at ok
    simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with ⟨left,smaller⟩ | ⟨right,smaller⟩
    · exact Or.inl ⟨eq_of_beq left,smaller⟩
    · exact Or.inr ⟨eq_of_beq right,smaller⟩⟩
  output g true "forest" (reject g true (forest_reject g cert))

end NPFormal.WalkRejectionProbes
