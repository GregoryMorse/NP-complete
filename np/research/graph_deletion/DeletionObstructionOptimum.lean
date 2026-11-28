import DeletionBlockerOptimum
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionObstructionOptimum
open GadgetSubstitution
open DeletionBlockerOptimum (Supports Antichain)

def swap {n : Nat} (i : Fin n) : Signed (Fin n) := ⟨i,false⟩

def clauses {n : Nat} (gs : Supports n) : Formula (Fin n) :=
  substitute swap (DeletionBlockerOptimum.clauses gs)

def hits {n : Nat} (gs : Supports n) (deleted : Fin n → Bool) : Prop :=
  ∀ g∈gs,∃ i∈g,deleted i=true

theorem truth {n : Nat} (gs : Supports n) (deleted : Fin n → Bool) :
    evaluate .cnf (clauses gs) deleted=true ↔ hits gs deleted := by
  rw [clauses,evaluate_substitute,DeletionBlockerOptimum.clause_semantics]
  simp [DeletionBlockerOptimum.accepts,hits,pullback,swap,Signed.eval]

theorem lengths {n : Nat} (gs : Supports n) :
    (clauses gs).map List.length=gs.map List.length := by
  simp [clauses,DeletionBlockerOptimum.clauses,substitute,List.map_map,Function.comp_def]

theorem minimum {n : Nat} {gs : Supports n} (certificate : Antichain gs) (f : Formula (Fin n))
    (law : ∀ w,evaluate .cnf f w=true ↔ hits gs w) :
    (clauses gs).length≤f.length ∧ ((clauses gs).map List.length).sum≤(f.map List.length).sum ∧
      ClauseCosts.width (clauses gs)≤ClauseCosts.width f := by
  have complement (w : Fin n → Bool) :
      evaluate .cnf (substitute swap f) w=true ↔ DeletionBlockerOptimum.accepts gs w := by
    rw [evaluate_substitute,law]
    simp [hits,DeletionBlockerOptimum.accepts,pullback,swap,Signed.eval]
  have bound := DeletionBlockerOptimum.size_minimum certificate _ complement
  exact ⟨by simpa [clauses,substitute] using bound.1,
    by simpa [clauses,substitute,List.map_map,Function.comp_def] using bound.2.1,
    by simpa [clauses,ClauseCosts.width_substitute] using bound.2.2⟩

end NPFormal.DeletionObstructionOptimum
