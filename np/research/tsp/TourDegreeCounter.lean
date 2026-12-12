import TourDegreeRows
import ExactTwoCounter
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TourDegreeCounter
open GadgetSubstitution GuardedPrograms
open TourEdgeWitnesses (Bits adj)
open PermutationMatrix (pairs)

def step {n : Nat} (s : PrefixClauses.Result (pairs n).length) (u : Fin n) :
    PrefixClauses.Result (pairs n).length :=
  let localRow := ExactTwoCounter.compile ((TourDegreeRows.incident u).map (liftLiteral s.script))
  ⟨localRow.dimension,concat s.script localRow.script⟩

theorem step_valid {n : Nat} (s : PrefixClauses.Result (pairs n).length) (u : Fin n) (bits : Bits n) :
    valid (step s u).script bits=true ↔ valid s.script bits=true ∧ DegreeTwoWeights.degree (adj bits) u=2 := by
  have evaluated :
      FiniteRegions.card ((TourDegreeRows.incident u).map (liftLiteral s.script))
        (fun l => l.eval (FunctionalBlocks.Program.eval (program s.script) bits)) =
      FiniteRegions.card (TourDegreeRows.incident u) (fun l => l.eval bits) := by
    simp [FiniteRegions.card,List.filter_map,Function.comp_def]
  simp only [step,concat_valid,ExactTwoCounter.valid_count,evaluated,Bool.and_eq_true]
  rw [← TourDegreeRows.degree_eq u bits]
  exact and_congr_right (fun _ => Iff.of_eq decide_eq_true_eq)

def run {n : Nat} : List (Fin n) → PrefixClauses.Result (pairs n).length → PrefixClauses.Result (pairs n).length
  | [],s => s
  | u::rest,s => run rest (step s u)

theorem run_valid {n : Nat} (vertices : List (Fin n)) (s : PrefixClauses.Result (pairs n).length) (bits : Bits n) :
    valid (run vertices s).script bits=true ↔
      valid s.script bits=true ∧ ∀ u∈vertices,DegreeTwoWeights.degree (adj bits) u=2 := by
  induction vertices generalizing s with
  | nil => simp [run]
  | cons u rest ih => simp [run,ih,step_valid,and_assoc]

def append {n N : Nat} (s : Script (pairs n).length N) : PrefixClauses.Result (pairs n).length :=
  run (List.finRange n) ⟨N,s⟩

def chooseCounter (n : Nat) (narrow : Bool) : Bool :=
  decide ((if narrow then 6 else 8)≤n)

def automatic {n N : Nat} (s : Script (pairs n).length N) (narrow : Bool) : PrefixClauses.Result (pairs n).length :=
  if chooseCounter n narrow then append s else TourDegreeRows.append s narrow

theorem append_valid {n N : Nat} (s : Script (pairs n).length N) (bits : Bits n) :
    valid (append s).script bits=true ↔ valid s bits=true ∧ ∀ u,DegreeTwoWeights.degree (adj bits) u=2 := by
  simp [append,run_valid]

theorem automatic_valid {n N : Nat} (s : Script (pairs n).length N) (narrow : Bool) (bits : Bits n) :
    valid (automatic s narrow).script bits=true ↔
      valid s bits=true ∧ ∀ u,DegreeTwoWeights.degree (adj bits) u=2 := by
  by_cases choice : chooseCounter n narrow=true
  · have eq : automatic s narrow=append s := ite_eq_left choice
    rw [eq]
    exact append_valid s bits
  · have eq : automatic s narrow=TourDegreeRows.append s narrow := ite_eq_right choice
    rw [eq]
    exact TourDegreeRows.append_valid s narrow bits

end NPFormal.TourDegreeCounter
