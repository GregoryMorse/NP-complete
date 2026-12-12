import ExactTwoRows
import TourEdgeWitnesses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TourDegreeRows
open GadgetSubstitution GuardedPrograms
open TourEdgeWitnesses (Bits adj edgeIndex)
open PermutationMatrix (pairs)
open FiniteRegions (card)

def incidentOn {n : Nat} (u : Fin n) (vertices : List (Fin n)) :
    List (Signed (Fin (pairs n).length)) :=
  vertices.filterMap (fun v => if h : u≠v then some ⟨edgeIndex u v h,true⟩ else none)

def incident {n : Nat} (u : Fin n) : List (Signed (Fin (pairs n).length)) :=
  incidentOn u (List.finRange n)

theorem incident_card {n : Nat} (u : Fin n) (vertices : List (Fin n)) (bits : Bits n) :
    card (incidentOn u vertices) (fun l => l.eval bits)=card vertices (fun v => (u != v) && adj bits u v) := by
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    by_cases same : u=v
    · subst v
      simpa [incidentOn,card] using ih
    · have h : (u != v)=true := bne_iff_ne.mpr same
      simp only [incidentOn,List.filterMap_cons,dite_eq_left same,card,List.filter_cons,
        h,Bool.true_and,adj,Signed.eval] at ih ⊢
      simp only [dite_eq_left same,ite_true]
      cases hits : bits (edgeIndex u v same) <;> simpa [hits] using ih

theorem degree_eq {n : Nat} (u : Fin n) (bits : Bits n) :
    card (incident u) (fun l => l.eval bits)=DegreeTwoWeights.degree (adj bits) u :=
  incident_card u _ bits

def raw (n : Nat) : Formula (Fin (pairs n).length) :=
  (List.finRange n).flatMap (fun u => ExactTwoRows.raw (incident u))

theorem raw_valid {n : Nat} (bits : Bits n) :
    evaluate .cnf (raw n) bits=true ↔ ∀ u, DegreeTwoWeights.degree (adj bits) u=2 := by
  simp only [raw,evaluate,List.all_flatMap,List.all_eq_true,List.mem_finRange,true_implies]
  apply forall_congr'
  intro u
  rw [← List.all_eq_true]
  exact (ExactTwoRows.raw_valid (incident u) bits).trans (by rw [degree_eq])

def append {n N : Nat} (s : Script (pairs n).length N) (narrow : Bool) : PrefixClauses.Result (pairs n).length :=
  ClausePrograms.run narrow (raw n) ⟨N,s⟩

theorem append_valid {n N : Nat} (s : Script (pairs n).length N) (narrow : Bool) (bits : Bits n) :
    valid (append s narrow).script bits=true ↔ valid s bits=true ∧ ∀ u, DegreeTwoWeights.degree (adj bits) u=2 := by
  change valid (ClausePrograms.run narrow (raw n) ⟨N,s⟩).script bits=true ↔ _
  rw [ClausePrograms.run_valid,Bool.and_eq_true,raw_valid bits]

end NPFormal.TourDegreeRows
