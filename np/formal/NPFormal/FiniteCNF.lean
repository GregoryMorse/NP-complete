import NPFormal.FiniteModels
import NPFormal.GadgetSubstitution
import NPFormal.Composition
set_option linter.unusedSimpArgs false

namespace NPFormal.FiniteCNF
open GadgetSubstitution

/-- Reindex variables, rather than enumerating assignments. The inverse laws
    account for every declared target bit, including unused variables. -/
def assignments {A B : Type} (e : WitnessEquiv A B) : WitnessEquiv (A → Bool) (B → Bool) where
  encode a b := a (e.decode b)
  decode b a := b (e.encode a)
  decode_encode a := by funext i; simp only [e.decode_encode]
  encode_decode b := by funext i; simp only [e.encode_decode]

def curry (A B : Type) : WitnessEquiv (A → B → Bool) (A × B → Bool) where
  encode a p := a p.1 p.2
  decode a u v := a (u,v)
  decode_encode _ := rfl
  encode_decode _ := rfl

def reindex {A B : Type} (e : WitnessEquiv A B) (rows : Formula A) : Formula B :=
  substitute (fun v => ⟨e.encode v,true⟩) rows

theorem reindex_semantics {A B : Type} (e : WitnessEquiv A B) (rows : Formula A) (a : A → Bool) :
    evaluate .cnf (reindex e rows) ((assignments e).encode a) = evaluate .cnf rows a := by
  rw [reindex,evaluate_substitute]
  have same : pullback (fun v => (⟨e.encode v,true⟩ : Signed B)) ((assignments e).encode a)=a := by
    funext v
    exact congrArg a (e.decode_encode v)
  rw [same]

def reindexWitnesses {A B : Type} (e : WitnessEquiv A B) (rows : Formula A) :
    WitnessEquiv {a : A → Bool // evaluate .cnf rows a=true}
      {a : B → Bool // evaluate .cnf (reindex e rows) a=true} :=
  (assignments e).restrict _ _ (fun a => by rw [reindex_semantics])

def formula (n : Nat) (rows : Formula (Fin n)) : NPFormal.CNF :=
  ⟨n,rows.map (List.map (fun l => ⟨l.var,l.positive⟩))⟩

theorem formula_semantics (n : Nat) (rows : Formula (Fin n)) (a : Fin n → Bool) :
    (formula n rows).Satisfied a ↔ evaluate .cnf rows a=true := by
  dsimp only [formula]
  rw [PalomarBridge.satisfied_iff_all]
  simp only [formula,evaluate,rowTruth,List.all_map,List.any_map,Function.comp_def]
  rfl

def formulaWitnesses (n : Nat) (rows : Formula (Fin n)) :
    WitnessEquiv {a : Fin n → Bool // evaluate .cnf rows a=true} (Solutions satProblem (formula n rows)) where
  encode a := ⟨a.val,(formula_semantics n rows a.val).mpr a.property⟩
  decode a := ⟨a.val,(formula_semantics n rows a.val).mp a.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem formula_parameters (n : Nat) (rows : Formula (Fin n)) :
    (formula n rows).n=n ∧ (formula n rows).clauses.length=rows.length ∧
      ((formula n rows).clauses.map List.length).sum=(rows.map List.length).sum := by
  simp [formula,List.map_map,Function.comp_def]

def matrixToSAT (n : Nat) (positive : 0<n) (rows : Formula (Fin n × Fin n)) :
    WitnessEquiv {a : Fin n → Fin n → Bool // evaluate .cnf rows (fun p => a p.1 p.2)=true}
      (Solutions satProblem (formula (n*n) (reindex (WitnessEquiv.finProduct n n positive) rows))) :=
  ((curry (Fin n) (Fin n)).restrict _ _ (fun _ => Iff.rfl)).trans
    ((reindexWitnesses (WitnessEquiv.finProduct n n positive) rows).trans
      (formulaWitnesses (n*n) (reindex (WitnessEquiv.finProduct n n positive) rows)))

end NPFormal.FiniteCNF
