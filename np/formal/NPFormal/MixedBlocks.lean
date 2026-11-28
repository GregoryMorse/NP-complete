import NPFormal.MixedBackend
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MixedBlocks
open GadgetSubstitution FunctionalBlocks GuardedPrograms

-- Stable reference API; all composition proofs are shared with other backends.

def step {n : Nat} (widthThree : Bool) (state : State n) : Piece n → State n :=
  MixedBackend.step RowBackends.reference widthThree state

theorem step_valid {n : Nat} (widthThree : Bool) (state : State n) (piece : Piece n) (w : Fin n → Bool) :
    valid (step widthThree state piece).script w=(valid state.script w && accepts piece w) := by
  simpa only [step] using
      (MixedBackend.step_valid RowBackends.reference widthThree state piece w)

theorem step_parameters {n : Nat} (widthThree : Bool) (state : State n) (piece : Piece n) :
    (step widthThree state piece).dimension=state.dimension+helpers widthThree piece ∧
    (rows (step widthThree state piece).script).length=(rows state.script).length+clauses widthThree piece ∧
    ((rows (step widthThree state piece).script).map List.length).sum=
      ((rows state.script).map List.length).sum+literals widthThree piece := by
  simpa only [step,MixedBackend.reference_helpers,MixedBackend.reference_clauses,
    MixedBackend.reference_literals] using
      (MixedBackend.step_parameters RowBackends.reference widthThree state piece)

theorem step_width {n : Nat} (widthThree : Bool) (state : State n) (piece : Piece n)
    (proper : Nondegenerate piece) : ClauseCosts.width (rows (step widthThree state piece).script)=
      Nat.max (ClauseCosts.width (rows state.script)) (width widthThree piece) := by
  simpa only [step] using
      (MixedBackend.step_width RowBackends.reference widthThree state piece ((MixedBackend.reference_active piece).mpr proper))

def run {n : Nat} (widthThree : Bool) : List (Piece n) → State n → State n :=
  MixedBackend.run RowBackends.reference widthThree

def compile {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) : State n :=
  MixedBackend.compile RowBackends.reference widthThree pieces

theorem run_valid {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (state : State n) (w : Fin n → Bool) :
    valid (run widthThree pieces state).script w=
      (valid state.script w && pieces.all (fun piece => accepts piece w)) := by
  simpa only [step,run,compile] using
      (MixedBackend.run_valid RowBackends.reference widthThree pieces state w)

theorem compile_valid {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (w : Fin n → Bool) :
    valid (compile widthThree pieces).script w=pieces.all (fun piece => accepts piece w) := by
  simpa only [step,run,compile] using
      (MixedBackend.compile_valid RowBackends.reference widthThree pieces w)

theorem run_width {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (state : State n)
    (proper : ∀ piece∈pieces,Nondegenerate piece) :
    ClauseCosts.width (rows (run widthThree pieces state).script)=
      Nat.max (ClauseCosts.width (rows state.script)) (maximum widthThree pieces) := by
  simpa only [step,run,compile] using
      (MixedBackend.run_width RowBackends.reference widthThree pieces state (fun p hp => (MixedBackend.reference_active p).mpr (proper p hp)))

theorem compile_width {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (proper : ∀ piece∈pieces,Nondegenerate piece) :
    ClauseCosts.width (rows (compile widthThree pieces).script)=Nat.max 1 (maximum widthThree pieces) := by
  simpa only [step,run,compile] using
      (MixedBackend.compile_width RowBackends.reference widthThree pieces (fun p hp => (MixedBackend.reference_active p).mpr (proper p hp)))

theorem run_parameters {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (state : State n) :
    (run widthThree pieces state).dimension=state.dimension+(pieces.map (helpers widthThree)).sum ∧
    (rows (run widthThree pieces state).script).length=
      (rows state.script).length+(pieces.map (clauses widthThree)).sum ∧
    ((rows (run widthThree pieces state).script).map List.length).sum=
      ((rows state.script).map List.length).sum+(pieces.map (literals widthThree)).sum := by
  simpa only [step,run,compile,(MixedBackend.reference_prices widthThree).1,(MixedBackend.reference_prices widthThree).2.1,(MixedBackend.reference_prices widthThree).2.2] using
      (MixedBackend.run_parameters RowBackends.reference widthThree pieces state)

theorem parameters {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    (compile widthThree pieces).dimension=n+1+(pieces.map (helpers widthThree)).sum ∧
    (rows (compile widthThree pieces).script).length=1+(pieces.map (clauses widthThree)).sum ∧
    ((rows (compile widthThree pieces).script).map List.length).sum=1+(pieces.map (literals widthThree)).sum := by
  simpa only [step,run,compile,(MixedBackend.reference_prices widthThree).1,(MixedBackend.reference_prices widthThree).2.1,(MixedBackend.reference_prices widthThree).2.2] using
      (MixedBackend.parameters RowBackends.reference widthThree pieces)

theorem step_bounded {n : Nat} (state : State n) (piece : Piece n) (prior : Bounded state.script 3) :
    Bounded (step true state piece).script 3 := by
  simpa only [step,run,compile] using
      (MixedBackend.step_bounded RowBackends.reference state piece prior)

theorem run_bounded {n : Nat} (pieces : List (Piece n)) (state : State n) (prior : Bounded state.script 3) :
    Bounded (run true pieces state).script 3 := by
  simpa only [step,run,compile] using
      (MixedBackend.run_bounded RowBackends.reference pieces state prior)

theorem bounded {n : Nat} (pieces : List (Piece n)) : Bounded (compile true pieces).script 3 := by
  simpa only [step,run,compile] using
      (MixedBackend.bounded RowBackends.reference pieces)

def output {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) : CNF :=
  MixedBackend.output RowBackends.reference widthThree pieces

def rawWitnesses {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}
      {w : Fin (compile widthThree pieces).dimension → Bool //
        evaluate .cnf (rows (compile widthThree pieces).script) w=true} :=
  MixedBackend.rawWitnesses RowBackends.reference widthThree pieces

def ordinaryWitnesses {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}
      (Solutions satProblem (output widthThree pieces)) :=
  MixedBackend.ordinaryWitnesses RowBackends.reference widthThree pieces

def strictWitnesses {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv (({w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}) × Bool)
      (Solutions satProblem (FiniteCNF.formula ((compile widthThree pieces).dimension+1)
        (CNFFreeBit.rows (rows (compile widthThree pieces).script)))) :=
  MixedBackend.strictWitnesses RowBackends.reference widthThree pieces

theorem count_eq {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    EncodingBounds.modelCount (compile widthThree pieces).dimension (PalomarBridge.formula (output widthThree pieces))=
      ((CanonicalColumns.columns n).values.filter (fun w => pieces.all (fun piece => accepts piece w))).length := by
  simpa only [step,run,compile,output] using
      (MixedBackend.count_eq RowBackends.reference widthThree pieces)

theorem strict_count_eq {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    EncodingBounds.modelCount ((compile widthThree pieces).dimension+1) (PalomarBridge.formula
      (FiniteCNF.formula ((compile widthThree pieces).dimension+1) (CNFFreeBit.rows (rows (compile widthThree pieces).script))))=
      ((CanonicalColumns.columns n).values.filter (fun w => pieces.all (fun piece => accepts piece w))).length*2 := by
  simpa only [step,run,compile,output] using
      (MixedBackend.strict_count_eq RowBackends.reference widthThree pieces)

end NPFormal.MixedBlocks
