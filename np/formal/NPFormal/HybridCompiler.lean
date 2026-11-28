import NPFormal.HybridBackend
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.HybridCompiler
open GadgetSubstitution FunctionalBlocks GuardedPrograms MixedBlocks

-- Reference specialization of the shared hybrid compiler.

def compile {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) : PrefixClauses.Result n :=
  HybridBackend.compile RowBackends.reference widthThree pieces

theorem compile_false {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (none : hasArithmetic pieces=false) :
    compile widthThree pieces=ClausePrograms.compile widthThree (directClauses pieces) := by
  simpa only [compile] using
    (HybridBackend.compile_false RowBackends.reference widthThree pieces none)

theorem compile_true {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (some : hasArithmetic pieces=true) : compile widthThree pieces=
      ⟨(MixedBlocks.compile widthThree pieces).dimension,(MixedBlocks.compile widthThree pieces).script⟩ := by
  simpa only [compile,MixedBlocks.compile] using
    (HybridBackend.compile_true RowBackends.reference widthThree pieces some)

theorem compile_valid {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (w : Fin n → Bool) :
    valid (compile widthThree pieces).script w=pieces.all (fun piece => accepts piece w) := by
  simpa only [compile] using
    (HybridBackend.compile_valid RowBackends.reference widthThree pieces w)

theorem parameters {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    (compile widthThree pieces).dimension=n+constant pieces+(pieces.map (helpers widthThree)).sum ∧
    (rows (compile widthThree pieces).script).length=constant pieces+(pieces.map (clauses widthThree)).sum ∧
    ((rows (compile widthThree pieces).script).map List.length).sum=constant pieces+(pieces.map (literals widthThree)).sum := by
  simpa only [compile,(MixedBackend.reference_prices widthThree).1,(MixedBackend.reference_prices widthThree).2.1,(MixedBackend.reference_prices widthThree).2.2] using
    (HybridBackend.parameters RowBackends.reference widthThree pieces)

theorem grouped_parameters {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    (compile widthThree pieces).dimension=n+constant pieces+3*(totals widthThree pieces).weightedBits+
      (totals widthThree pieces).comparisonGates+(totals widthThree pieces).prefixHelpers ∧
    (rows (compile widthThree pieces).script).length=constant pieces+10*(totals widthThree pieces).weightedBits+
      3*(totals widthThree pieces).comparisonGates+(totals widthThree pieces).zeroChecks+
      (totals widthThree pieces).clauseCount+3*(totals widthThree pieces).prefixHelpers ∧
    ((rows (compile widthThree pieces).script).map List.length).sum=constant pieces+30*(totals widthThree pieces).weightedBits+
      7*(totals widthThree pieces).comparisonGates+2*(totals widthThree pieces).zeroChecks+
      (totals widthThree pieces).clauseLiterals+6*(totals widthThree pieces).prefixHelpers := by
  have sizes := parameters widthThree pieces
  have expanded := total_costs widthThree pieces
  omega

theorem bounded {n : Nat} (pieces : List (Piece n)) : Bounded (compile true pieces).script 3 := by
  simpa only [compile] using
    (HybridBackend.bounded RowBackends.reference pieces)

theorem compile_width {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (proper : ∀ piece∈pieces,Nondegenerate piece) :
    ClauseCosts.width (rows (compile widthThree pieces).script)=MixedBlocks.maximum widthThree pieces := by
  simpa only [compile] using
    (HybridBackend.compile_width RowBackends.reference widthThree pieces (fun p hp => (MixedBackend.reference_active p).mpr (proper p hp)))

def output {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) : CNF :=
  HybridBackend.output RowBackends.reference widthThree pieces

def rawWitnesses {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}
      {w : Fin (compile widthThree pieces).dimension → Bool // evaluate .cnf (rows (compile widthThree pieces).script) w=true} :=
  HybridBackend.rawWitnesses RowBackends.reference widthThree pieces

def ordinaryWitnesses {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}
      (Solutions satProblem (output widthThree pieces)) :=
  HybridBackend.ordinaryWitnesses RowBackends.reference widthThree pieces

theorem encode_eval {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (w : {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}) :
    ((ordinaryWitnesses widthThree pieces).encode w).val=
      Program.eval (program (compile widthThree pieces).script) w.val := by
  simpa only [compile,output,ordinaryWitnesses] using
    (HybridBackend.encode_eval RowBackends.reference widthThree pieces w)

def strictWitnesses {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv (({w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}) × Bool)
      (Solutions satProblem (FiniteCNF.formula ((compile widthThree pieces).dimension+1)
        (CNFFreeBit.rows (rows (compile widthThree pieces).script)))) :=
  HybridBackend.strictWitnesses RowBackends.reference widthThree pieces

end NPFormal.HybridCompiler
