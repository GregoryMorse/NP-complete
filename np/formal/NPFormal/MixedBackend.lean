import NPFormal.MixedCore
import NPFormal.RowBackends
import NPFormal.FiniteRegions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MixedBackend
open GadgetSubstitution FunctionalBlocks GuardedPrograms MixedBlocks

def Active (backend : RowBackends.Backend) {n : Nat} : Piece n → Prop
  | .clause _ => True
  | .arithmetic w terms _ _ _ => backend.active w terms.length

def helpers (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) : Piece n → Nat
  | .clause row => PrefixClauses.extras widthThree row
  | .arithmetic w terms bound _ _ => backend.helpers w terms.length bound

def clauses (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) : Piece n → Nat
  | .clause row => 1+3*PrefixClauses.extras widthThree row
  | .arithmetic w terms bound _ _ => backend.clauses w terms.length bound

def literals (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) : Piece n → Nat
  | .clause row => row.length+6*PrefixClauses.extras widthThree row
  | .arithmetic w terms bound _ _ => backend.occurrences w terms.length bound

def step (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (state : State n) : Piece n → State n
  | .clause row =>
    append state (PrefixClauses.emit widthThree (row.map (liftLiteral state.script))).script
  | .arithmetic bitCount terms bound _ _ =>
    append state (backend.compile bitCount
      (WeightedWords.mapTerms (liftLiteral state.script) terms) state.zero bound).script

theorem step_valid (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (state : State n) (piece : Piece n) (w : Fin n → Bool) :
    valid (step backend widthThree state piece).script w=(valid state.script w && accepts piece w) := by
  cases piece with
  | clause row =>
    simp [step,append_valid,PrefixClauses.emit_valid,List.any_map,Function.comp_def,liftLiteral_eval,accepts]
  | arithmetic bitCount terms bound small capacity =>
    have lifted : WeightedWords.mass (WeightedWords.mapTerms (liftLiteral state.script) terms)<2^bitCount := by
      rw [WeightedWords.mapTerms_mass];exact capacity
    change valid (append state (backend.compile bitCount
      (WeightedWords.mapTerms (liftLiteral state.script) terms) state.zero bound).script).script w=_
    rw [append_valid,backend.semantics _ _ _ _ small lifted _ (state.zero_false w)]
    have source : WeightedWords.total (WeightedWords.mapTerms (liftLiteral state.script) terms)
        (Program.eval (program state.script) w)=WeightedWords.total terms w :=
      WeightedWords.lifted_total (program state.script) terms w
    rw [source]
    rfl

theorem step_parameters (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (state : State n) (piece : Piece n) :
    (step backend widthThree state piece).dimension=state.dimension+helpers backend widthThree piece ∧
    (rows (step backend widthThree state piece).script).length=(rows state.script).length+clauses backend widthThree piece ∧
    ((rows (step backend widthThree state piece).script).map List.length).sum=
      ((rows state.script).map List.length).sum+literals backend widthThree piece := by
  cases piece with
  | clause row =>
    have sizes := PrefixClauses.emit_parameters widthThree (row.map (liftLiteral state.script))
    have combined := append_parameters state (PrefixClauses.emit widthThree (row.map (liftLiteral state.script))).script
    simp only [PrefixClauses.extras,List.length_map] at sizes
    change (PrefixClauses.emit widthThree (row.map (liftLiteral state.script))).dimension=_ ∧ _
    change (rows (step backend widthThree state (.clause row)).script).length=_ ∧
      ((rows (step backend widthThree state (.clause row)).script).map List.length).sum=_ at combined
    simp only [helpers,clauses,literals,PrefixClauses.extras]
    omega
  | arithmetic bitCount terms bound small capacity =>
    have sizes := backend.parameters bitCount
      (WeightedWords.mapTerms (liftLiteral state.script) terms) state.zero bound
    rw [WeightedWords.mapTerms_length] at sizes
    have combined := append_parameters state (backend.compile bitCount
      (WeightedWords.mapTerms (liftLiteral state.script) terms) state.zero bound).script
    change (backend.compile bitCount (WeightedWords.mapTerms (liftLiteral state.script) terms) state.zero bound).dimension=_ ∧ _
    change (rows (step backend widthThree state (.arithmetic bitCount terms bound small capacity)).script).length=_ ∧
      ((rows (step backend widthThree state (.arithmetic bitCount terms bound small capacity)).script).map List.length).sum=_ at combined
    simp only [helpers,clauses,literals]
    omega

theorem step_width (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (state : State n) (piece : Piece n)
    (proper : Active backend piece) : ClauseCosts.width (rows (step backend widthThree state piece).script)=
      Nat.max (ClauseCosts.width (rows state.script)) (width widthThree piece) := by
  cases piece with
  | clause row =>
    change ClauseCosts.width (rows (concat state.script
      (PrefixClauses.emit widthThree (row.map (liftLiteral state.script))).script))=_
    rw [concat_width,PrefixClauses.emit_width]
    simp only [List.length_map,MixedBlocks.width]
  | arithmetic bitCount terms bound small capacity =>
    have positive : backend.active bitCount (WeightedWords.mapTerms (liftLiteral state.script) terms).length := by
      simpa only [WeightedWords.mapTerms_length,Active] using proper
    change ClauseCosts.width (rows (concat state.script (backend.compile bitCount
      (WeightedWords.mapTerms (liftLiteral state.script) terms) state.zero bound).script))=_
    rw [concat_width,backend.width_eq _ _ _ _ positive]
    rfl


def run (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) : List (Piece n) → State n → State n
  | [],state => state
  | piece::rest,state => run backend widthThree rest (step backend widthThree state piece)

def compile (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) : State n :=
  run backend widthThree pieces (initial n)

theorem run_valid (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (state : State n) (w : Fin n → Bool) :
    valid (run backend widthThree pieces state).script w=
      (valid state.script w && pieces.all (fun piece => accepts piece w)) := by
  induction pieces generalizing state with
  | nil => simp [run]
  | cons piece rest ih => simp [run,ih,step_valid,Bool.and_assoc]

theorem compile_valid (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (w : Fin n → Bool) :
    valid (compile backend widthThree pieces).script w=pieces.all (fun piece => accepts piece w) := by
  change valid (run backend widthThree pieces (initial n)).script w=_
  rw [run_valid]
  rfl

theorem run_width (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (state : State n)
    (proper : ∀ piece∈pieces,Active backend piece) :
    ClauseCosts.width (rows (run backend widthThree pieces state).script)=
      Nat.max (ClauseCosts.width (rows state.script)) (maximum widthThree pieces) := by
  induction pieces generalizing state with
  | nil => simp [run,maximum]
  | cons piece rest ih =>
    have tail : ∀ item∈rest,Active backend item := fun item member => proper item (List.mem_cons_of_mem _ member)
    rw [run,ih _ tail,step_width backend _ _ _ (proper piece (List.mem_cons_self ..))]
    simp only [maximum,List.map_cons,List.foldr_cons,Nat.max_assoc]

theorem compile_width (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (proper : ∀ piece∈pieces,Active backend piece) :
    ClauseCosts.width (rows (compile backend widthThree pieces).script)=Nat.max 1 (maximum widthThree pieces) := by
  have result := run_width backend widthThree pieces (initial n) proper
  simpa [compile,initial,rows,WordCircuits.falsePrefix,Program.rows,frame,substitute,
    BooleanCells.falseValue,BooleanCells.falseRows,ClauseCosts.width] using result

theorem run_parameters (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (state : State n) :
    (run backend widthThree pieces state).dimension=state.dimension+(pieces.map (helpers backend widthThree)).sum ∧
    (rows (run backend widthThree pieces state).script).length=
      (rows state.script).length+(pieces.map (clauses backend widthThree)).sum ∧
    ((rows (run backend widthThree pieces state).script).map List.length).sum=
      ((rows state.script).map List.length).sum+(pieces.map (literals backend widthThree)).sum := by
  induction pieces generalizing state with
  | nil => simp [run]
  | cons piece rest ih =>
    have first := step_parameters backend widthThree state piece
    have later := ih (step backend widthThree state piece)
    simp only [run,List.map_cons,List.sum_cons]
    omega

theorem parameters (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    (compile backend widthThree pieces).dimension=n+1+(pieces.map (helpers backend widthThree)).sum ∧
    (rows (compile backend widthThree pieces).script).length=1+(pieces.map (clauses backend widthThree)).sum ∧
    ((rows (compile backend widthThree pieces).script).map List.length).sum=1+(pieces.map (literals backend widthThree)).sum := by
  simpa [compile,initial,rows,WordCircuits.falsePrefix,Program.rows,frame,BooleanCells.falseValue,
    BooleanCells.falseRows,substitute] using run_parameters backend widthThree pieces (initial n)

theorem step_bounded (backend : RowBackends.Backend) {n : Nat} (state : State n) (piece : Piece n) (prior : Bounded state.script 3) :
    Bounded (step backend true state piece).script 3 := by
  cases piece with
  | clause row =>
    exact concat_bounded state.script (PrefixClauses.compile (row.map (liftLiteral state.script))).script 3
      prior (PrefixClauses.bounded _)
  | arithmetic bitCount terms bound small capacity =>
    exact concat_bounded state.script
      (backend.compile bitCount (WeightedWords.mapTerms (liftLiteral state.script) terms) state.zero bound).script 3
      prior (backend.bounded _ _ _ _)

theorem run_bounded (backend : RowBackends.Backend) {n : Nat} (pieces : List (Piece n)) (state : State n) (prior : Bounded state.script 3) :
    Bounded (run backend true pieces state).script 3 := by
  induction pieces generalizing state with
  | nil => exact prior
  | cons piece rest ih => exact ih (step backend true state piece) (step_bounded backend state piece prior)

theorem bounded (backend : RowBackends.Backend) {n : Nat} (pieces : List (Piece n)) : Bounded (compile backend true pieces).script 3 :=
  run_bounded backend pieces (initial n) ⟨trivial,BooleanCells.false_width n⟩

def output (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) : CNF :=
  GuardedPrograms.output (compile backend widthThree pieces).script

def rawWitnesses (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}
      {w : Fin (compile backend widthThree pieces).dimension → Bool //
        evaluate .cnf (rows (compile backend widthThree pieces).script) w=true} :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (compile backend widthThree pieces).script w=true
    rw [compile_valid])).trans (GuardedPrograms.rawWitnesses (compile backend widthThree pieces).script)

def ordinaryWitnesses (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}
      (Solutions satProblem (output backend widthThree pieces)) :=
  (rawWitnesses backend widthThree pieces).trans
    (FiniteCNF.formulaWitnesses (compile backend widthThree pieces).dimension (rows (compile backend widthThree pieces).script))

def strictWitnesses (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv (({w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}) × Bool)
      (Solutions satProblem (FiniteCNF.formula ((compile backend widthThree pieces).dimension+1)
        (CNFFreeBit.rows (rows (compile backend widthThree pieces).script)))) :=
  taggedWitnesses (rows (compile backend widthThree pieces).script) (rawWitnesses backend widthThree pieces)

theorem count_eq (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    EncodingBounds.modelCount (compile backend widthThree pieces).dimension (PalomarBridge.formula (output backend widthThree pieces))=
      ((CanonicalColumns.columns n).values.filter (fun w => pieces.all (fun piece => accepts piece w))).length := by
  have counted := OrdinaryCNF.count_of_equiv _ (ordinaryWitnesses backend widthThree pieces)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => pieces.all (fun piece => accepts piece w)))
  exact counted.trans (FiniteModels.filterEnumeration_length _ _)

theorem strict_count_eq (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    EncodingBounds.modelCount ((compile backend widthThree pieces).dimension+1) (PalomarBridge.formula
      (FiniteCNF.formula ((compile backend widthThree pieces).dimension+1) (CNFFreeBit.rows (rows (compile backend widthThree pieces).script))))=
      ((CanonicalColumns.columns n).values.filter (fun w => pieces.all (fun piece => accepts piece w))).length*2 := by
  have counted := tagged_count (rows (compile backend widthThree pieces).script) (rawWitnesses backend widthThree pieces)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => pieces.all (fun piece => accepts piece w)))
  exact counted.trans (congrArg (fun v : Nat => v*2) (FiniteModels.filterEnumeration_length _ _))

theorem reference_helpers {n : Nat} (widthThree : Bool) (piece : Piece n) :
    helpers RowBackends.reference widthThree piece=MixedBlocks.helpers widthThree piece := by
  cases piece <;> rfl

theorem reference_clauses {n : Nat} (widthThree : Bool) (piece : Piece n) :
    clauses RowBackends.reference widthThree piece=MixedBlocks.clauses widthThree piece := by
  cases piece <;> rfl

theorem reference_literals {n : Nat} (widthThree : Bool) (piece : Piece n) :
    literals RowBackends.reference widthThree piece=MixedBlocks.literals widthThree piece := by
  cases piece <;> rfl

theorem reference_active {n : Nat} (piece : Piece n) :
    Active RowBackends.reference piece ↔ Nondegenerate piece := by
  cases piece <;> rfl

theorem reference_prices {n : Nat} (widthThree : Bool) :
    (helpers RowBackends.reference widthThree : Piece n → Nat)=MixedBlocks.helpers widthThree ∧
    (clauses RowBackends.reference widthThree : Piece n → Nat)=MixedBlocks.clauses widthThree ∧
    (literals RowBackends.reference widthThree : Piece n → Nat)=MixedBlocks.literals widthThree :=
  ⟨funext (reference_helpers widthThree),funext (reference_clauses widthThree),funext (reference_literals widthThree)⟩

theorem piece_price_le (left right : RowBackends.Backend) (le : RowBackends.PriceLe left right)
    {n : Nat} (widthThree : Bool) (piece : Piece n) :
    helpers left widthThree piece≤helpers right widthThree piece ∧
    clauses left widthThree piece≤clauses right widthThree piece ∧
    literals left widthThree piece≤literals right widthThree piece := by
  cases piece with
  | clause row => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | arithmetic w terms bound small capacity => exact le w terms.length bound

theorem compile_price_le (left right : RowBackends.Backend) (le : RowBackends.PriceLe left right)
    {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    (compile left widthThree pieces).dimension≤(compile right widthThree pieces).dimension ∧
    (rows (compile left widthThree pieces).script).length≤(rows (compile right widthThree pieces).script).length ∧
    ((rows (compile left widthThree pieces).script).map List.length).sum≤
      ((rows (compile right widthThree pieces).script).map List.length).sum := by
  have a := parameters left widthThree pieces
  have b := parameters right widthThree pieces
  have h := FiniteRegions.mass_le pieces (helpers left widthThree) (helpers right widthThree)
    (fun p _ => (piece_price_le left right le widthThree p).1)
  have m := FiniteRegions.mass_le pieces (clauses left widthThree) (clauses right widthThree)
    (fun p _ => (piece_price_le left right le widthThree p).2.1)
  have l := FiniteRegions.mass_le pieces (literals left widthThree) (literals right widthThree)
    (fun p _ => (piece_price_le left right le widthThree p).2.2)
  dsimp only [FiniteRegions.mass] at h m l
  omega

end NPFormal.MixedBackend
