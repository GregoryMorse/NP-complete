import NPFormal.HybridCore
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.HybridBackend
open GadgetSubstitution FunctionalBlocks GuardedPrograms MixedBlocks HybridCompiler

theorem direct_prices (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool)
    (pieces : List (Piece n)) (none : hasArithmetic pieces=false) :
    pieces.map (MixedBackend.helpers backend widthThree)=pieces.map (helpers widthThree) ∧
    pieces.map (MixedBackend.clauses backend widthThree)=pieces.map (clauses widthThree) ∧
    pieces.map (MixedBackend.literals backend widthThree)=pieces.map (literals widthThree) := by
  induction pieces with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons piece rest ih =>
    cases piece with
    | clause row =>
      have tail : hasArithmetic rest=false := by simpa [hasArithmetic,arithmetic] using none
      have later := ih tail
      simp only [List.map_cons,MixedBackend.helpers,MixedBackend.clauses,MixedBackend.literals,
        helpers,clauses,literals,later.1,later.2.1,later.2.2,and_self]
    | arithmetic w terms b small capacity => simp [hasArithmetic,arithmetic] at none

theorem direct_costs (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool)
    (pieces : List (Piece n)) (none : hasArithmetic pieces=false) :
    ClausePrograms.helpers widthThree (directClauses pieces)=
      (pieces.map (MixedBackend.helpers backend widthThree)).sum ∧
    (directClauses pieces).length+3*ClausePrograms.helpers widthThree (directClauses pieces)=
      (pieces.map (MixedBackend.clauses backend widthThree)).sum ∧
    ((directClauses pieces).map List.length).sum+6*ClausePrograms.helpers widthThree (directClauses pieces)=
      (pieces.map (MixedBackend.literals backend widthThree)).sum := by
  have prices := direct_prices backend widthThree pieces none
  rw [prices.1,prices.2.1,prices.2.2]
  exact HybridCompiler.direct_costs widthThree pieces none

def compile (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) : PrefixClauses.Result n :=
  if hasArithmetic pieces then
    let state := MixedBackend.compile backend widthThree pieces
    ⟨state.dimension,state.script⟩
  else ClausePrograms.compile widthThree (directClauses pieces)

theorem compile_false (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (none : hasArithmetic pieces=false) :
    compile backend widthThree pieces=ClausePrograms.compile widthThree (directClauses pieces) := by
  unfold compile
  rw [none]
  rfl

theorem compile_true (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (some : hasArithmetic pieces=true) : compile backend widthThree pieces=
      ⟨(MixedBackend.compile backend widthThree pieces).dimension,(MixedBackend.compile backend widthThree pieces).script⟩ := by
  unfold compile
  rw [some]
  rfl

theorem compile_valid (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (w : Fin n → Bool) :
    valid (compile backend widthThree pieces).script w=pieces.all (fun piece => accepts piece w) := by
  cases flag : hasArithmetic pieces with
  | false =>
    rw [compile,flag]
    exact (ClausePrograms.compile_valid _ _ _).trans (direct_semantics pieces flag w)
  | true =>
    rw [compile,flag]
    exact MixedBackend.compile_valid backend widthThree pieces w

theorem parameters (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    (compile backend widthThree pieces).dimension=n+constant pieces+(pieces.map (MixedBackend.helpers backend widthThree)).sum ∧
    (rows (compile backend widthThree pieces).script).length=constant pieces+(pieces.map (MixedBackend.clauses backend widthThree)).sum ∧
    ((rows (compile backend widthThree pieces).script).map List.length).sum=constant pieces+(pieces.map (MixedBackend.literals backend widthThree)).sum := by
  cases flag : hasArithmetic pieces with
  | false =>
    have costs := direct_costs backend widthThree pieces flag
    have source := ClausePrograms.parameters widthThree (directClauses pieces)
    rw [compile_false backend widthThree pieces flag]
    simp only [constant,flag,Bool.false_eq_true,↓reduceIte,Nat.add_zero,Nat.zero_add]
    omega
  | true =>
    rw [compile_true backend widthThree pieces flag]
    simpa only [constant,flag,↓reduceIte] using MixedBackend.parameters backend widthThree pieces

theorem bounded (backend : RowBackends.Backend) {n : Nat} (pieces : List (Piece n)) : Bounded (compile backend true pieces).script 3 := by
  cases flag : hasArithmetic pieces with
  | false => rw [compile_false backend true pieces flag];exact ClausePrograms.bounded (directClauses pieces)
  | true => rw [compile_true backend true pieces flag];exact MixedBackend.bounded backend pieces

theorem compile_width (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (proper : ∀ piece∈pieces,MixedBackend.Active backend piece) :
    ClauseCosts.width (rows (compile backend widthThree pieces).script)=MixedBlocks.maximum widthThree pieces := by
  cases flag : hasArithmetic pieces with
  | false =>
    rw [compile_false backend widthThree pieces flag,ClausePrograms.compile_width]
    unfold ClausePrograms.maximum MixedBlocks.maximum
    rw [direct_widths widthThree pieces flag]
  | true =>
    rw [compile_true backend widthThree pieces flag]
    change ClauseCosts.width (rows (MixedBackend.compile backend widthThree pieces).script)=_
    rw [MixedBackend.compile_width backend _ _ proper]
    exact Nat.max_eq_right (Nat.le_trans (by decide : 1≤3) (arithmetic_width widthThree pieces flag))

def output (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) : CNF :=
  GuardedPrograms.output (compile backend widthThree pieces).script

def rawWitnesses (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}
      {w : Fin (compile backend widthThree pieces).dimension → Bool // evaluate .cnf (rows (compile backend widthThree pieces).script) w=true} :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (compile backend widthThree pieces).script w=true
    rw [compile_valid])).trans (GuardedPrograms.rawWitnesses (compile backend widthThree pieces).script)

def ordinaryWitnesses (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}
      (Solutions satProblem (output backend widthThree pieces)) :=
  (rawWitnesses backend widthThree pieces).trans
    (FiniteCNF.formulaWitnesses (compile backend widthThree pieces).dimension (rows (compile backend widthThree pieces).script))

theorem encode_eval (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (w : {w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}) :
    ((ordinaryWitnesses backend widthThree pieces).encode w).val=
      Program.eval (program (compile backend widthThree pieces).script) w.val := by
  change ((GuardedPrograms.rawWitnesses (compile backend widthThree pieces).script).encode ⟨w.val,_⟩).val=_
  exact GuardedPrograms.encode_eval _ _

def strictWitnesses (backend : RowBackends.Backend) {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    WitnessEquiv (({w : Fin n → Bool // pieces.all (fun piece => accepts piece w)=true}) × Bool)
      (Solutions satProblem (FiniteCNF.formula ((compile backend widthThree pieces).dimension+1)
        (CNFFreeBit.rows (rows (compile backend widthThree pieces).script)))) :=
  taggedWitnesses (rows (compile backend widthThree pieces).script) (rawWitnesses backend widthThree pieces)

theorem compile_price_le (left right : RowBackends.Backend) (le : RowBackends.PriceLe left right)
    {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    (compile left widthThree pieces).dimension≤(compile right widthThree pieces).dimension ∧
    (rows (compile left widthThree pieces).script).length≤(rows (compile right widthThree pieces).script).length ∧
    ((rows (compile left widthThree pieces).script).map List.length).sum≤
      ((rows (compile right widthThree pieces).script).map List.length).sum := by
  cases flag : hasArithmetic pieces with
  | false =>
    rw [compile_false left _ _ flag,compile_false right _ _ flag]
    exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | true =>
    rw [compile_true left _ _ flag,compile_true right _ _ flag]
    exact MixedBackend.compile_price_le left right le widthThree pieces

end NPFormal.HybridBackend
