import SatQuadraticTape
import SatQuadraticCompiler
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatCutTape
open GadgetSubstitution FunctionalBlocks GuardedPrograms SatQuadraticTape

def emitRow {n : Nat} (p : Plan n) (row : List (Wire p.dim)) : Plan n :=
  match row with
  | [] => appendTerminal p .empty
  | [a] => appendTerminal p (.unit a)
  | a::b::rest =>
    emitRow (appendOr p a b) (helper p.dim 1 0::rest.map (signedInput (h:=1)))
termination_by row.length
decreasing_by
  exact (show (helper p.dim 1 0::rest.map (signedInput (h:=1))).length < (a::b::rest).length by simp)

theorem emit_row_dim {n : Nat} (p : Plan n) (row : List (Wire p.dim)) :
    (emitRow p row).dim=p.dim+(row.length-1) := by
  match row with
  | [] | [_] => rw [emitRow]; rfl
  | a::b::rest =>
    rw [emitRow,emit_row_dim]
    simp only [appendOr,List.length_cons,List.length_map]
    omega
termination_by row.length
decreasing_by
  exact (show (helper p.dim 1 0::rest.map (signedInput (h:=1))).length < (a::b::rest).length by simp)

theorem emit_row_valid {n : Nat} (p : Plan n) (row : List (Wire p.dim)) (w : Fin n → Bool) :
    valid (emitRow p row).script w =
      (valid p.script w && row.any (fun l => l.eval (Program.eval (program p.script) w))) := by
  match row with
  | [] => rw [emitRow,terminal_valid]; rfl
  | [a] => rw [emitRow,terminal_valid]; rfl
  | a::b::rest =>
    rw [emitRow,emit_row_valid]
    simp [appendOr,program,Program.eval,BooleanCells.disj,BooleanCells.values,
      List.any_map,Function.comp_def,Bool.or_assoc]
termination_by row.length
decreasing_by
  exact (show (helper p.dim 1 0::rest.map (signedInput (h:=1))).length < (a::b::rest).length by simp)

def emit {n : Nat} (p : Plan n) : Formula (Fin n) → Plan n
  | [] => p
  | row::rest => emit (emitRow p (row.map (liftLiteral p.script))) rest

def helpers {n : Nat} (rows : Formula (Fin n)) : Nat := (rows.map (fun row => row.length-1)).sum

theorem emit_dim {n : Nat} (p : Plan n) (source : Formula (Fin n)) :
    (emit p source).dim=p.dim+helpers source := by
  induction source generalizing p with
  | nil => rfl
  | cons row rest ih => simp [emit,ih,emit_row_dim,helpers,Nat.add_assoc]

theorem emit_valid {n : Nat} (p : Plan n) (source : Formula (Fin n)) (w : Fin n → Bool) :
    valid (emit p source).script w = (valid p.script w && evaluate .cnf source w) := by
  induction source generalizing p with
  | nil => simp [emit,evaluate]
  | cons row rest ih =>
    simp [emit,ih,emit_row_valid,evaluate,rowTruth,List.any_map,Function.comp_def,Bool.and_assoc]

theorem complemented_and (a b z : Bool) :
    let bit := QuadraticOrPenalty.bit
    (bit (!a))*(bit (!b))-2*(bit (!a))*(bit (!z))-2*(bit (!b))*(bit (!z))+3*(bit (!z)) =
      QuadraticOrPenalty.direct.value a b z := by
  cases a <;> cases b <;> cases z <;> rfl

def plan (p : CNF) : Plan p.n := emit (start p.n) (SatQuadraticCompiler.sourceRows p)

def instanceOf (p : CNF) : QuadraticBridge.Instance := QuadraticNormalize.output (plan p).polynomial

theorem valid (p : CNF) (w : Fin p.n → Bool) :
    p.Satisfied w ↔ GuardedPrograms.valid (plan p).script w=true := by
  rw [plan,emit_valid]
  have init : GuardedPrograms.valid (start p.n).script w=true := rfl
  rw [init,Bool.true_and,PalomarBridge.satisfied_iff_all]
  simp only [SatQuadraticCompiler.sourceRows,evaluate,rowTruth,List.all_map,List.any_map,Function.comp_def]
  rfl

theorem energy (p : CNF) (w : Fin (plan p).dim → Bool) :
    0≤QuadraticBridge.value (instanceOf p) w ∧
      (QuadraticBridge.accepts (instanceOf p) w ↔ evaluate .cnf (rows (plan p).script) w=true) := by
  have semantics := (plan p).correct w
  have normalized : QuadraticBridge.value (instanceOf p) w=QuadraticMonomials.eval (plan p).polynomial w :=
    QuadraticNormalize.normalize_value _ _
  have budget : (instanceOf p).budget=0 := rfl
  unfold QuadraticBridge.accepts
  rw [budget,normalized]
  exact ⟨by omega,⟨fun h => semantics.2.mp (by omega),fun h => by have h₀ := semantics.2.mpr h; omega⟩⟩

def witnesses (p : CNF) : WitnessEquiv (Solutions satProblem p) (Solutions QuadraticBridge.problem (instanceOf p)) :=
  (((WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (valid p)).trans
    (GuardedPrograms.rawWitnesses (plan p).script)).trans
      ((WitnessEquiv.refl (Fin (plan p).dim → Bool)).restrict _ _ (fun w => (energy p w).2.symm))

def reduction : ParsimoniousReduction satProblem QuadraticBridge.problem := ⟨instanceOf,witnesses⟩

theorem variables (p : CNF) : (instanceOf p).n=p.n+(p.clauses.map (fun row => row.length-1)).sum := by
  change (emit (start p.n) (SatQuadraticCompiler.sourceRows p)).dim = _
  simp [emit_dim,helpers,SatQuadraticCompiler.sourceRows,start,List.map_map,Function.comp_def]

end NPFormal.SatCutTape
