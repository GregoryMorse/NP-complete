import NPFormal.TypedCNF
import SatQuadraticTape
import QuadraticNormalize
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatQuadraticCompiler
open GadgetSubstitution FunctionalBlocks GuardedPrograms SatQuadraticTape

def sourceRows (p : CNF) : Formula (Fin p.n) :=
  p.clauses.map (List.map (fun l => ⟨l.index,l.positive⟩))

theorem source_round_trip (p : CNF) : FiniteCNF.formula p.n (sourceRows p)=p := by
  have literal (l : Literal p.n) : (⟨l.index,l.positive⟩ : Literal p.n)=l := by cases l; rfl
  cases p
  simp [FiniteCNF.formula,sourceRows,List.map_map,Function.comp_def,literal]

def plan (p : CNF) : Plan p.n := emit (start p.n) (sourceRows p)

theorem valid (p : CNF) (w : Fin p.n → Bool) :
    p.Satisfied w ↔ GuardedPrograms.valid (plan p).script w=true := by
  rw [plan,emit_valid]
  have init : GuardedPrograms.valid (start p.n).script w=true := rfl
  rw [init,Bool.true_and]
  rw [PalomarBridge.satisfied_iff_all]
  simp only [sourceRows,evaluate,rowTruth,List.all_map,List.any_map,Function.comp_def]
  rfl

def instanceOf (p : CNF) : QuadraticBridge.Instance := QuadraticNormalize.output (plan p).polynomial

theorem energy (p : CNF) (w : Fin (plan p).dim → Bool) :
    0≤QuadraticBridge.value (instanceOf p) w ∧
      (QuadraticBridge.accepts (instanceOf p) w ↔
        evaluate .cnf (rows (plan p).script) w=true) := by
  have semantics := (plan p).correct w
  have same := QuadraticNormalize.normalize_value (plan p).polynomial w
  change QuadraticBridge.value (instanceOf p) w=QuadraticMonomials.eval (plan p).polynomial w at same
  have budget : (instanceOf p).budget=0 := rfl
  unfold QuadraticBridge.accepts
  rw [budget,same]
  exact ⟨by omega,⟨fun h => semantics.2.mp (by omega),fun h => by have h₀ := semantics.2.mpr h; omega⟩⟩

def witnesses (p : CNF) : WitnessEquiv (Solutions satProblem p) (Solutions QuadraticBridge.problem (instanceOf p)) :=
  (((WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (valid p)).trans
    (GuardedPrograms.rawWitnesses (plan p).script)).trans
      ((WitnessEquiv.refl (Fin (plan p).dim → Bool)).restrict _ _ (fun w => (energy p w).2.symm))

def sat : ParsimoniousReduction satProblem QuadraticBridge.problem :=
  ⟨instanceOf,witnesses⟩

def three : ParsimoniousReduction NumericRoutes.threeSatProblem QuadraticBridge.problem :=
  TypedCNF.inclusion.trans sat

theorem encode (p : CNF) (w : Solutions satProblem p) :
    ((witnesses p).encode w).val=Program.eval (program (plan p).script) w.val :=
  GuardedPrograms.encode_eval (plan p).script ⟨w.val,(valid p w.val).mp w.property⟩

theorem decode (p : CNF) (w : Solutions QuadraticBridge.problem (instanceOf p)) (i : Fin p.n) :
    ((witnesses p).decode w).val i=w.val (Program.sourceIndex (program (plan p).script) i) := by
  have agree := congrArg Subtype.val ((witnesses p).encode_decode w)
  rw [encode] at agree
  have first := Program.source_preserved (program (plan p).script) ((witnesses p).decode w).val i
  exact first.symm.trans (congrFun agree _)

theorem variables (p : CNF) : (instanceOf p).n=p.n+(p.clauses.map (fun row => row.length-2)).sum := by
  change (emit (start p.n) (sourceRows p)).dim = _
  simp [emit_dim,helpers,sourceRows,start,List.map_map,Function.comp_def]

end NPFormal.SatQuadraticCompiler
