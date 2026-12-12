import SatPortClauses
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatPorts
open PortGraphs SatPortClauses TypedGraphRoutes

def impossible (directed : Bool) : (cycleProblem directed).Instance :=
  ⟨⟨0,directed,fun i _ => Fin.elim0 i⟩,rfl⟩

def emptyConjunction (directed : Bool) : (cycleProblem directed).Instance :=
  ⟨PathCycleSemantics.constant directed,rfl⟩

theorem empty_clause_false (f : CNF) (bad : ExactOneEmission.bad f=true) (w : Solutions satProblem f) : False := by
  have hit : f.clauses.any List.isEmpty=true := bad
  obtain ⟨c,member,isEmpty⟩ := List.any_eq_true.mp hit
  have zero := List.isEmpty_iff.mp isEmpty
  have all := (PalomarBridge.satisfied_iff_all f w.val).mp w.property
  have forced := List.all_eq_true.mp all c member
  rw [zero] at forced
  exact Bool.noConfusion forced

theorem good_zero_clauses (f : CNF) (good : ExactOneEmission.bad f=false) (size : f.n=0) :
    f.clauses=[] := by
  by_cases empty : f.clauses=[]
  · exact empty
  obtain ⟨row,_,rows⟩ := List.exists_cons_of_ne_nil empty
  have someRow : row ∈ f.clauses := by rw [rows]; exact List.mem_cons_self ..
  have rowGood : row.isEmpty=false := Bool.eq_false_iff.mpr (List.any_eq_false.mp good row someRow)
  have nonemptyRow := List.isEmpty_eq_false_iff.mp rowGood
  obtain ⟨lit,rest,found⟩ := List.exists_cons_of_ne_nil nonemptyRow
  have bad := lit.index.isLt
  omega

def zeroWord (f : CNF) (good : ExactOneEmission.bad f=false) (size : f.n=0) : Solutions satProblem f :=
  ⟨fun _ => false,(PalomarBridge.satisfied_iff_all f _).mpr (by rw [good_zero_clauses f good size]; rfl)⟩

theorem zeroWord_unique (f : CNF) (good : ExactOneEmission.bad f=false) (size : f.n=0)
    (w : Solutions satProblem f) : w=zeroWord f good size := by
  apply Subtype.ext
  funext i
  have := i.isLt
  omega

def emptyWitnesses (directed : Bool) (f : CNF) (good : ExactOneEmission.bad f=false) (size : f.n=0) :
    WitnessEquiv (Solutions satProblem f) (Solutions (cycleProblem directed) (emptyConjunction directed)) where
  encode _ := PathCycleSemantics.tinyCycle directed
  decode _ := zeroWord f good size
  decode_encode w := (zeroWord_unique f good size w).symm
  encode_decode w := (PathCycleSemantics.tinyCycle_unique directed w).symm

theorem impossible_false (directed : Bool) (w : Solutions (cycleProblem directed) (impossible directed)) : False :=
  HamiltonianEncoding.small_source _ (by cases directed <;> decide) w

def impossibleWitnesses (directed : Bool) (f : CNF) (bad : ExactOneEmission.bad f=true) :
    WitnessEquiv (Solutions satProblem f) (Solutions (cycleProblem directed) (impossible directed)) where
  encode w := (empty_clause_false f bad w).elim
  decode w := (impossible_false directed w).elim
  decode_encode w := (empty_clause_false f bad w).elim
  encode_decode w := (impossible_false directed w).elim

theorem exactInput_live (f : CNF) (ok : ExactOneEmission.bad f=false) (live : 0<f.n) :
    0<(tripleInput f ok).n := Nat.lt_of_lt_of_le live (dimension_at_least f ok)

def output (directed mandatory : Bool) (f : CNF) : (cycleProblem directed).Instance :=
  if ok : ExactOneEmission.bad f=false then
    if live : 0<f.n then
      if mandatory then graph directed (tripleInput f ok) (rowOrder f ok) true (exactInput_live f ok live)
      else graph directed f (WitnessEquiv.refl _) false live
    else emptyConjunction directed
  else impossible directed

def exact (directed : Bool) : ParsimoniousReduction satProblem (cycleProblem directed) where
  map := output directed true
  witnesses f := by
    by_cases ok : ExactOneEmission.bad f=false
    · by_cases live : 0<f.n
      · simp only [output,dite_eq_left ok,dite_eq_left live,ite_true]
        exact (exactInputWitnesses f ok).trans (PortGraphs.exact directed (tripleInput f ok) (rowOrder f ok)
          (exactInput_live f ok live))
      · simpa only [output,dite_eq_left ok,dite_eq_right live] using emptyWitnesses directed f ok (by omega)
    · have bad : ExactOneEmission.bad f=true := Bool.eq_true_of_ne_false ok
      simpa only [output,dite_eq_right ok] using impossibleWitnesses directed f bad

def exactThree (directed : Bool) : ParsimoniousReduction NumericRoutes.threeSatProblem (cycleProblem directed) :=
  TypedCNF.inclusion.trans (exact directed)

def decision (directed : Bool) : DecisionReduction satProblem (cycleProblem directed) where
  map := output directed false
  correct f := by
    by_cases ok : ExactOneEmission.bad f=false
    · by_cases live : 0<f.n
      · simp only [output,dite_eq_left ok,dite_eq_left live,Bool.false_eq_true,ite_false]
        exact PortGraphs.decision directed f (WitnessEquiv.refl _) live
      · simp only [output,dite_eq_left ok,dite_eq_right live]
        let e := emptyWitnesses directed f ok (by omega)
        exact ⟨fun ⟨w⟩ => ⟨e.encode w⟩,fun ⟨w⟩ => ⟨e.decode w⟩⟩
    · simp only [output,dite_eq_right ok]
      exact ⟨fun ⟨w⟩ => (empty_clause_false f (Bool.eq_true_of_ne_false ok) w).elim,
        fun ⟨w⟩ => (impossible_false directed w).elim⟩

end NPFormal.SatPorts
