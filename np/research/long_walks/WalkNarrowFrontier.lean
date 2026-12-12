import WalkGuardedPrefix
import OneHotNarrowComparison
import CNFIndependentTag
import FiniteRouteFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkNarrowFrontier
open WalkLiveCNF (Live liveProblem)
open WalkDomains (exactlyOneRows)
open VariableOneHot (Cost)
open OneHotNarrowComparison (ofTape)

inductive Recipe where
  | compact | guarded | full
  deriving DecidableEq

def recipes : List Recipe := [.compact,.guarded,.full]

def build (cyclic : Bool) : Recipe → ParsimoniousReduction (liveProblem cyclic) NumericRoutes.threeSatProblem
  | .compact => WalkWidth.three cyclic true
  | .guarded => WalkGuardedPrefix.live cyclic
  | .full => (WalkLiveCNF.reduction cyclic false false).trans TypedCNF.exactPrefix

def result {cyclic : Bool} (g : Live cyclic) (r : Recipe) : CNF :=
  ((build cyclic r).map g).val

def cost {cyclic : Bool} (g : Live cyclic) (r : Recipe) : Cost := ofTape (result g r)

def arities {cyclic : Bool} (g : Live cyclic) : List Nat :=
  (exactlyOneRows g.graph cyclic).map List.length

def excess {cyclic : Bool} (g : Live cyclic) : Nat := ((arities g).map OneHotPrefixCosts.extra).sum
def gap {cyclic : Bool} (g : Live cyclic) : Nat := ((arities g).map OneHotPrefixCosts.lost).sum

theorem assertions_short {cyclic : Bool} (g : Live cyclic) :
    ∀ c∈WalkClauseRows.assertions g.graph cyclic g.order,c.length≤3 := by
  intro c found
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp found
  simpa only [List.length_map] using WalkWidth.test_width g.graph cyclic g.order old mem

theorem guarded_gap {cyclic : Bool} (g : Live cyclic) :
    (cost g .guarded).helpers=(cost g .compact).helpers ∧
    (cost g .guarded).clauses=(cost g .compact).clauses+gap g ∧
    (cost g .guarded).occurrences=(cost g .compact).occurrences+2*gap g ∧
    (cost g .guarded).width=(cost g .compact).width :=
  OneHotNarrowComparison.front_gap (exactlyOneRows g.graph cyclic)
    (WalkClauseRows.assertions g.graph cyclic g.order) (assertions_short g)

theorem emitted_excess {cyclic : Bool} (g : Live cyclic) :
    FlatCompiler.auxiliaries (PalomarBridge.formula (WalkLiveCNF.output g.graph cyclic false false g.order))=
      excess g :=
  OneHotNarrowComparison.actual_excess (exactlyOneRows g.graph cyclic)
    (WalkClauseRows.assertions g.graph cyclic g.order) (assertions_short g)

theorem width_of_full (f : CNF) :
    ClauseCosts.width (TypedCNF.exactPrefix.map f).val.clauses =
      ClauseCosts.width (TypedCNF.decisionPrefix.map f).val.clauses := by
  have hl := (TypedCNF.shape (FlatCompiler.output f) (FlatCompiler.output_parameters f).2.2.2.2).2.2
  have hr := (TypedCNF.shape (DecisionPrefix.output f) (DecisionPrefix.parameters f).2.2.2.2).2.2
  change ((TypedCNF.exactPrefix.map f).val.clauses.map List.length)=_ at hl
  change ((TypedCNF.decisionPrefix.map f).val.clauses.map List.length)=_ at hr
  unfold ClauseCosts.width
  rw [hl,hr]
  change ClauseCosts.width (FlatCompiler.formula f.n (PalomarBridge.formula f))=
    ClauseCosts.width (DecisionPrefix.clauses f.n (PalomarBridge.formula f))
  apply Nat.le_antisymm
  · rw [OneHotNarrowComparison.clip_peak]
    apply (ClauseCosts.width_le _ _).mpr
    intro r mem
    have atMostThree := (FlatCompiler.formula_sizes f.n (PalomarBridge.formula f)).1 r mem
    by_cases large : 3≤ClauseCosts.width (PalomarBridge.formula f)
    · simpa only [Nat.min_eq_left large] using atMostThree
    · have unchanged (start : Nat) (cs : Complexity.SAT.CNF)
          (small : ∀ c∈cs,c.length≤3) : FlatCompiler.formula start cs=cs := by
        induction cs generalizing start with
        | nil => rfl
        | cons h t ih =>
          have low := small h (by simp)
          have one : FlatCompiler.clause start h=[h] := by
            match h with
            | [] => simp [FlatCompiler.clause]
            | [_] => simp [FlatCompiler.clause]
            | [_,_] => simp [FlatCompiler.clause]
            | [_,_,_] => simp [FlatCompiler.clause]
            | a::b::c::d::rest =>
              simp only [List.length_cons] at low
              omega
          rw [FlatCompiler.formula,one,ih (start+FlatCompiler.extra h)
            (fun c found => small c (List.mem_cons_of_mem _ found))]
          rfl
      have small : ClauseCosts.width (PalomarBridge.formula f)≤3 := by omega
      rw [unchanged _ _ ((ClauseCosts.width_le _ _).mp small)] at mem
      rw [Nat.min_eq_right small]
      exact (ClauseCosts.width_le _ _).mp (Nat.le_refl _) r mem
  · exact (ClauseCosts.width_le _ _).mpr (fun r mem =>
      (ClauseCosts.width_le _ _).mp (Nat.le_refl _) r (DecisionPrefix.clauses_subset _ _ _ mem))

theorem full_gap {cyclic : Bool} (g : Live cyclic) :
    (cost g .full).helpers=(cost g .guarded).helpers ∧
    (cost g .full).clauses=(cost g .guarded).clauses+2*excess g ∧
    (cost g .full).occurrences=(cost g .guarded).occurrences+4*excess g ∧
    (cost g .full).width=(cost g .guarded).width := by
  let f := WalkLiveCNF.output g.graph cyclic false false g.order
  have size : FlatCompiler.auxiliaries (PalomarBridge.formula f)=excess g := emitted_excess g
  have hp := TypedCNF.exact_shape f
  have hd := TypedCNF.decision_shape f
  have w := width_of_full f
  obtain ⟨a,b,c⟩ := hp
  obtain ⟨d,e,h⟩ := hd
  rw [size] at a b c d e h
  change (cost g .full).helpers=f.n+excess g at a
  change (cost g .guarded).helpers=f.n+excess g at d
  change (cost g .full).clauses=_ at b
  change (cost g .guarded).clauses=_ at e
  change (cost g .full).occurrences=_ at c
  change (cost g .guarded).occurrences=_ at h
  exact ⟨a.trans d.symm,by omega,by omega,w⟩

def metrics : List (Cost → Nat) := [Cost.helpers,Cost.clauses,Cost.occurrences,Cost.width]

theorem compact_minimum {cyclic : Bool} (g : Live cyclic) (r : Recipe) :
    FiniteRouteFrontier.weak metrics (cost g .compact) (cost g r)=true := by
  have ⟨v,m,l,w⟩ := guarded_gap g
  have ⟨v',m',l',w'⟩ := full_gap g
  cases r
  · exact FiniteRouteFrontier.weak_refl _ _
  · simp [FiniteRouteFrontier.weak,metrics,v,m,l,w]
  · simp [FiniteRouteFrontier.weak,metrics,v',m',l',w',v,m,l,w] <;> omega

def frontier {cyclic : Bool} (g : Live cyclic) : List Recipe :=
  FiniteRouteFrontier.after metrics (cost g) recipes

theorem frontier_spec {cyclic : Bool} (g : Live cyclic) (r : Recipe) :
    r∈frontier g ↔ FiniteRouteFrontier.weak metrics (cost g r) (cost g .compact)=true := by
  have present (r : Recipe) : r∈recipes := by cases r <;> simp [recipes]
  rw [frontier,FiniteRouteFrontier.after_nondominated]
  constructor
  · intro best
    have test := best.2 .compact (present .compact)
    simpa [FiniteRouteFrontier.strict,compact_minimum] using test
  · intro ties
    refine ⟨present r,fun other _ => ?_⟩
    have reverse := FiniteRouteFrontier.weak_trans ties (compact_minimum g other)
    simp [FiniteRouteFrontier.strict,reverse]

def tagged {cyclic : Bool} (g : Live cyclic) (r : Recipe) :=
  CNFIndependentTag.lift (result g r) ((build cyclic r).witnesses g)

theorem tagged_minimum {cyclic : Bool} (g : Live cyclic) (r : Recipe) :
    FiniteRouteFrontier.weak metrics (ofTape (CNFIndependentTag.emit (result g .compact)))
      (ofTape (CNFIndependentTag.emit (result g r)))=true := by
  have h := compact_minimum g r
  rw [CNFIndependentTag.size_add,CNFIndependentTag.size_add]
  simp only [FiniteRouteFrontier.weak,metrics,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    decide_eq_true_eq,Cost.add,Nat.zero_add,Nat.zero_max,Nat.add_le_add_iff_left] at h ⊢
  exact h

end NPFormal.WalkNarrowFrontier
