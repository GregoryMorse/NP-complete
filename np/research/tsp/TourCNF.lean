import TourClauseWidths
import TourScriptPrefix
import SmallDegreeTwo
import NPFormal.FiniteResolution
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TourCNF
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open PermutationMatrix (pairs)
open TourEdgeWitnesses (Bits Valid adj)
open WalkComponents (Connected)

def seedScript (n : Nat) : Script (pairs n).length ((pairs n).length+1) :=
  .pure (WordCircuits.falsePrefix _)

def degrees (n : Nat) (narrow : Bool) : TourFrontierCircuit.Result n :=
  let base := seedScript n
  let d := TourDegreeCounter.automatic (n:=n) base narrow
  let rail := (TourScriptPrefix.automatic (n:=n) base narrow).wire (helper (pairs n).length 1 0)
  ⟨d.dimension,d.script,rail⟩

theorem degrees_valid {n : Nat} (narrow : Bool) (bits : Bits n) :
    let d := degrees n narrow
    d.zero.eval (Program.eval (program d.script) bits)=false ∧
      (valid d.script bits=true ↔ ∀ u,DegreeTwoWeights.degree (adj bits) u=2) := by
  have preserved := (TourScriptPrefix.automatic (n:=n) (seedScript n) narrow).eval (helper (pairs n).length 1 0) bits
  have initial := WeightedWords.falseInput_zero bits
  refine ⟨preserved.trans initial,?_⟩
  exact (TourDegreeCounter.automatic_valid (seedScript n) narrow bits).trans
    ⟨And.right,fun h => ⟨rfl,h⟩⟩

def topology (n : Nat) (large : 3≤n) (narrow : Bool) : TourFrontierCircuit.Result n :=
  let d := degrees n narrow
  if 6≤n then TourFrontierCircuit.append d.script d.zero (HamiltonianMatrix.zero n (by omega)) narrow (n-1)
  else d

theorem topology_on (n : Nat) (large : 3≤n) (narrow : Bool) (uses : 6≤n) :
    topology n large narrow=TourFrontierCircuit.append (degrees n narrow).script (degrees n narrow).zero
      (HamiltonianMatrix.zero n (by omega)) narrow (n-1) := ite_eq_left uses

theorem topology_off (n : Nat) (large : 3≤n) (narrow : Bool) (skip : ¬6≤n) :
    topology n large narrow=degrees n narrow := ite_eq_right skip

theorem topology_valid {n : Nat} (large : 3≤n) (narrow : Bool) (bits : Bits n) :
    let d := topology n large narrow
    d.zero.eval (Program.eval (program d.script) bits)=false ∧
      (valid d.script bits=true ↔ (∀ u,DegreeTwoWeights.degree (adj bits) u=2) ∧
        ∀ v,Connected (adj bits) (HamiltonianMatrix.zero n (by omega)) v) := by
  let d := degrees n narrow
  let root := HamiltonianMatrix.zero n (by omega)
  have base := degrees_valid narrow bits
  by_cases uses : 6≤n
  · have steps := TourFrontierCircuit.append_values d.script d.zero root narrow (n-1) bits base.1
    change (topology n large narrow).zero.eval (Program.eval (program (topology n large narrow).script) bits)=false ∧ _
    rw [topology_on n large narrow uses]
    refine ⟨steps.1,steps.2.trans ?_⟩
    exact and_congr base.2 ⟨fun h v =>
      (BoundedFrontier.exact_at_bound (adj bits) (TourEdgeWitnesses.symmetric bits) root v).mp (h v),
      fun h v => (BoundedFrontier.exact_at_bound (adj bits) (TourEdgeWitnesses.symmetric bits) root v).mpr (h v)⟩
  · change (topology n large narrow).zero.eval (Program.eval (program (topology n large narrow).script) bits)=false ∧ _
    rw [topology_off n large narrow uses]
    refine ⟨base.1,base.2.trans ⟨fun two => ⟨two,?_⟩,And.left⟩⟩
    let graph : DegreeTwoWalk.Graph n := ⟨adj bits,TourEdgeWitnesses.symmetric bits,TourEdgeWitnesses.loopless bits,two⟩
    exact SmallDegreeTwo.connected (by omega) graph root

def live (g : WeightedTours.Instance) (large : 3≤g.n) (narrow : Bool) : Σ m, Script (pairs g.n).length m :=
  let d := topology g.n large narrow
  TourArithmetic.append g d.script d.zero

theorem live_valid (g : WeightedTours.Instance) (large : 3≤g.n) (narrow : Bool) (bits : Bits g.n) :
    valid (live g large narrow).2 bits=true ↔ Valid g bits := by
  let d := topology g.n large narrow
  have state := topology_valid large narrow bits
  change valid (TourArithmetic.append g d.script d.zero).2 bits=true ↔ _
  rw [TourArithmetic.append_valid g large d.script d.zero bits state.1 (fun h => (state.2.mp h).1),Bool.and_eq_true]
  refine ⟨fun h => ⟨large,(state.2.mp h.1).1,(state.2.mp h.1).2,of_decide_eq_true h.2⟩,?_⟩
  intro good
  exact ⟨state.2.mpr ⟨good.degrees,good.connected⟩,decide_eq_true good.budget⟩

theorem live_bounded (g : WeightedTours.Instance) (large : 3≤g.n) : Bounded (live g large true).2 3 := by
  apply TourArithmetic.append_bounded
  have rows := TourClauseWidths.degree (n:=g.n) (seedScript g.n) (TourClauseWidths.seed (pairs g.n).length)
  by_cases uses : 6≤g.n
  · rw [topology_on g.n large true uses]
    exact TourClauseWidths.frontier _ _ _ _ rows
  · rw [topology_off g.n large true uses]
    exact rows

structure Result (g : WeightedTours.Instance) (narrow : Bool) where
  formula : CNF
  witnesses : WitnessEquiv (Solutions WeightedTours.problem g) (Solutions satProblem formula)
  width : narrow=true → ∀ row∈formula.clauses,row.length≤3

def impossible : CNF := ⟨0,[[]]⟩

def dead (g : WeightedTours.Instance) (small : ¬3≤g.n) (narrow : Bool) : Result g narrow :=
  ⟨impossible,FiniteResolution.empty (WeightedTours.small_source g small) (fun w => by
    have bad := (PalomarBridge.satisfied_iff_all impossible w.val).mp w.property
    cases bad),by
    intro _ row member
    change row∈[[]] at member
    obtain rfl := List.mem_singleton.mp member
    decide⟩

def active (g : WeightedTours.Instance) (large : 3≤g.n) (narrow : Bool) : Result g narrow := by
  let s := (live g large narrow).2
  let adjust := (WitnessEquiv.refl (Bits g.n)).restrict (Valid g) (fun bits => valid s bits=true)
    (fun bits => (live_valid g large narrow bits).symm)
  refine ⟨output s,(TourEdgeWitnesses.reduction.witnesses g).trans
    (adjust.trans (MemoizedPrograms.cachedWitnesses s)),?_⟩
  intro h row member
  subst narrow
  obtain ⟨clause,found,rfl⟩ := List.mem_map.mp member
  change (clause.map (fun l => (⟨l.var,l.positive⟩ : Literal (live g large true).1))).length≤3
  simpa only [List.length_map] using GuardedPrograms.width s 3 (live_bounded g large) clause found

def compile (g : WeightedTours.Instance) (narrow : Bool) : Result g narrow :=
  if large : 3≤g.n then active g large narrow else dead g large narrow

def sat : ParsimoniousReduction WeightedTours.problem satProblem where
  map g := (compile g false).formula
  witnesses g := (compile g false).witnesses

def three : ParsimoniousReduction WeightedTours.problem NumericRoutes.threeSatProblem where
  map g := ⟨(compile g true).formula,(compile g true).width rfl⟩
  witnesses g := (compile g true).witnesses

end NPFormal.TourCNF
