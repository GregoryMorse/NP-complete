import SteinerClauseWidths
import NPFormal.FiniteResolution
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerCNF
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open WeightedSteiner (Instance Bits accepts problem)
open SteinerWires

def live (p : Instance) (narrow : Bool) : Tape p :=
  SteinerArithmetic.appendCost (SteinerArithmetic.census (SteinerTopology.compile p narrow))

theorem live_valid (p : Instance) (narrow : Bool) (bits : Bits p) :
    valid (live p narrow).script bits=true ↔ accepts p bits := by
  let t := SteinerTopology.compile p narrow
  have facts := SteinerTopology.semantics p narrow bits
  have rail : (SteinerArithmetic.census t).value bits .zero=false :=
    (SteinerArithmetic.keep t _ bits .zero).trans facts.1
  change valid (SteinerArithmetic.appendCost (SteinerArithmetic.census t)).script bits=true ↔ _
  rw [SteinerArithmetic.cost_valid _ bits rail,
    SteinerArithmetic.census_valid t bits facts.1 facts.2.2.1 facts.2.1,facts.2.2.2,WeightedSteiner.shape]
  exact and_assoc

theorem live_bounded (p : Instance) : Bounded (live p true).script 3 :=
  SteinerClauseWidths.cost_bounded _ (SteinerClauseWidths.census_bounded _ (SteinerClauseWidths.topology_bounded p))

structure Result (p : Instance) (narrow : Bool) where
  formula : CNF
  witnesses : WitnessEquiv (Solutions problem p) (Solutions satProblem formula)
  width : narrow=true → ∀ row∈formula.clauses,row.length≤3

def checked (p : Instance) (narrow : Bool) : Result p narrow := by
  let s := (live p narrow).script
  let restrict := (WitnessEquiv.refl (Bits p)).restrict (accepts p) (fun bits => valid s bits=true)
    (fun bits => (live_valid p narrow bits).symm)
  refine ⟨output s,restrict.trans (MemoizedPrograms.cachedWitnesses s),?_⟩
  intro h row member
  subst narrow
  obtain ⟨clause,found,rfl⟩ := List.mem_map.mp member
  change (clause.map (fun l => (⟨l.var,l.positive⟩ : Literal (live p true).dim))).length≤3
  simpa only [List.length_map] using GuardedPrograms.width s 3 (live_bounded p) clause found

def reject (p : Instance) (narrow : Bool) (no : ¬WeightedSteiner.terminalsConnected p) : Result p narrow :=
  ⟨⟨0,[[]]⟩,FiniteResolution.empty (fun w => no (WeightedSteiner.terminal_connected p w.val w.property))
    (fun w => by
      have bad := (PalomarBridge.satisfied_iff_all ⟨0,[[]]⟩ w.val).mp w.property
      cases bad),by simp⟩

theorem no_edges (p : Instance) (none : p.edges=[]) (connected : WeightedSteiner.terminalsConnected p) (bits : Bits p) :
    accepts p bits := by
  have noIndices : List.finRange p.edges.length=[] := by rw [congrArg List.length none]; rfl
  have noSelection : WeightedSteiner.selected p bits=[] := by simp [WeightedSteiner.selected,noIndices]
  have badCost : WeightedSteiner.cost p bits=0 := by simp [WeightedSteiner.cost,noIndices,FiniteRegions.mass]
  refine ⟨⟨?_,by change ForestAccounting.hasNoClosingEdge [] (WeightedSteiner.selected p bits); rw [noSelection]; trivial⟩,
    by rw [badCost]; exact Nat.zero_le _⟩
  intro u v first last
  rw [noSelection]
  apply congrArg OrderedEdgeConnectivity.adjacent none ▸ connected u v
  · simpa [WeightedSteiner.active,noSelection] using first
  · simpa [WeightedSteiner.active,noSelection] using last

def empty (p : Instance) (narrow : Bool) (none : p.edges=[]) (yes : WeightedSteiner.terminalsConnected p) : Result p narrow := by
  let f : CNF := ⟨0,[]⟩
  let word : Solutions satProblem f := ⟨fun i => Fin.elim0 i,
    (PalomarBridge.satisfied_iff_all f _).mpr (by simp [f])⟩
  let mask : Solutions problem p := ⟨fun _ => false,no_edges p none yes _⟩
  refine ⟨f,⟨fun _ => word,fun _ => mask,?_,?_⟩,by simp [f]⟩
  · intro w
    apply Subtype.ext
    funext i
    have bound := i.isLt
    have length : p.edges.length=0 := congrArg List.length none
    omega
  · intro w
    apply Subtype.ext
    funext i
    exact Fin.elim0 i

def compile (p : Instance) (narrow : Bool) : Result p narrow :=
  if ok : WeightedSteiner.terminalCheck p=true then
    if none : p.edges=[] then empty p narrow none ((WeightedSteiner.terminalCheck_valid p).mp ok)
    else checked p narrow
  else reject p narrow (fun yes => ok ((WeightedSteiner.terminalCheck_valid p).mpr yes))

def sat : ParsimoniousReduction problem satProblem where
  map p := (compile p false).formula
  witnesses p := (compile p false).witnesses

def three : ParsimoniousReduction problem NumericRoutes.threeSatProblem where
  map p := ⟨(compile p true).formula,(compile p true).width rfl⟩
  witnesses p := (compile p true).witnesses

end NPFormal.SteinerCNF
