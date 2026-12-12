import DeletionBudgetSelection
import DeletionDirectedCycleBridge
import DeletionForestCycleBridge
import DeletionParityCycleBridge
import DeletionReachWidth
import DeletionSlackCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFallbackCNF
open DeletionCycleSearch (Kind slots)
open DeletionCycleGraph (Edges)
open DeletionCycleCNF (HitsCycles cycleRows)
open DeletionCycleAttach (Source)
open DeletionReachBudget (Mode)
open DeletionFallbackSelector
open TightCoverBudget (selectedCount)

structure Clean {n : Nat} (kind : Kind) (edges : Edges n) : Prop where
  loopless : ∀ a : Fin n,(a,a)∉edges
  simple : edges.Nodup
  ordered : kind=.forest → DeletionForestValidity.Ordered edges

def target : Bool → Problem
  | false => satProblem
  | true => NumericRoutes.threeSatProblem

def tape (narrow : Bool) : (target narrow).Instance → CNF :=
  match narrow with
  | false => id
  | true => Subtype.val

def adapt {W : Type} (narrow : Bool) (f : CNF) (w : WitnessEquiv W (Solutions satProblem f))
    (width : narrow=true → ∀ row∈f.clauses,row.length≤3) : Candidate W (target narrow) :=
  match narrow with
  | false => ⟨f,w⟩
  | true => ⟨⟨f,width rfl⟩,w⟩

theorem row_width {A : Type} (rows : List (List A)) (k : Nat)
    (bound : (rows.map List.length).foldr max 0≤k) :
    ∀ row∈rows,row.length≤k := by
  induction rows with
  | nil => intro row member; cases member
  | cons first later ih =>
    intro row member
    change max first.length ((later.map List.length).foldr max 0)≤k at bound
    rcases List.mem_cons.mp member with rfl | rest
    · exact Nat.le_trans (Nat.le_max_left _ _) bound
    · exact ih (Nat.le_trans (Nat.le_max_right _ _) bound) row rest

def reachState {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool) :
    DeletionLogic.State (slots n es.length kind) :=
  match kind with
  | .directedVertex => DeletionDirectedReach.vertexState es k mode narrow
  | .directedArc => DeletionDirectedReach.arcState es k mode narrow
  | .forest => DeletionForestReach.state es k mode narrow
  | .odd => DeletionParityReach.state es k mode narrow

theorem reach_valid {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Nat) (mode : Mode) (narrow : Bool) (w : Fin (slots n es.length kind) → Bool) :
    (reachState kind es k mode narrow).valid w=true ↔ selectedCount w≤k ∧ HitsCycles kind es w := by
  cases kind with
  | directedVertex =>
    exact (DeletionDirectedReach.vertex_valid es k mode narrow shape.simple w).trans
      (and_congr Iff.rfl (DeletionDirectedCycleBridge.vertex es shape.loopless w).symm)
  | directedArc =>
    exact (DeletionDirectedReach.arc_valid es k mode narrow shape.simple w).trans
      (and_congr Iff.rfl (DeletionDirectedCycleBridge.arc es shape.loopless w).symm)
  | forest =>
    exact (DeletionForestReach.valid es k mode narrow (shape.ordered rfl) w).trans
      (and_congr Iff.rfl (DeletionForestCycleBridge.forest es shape.loopless w).symm)
  | odd =>
    exact (DeletionParityReach.valid es k mode narrow w).trans
      (and_congr Iff.rfl (DeletionParityCycleBridge.odd es shape.loopless w).symm)

theorem reach_small {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) :
    TightCoverCNF.width (GuardedPrograms.output (reachState kind es k mode true).script)≤3 := by
  cases kind with
  | directedVertex => exact DeletionReachWidth.directed_vertex_small es k mode
  | directedArc => exact DeletionReachWidth.directed_arc_small es k mode
  | forest => exact DeletionReachWidth.forest_small es k mode
  | odd => exact DeletionReachWidth.parity_small es k mode

def reachCandidate {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Nat) (mode : Mode) (narrow : Bool) : Candidate (Source kind es k) (target narrow) :=
  let state := reachState kind es k mode narrow
  let source := (WitnessEquiv.refl _).restrict _ _
    (fun w => (reach_valid kind es shape k mode narrow w).symm)
  let witnesses := source.trans (MemoizedPrograms.cachedWitnesses state.script)
  adapt narrow _ witnesses (fun h => by
    subst narrow
    exact row_width _ _ (reach_small kind es k mode))

theorem cycles_small {s : Nat} (rows : DeletionCyclePrune.Rows s) (k : Nat) (mode : Mode) :
    ∀ row∈(DeletionCycleAttach.build rows k mode true).clauses,row.length≤3 := by
  let narrow (f : CNF) : Prop := ∀ row∈f.clauses,row.length≤3
  let wire (useLogic : Bool) :=
    if useLogic then DeletionCycleAttach.coded rows k mode true else DeletionCycleAttach.bare rows k true
  change narrow (wire (DeletionCycleAttach.useLogic s k mode))
  have fits (useLogic : Bool) : narrow (wire useLogic) := by
    cases useLogic
    · exact DeletionCycleAttach.bare_small rows k
    · exact row_width _ _ (DeletionCycleAttach.coded_small rows k mode)
  exact fits _

def cycleCandidate {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool) :
    Option (Unit → Candidate (Source kind es k) (target narrow)) :=
  match ready : cycleRows kind es with
  | none => none
  | some rows =>
    some (fun _ => adapt narrow _ (DeletionCycleAttach.witnesses kind es k mode narrow ready)
      (fun h => by subst narrow; exact cycles_small rows k mode))

theorem all_masks_good {n : Nat} (kind : Kind) (es : Edges n)
    (good : HitsCycles kind es (fun _ => false)) :
    ∀ w,HitsCycles kind es w := by
  intro w row eligible
  obtain ⟨_,_,falseTrue⟩ := good row eligible
  cases falseTrue

theorem hits_empty {s : Nat} (w : Fin s → Bool) : DeletionBudgetAttach.hits [] w := by
  intro row member
  cases member

def budgetCandidate {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool)
    (good : HitsCycles kind es (fun _ => false)) : Candidate (Source kind es k) (target narrow) :=
  let budget := DeletionSlackCNF.budget ([] : DeletionBudgetAttach.Groups (slots n es.length kind)) k mode
  let source : WitnessEquiv (Source kind es k) (DeletionBudgetAttach.exposed [] k) :=
    (WitnessEquiv.refl _).restrict _ _ (fun w => and_congr Iff.rfl
      ⟨fun _ => hits_empty w,fun _ => all_masks_good kind es good w⟩)
  let codec := source.trans budget.2
  match narrow with
  | false => ⟨budget.1,codec⟩
  | true =>
    let cnf := DeletionSlackCNF.narrowLayout budget.1 codec
    ⟨cnf.1,cnf.2⟩

def noCut {n : Nat} (kind : Kind) (es : Edges n) : Bool :=
  MemoizedPrograms.valid (reachState kind es (slots n es.length kind) .direct false).script (fun _ => false)

theorem no_cut_iff {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es) :
    noCut kind es=true ↔ HitsCycles kind es (fun _ => false) := by
  rw [noCut,MemoizedPrograms.valid_correct]
  exact (reach_valid kind es shape _ .direct false _).trans
    (and_iff_right (DeletionReachBudget.slots_bound _))

structure Selection (W : Type) (narrow : Bool) where
  mode : Mode
  graph : Option GraphRecipe
  candidate : Candidate W (target narrow)

/-- Nonconstant dispatcher after the cover-view preflight. The no-cut
    verdict is reflected separately, so a good graph bypasses cycle search. -/
def compile {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es) (k : Nat)
    (request : BudgetRequest) (graph : GraphRequest) (narrow : Bool)
    (good : Bool) (verdict : good=true ↔ HitsCycles kind es (fun _ => false)) :
    Selection (Source kind es k) narrow :=
  let mode := DeletionBudgetSelection.choose (slots n es.length kind) k narrow request
  if live : good=true then ⟨mode,none,budgetCandidate kind es k mode narrow (verdict.mp live)⟩
  else
    let reach := fun _ : Unit => reachCandidate kind es shape k mode narrow
    let cycles := match graph with
      | .reachability => none
      | _ => cycleCandidate kind es k mode narrow
    let selected := selectGraph (tape narrow) graph cycles reach
    ⟨mode,some selected.1,selected.2⟩

end NPFormal.DeletionFallbackCNF
