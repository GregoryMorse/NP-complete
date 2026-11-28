import NPFormal.CSP.PairSupportWidths
import NPFormal.GraphMap.BinaryPlanCompiler
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapOneHotSupportSizes
open GadgetSubstitution FunctionalBlocks GuardedPrograms GraphMapRelations
open GraphMapData (Instance)
open SubsetCardinality (destinationParameters)

theorem pair_jobs (widthThree : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    ∀ job∈GraphMapSupportRows.jobs widthThree mode p positive,PairSupportWidths.binary job := by
  intro job found
  obtain ⟨e,_,inCell⟩ := List.mem_flatMap.mp found
  unfold GraphMapSupportRows.cell at inCell
  dsimp only at inCell
  split at inCell
  · obtain rfl := List.mem_singleton.mp inCell
    intro row present
    obtain ⟨source,_,rfl⟩ := List.mem_map.mp present
    rfl
  · obtain ⟨source,_,rfl⟩ := List.mem_map.mp inCell
    trivial

def domVector (compact : Bool) (n h : Nat) : Nat × Nat × Nat × Nat :=
  if compact then (n*h+n*(h-3),n*OneHotPrograms.clauses h,n*OneHotPrograms.occurrences h,min h 3)
  else (n*h,n*(1+h*(h-1)/2),n*(h+2*(h*(h-1)/2)),h)

theorem domain_vector (compact : Bool) (p : Instance) (source : 0<p.sources) (host : 2≤p.targets) :
    let d := GraphMapOneHotSupports.domains compact p (by omega)
    (d.dimension,(rows d.script).length,((rows d.script).map List.length).sum,
      ClauseCosts.width (rows d.script))=domVector compact p.sources p.targets := by
  let positive : 0<p.targets := by omega
  cases compact
  · let core := GraphMapOneHotSupports.domainFormula p positive
    have regular : (core.map List.length)=
        (List.replicate p.sources (p.targets::List.replicate (p.targets*(p.targets-1)/2) 2)).flatten := by
      have lengths := GraphMapOneHotCosts.lengths .homomorphism p
      simp only [GraphMapOneHot.rows,List.map_append] at lengths
      have coreLengths := List.append_cancel_right
        (show (GraphMapOneHot.domainRows p).map List.length ++ (GraphMapOneHot.conflictRows .homomorphism p).map List.length =
          (List.replicate p.sources (p.targets::List.replicate (p.targets*(p.targets-1)/2) 2)).flatten ++
            (GraphMapOneHot.conflictRows .homomorphism p).map List.length by
          rw [GraphMapOneHotCosts.conflict_lengths] at lengths ⊢
          exact lengths)
      exact (substitution_sizes _ _).2.trans coreLengths
    have lengths := congrArg List.length regular
    simp only [List.length_map] at lengths
    have census := GraphMapOneHotCosts.list_stats p.targets p.sources 0 source host
    change (p.sources*p.targets,core.length,(core.map List.length).sum,ClauseCosts.width core)=_
    rw [lengths,ClauseCosts.width,regular]
    simp only [List.replicate_zero,List.append_nil,Nat.add_zero,Nat.mul_zero] at census
    exact Prod.ext rfl (Prod.ext census.1 (Prod.ext census.2.1 census.2.2))
  · let base := GraphMapCompactCNF.blocks p positive
    have sizes := OneHotPrograms.parameters p.targets base (by
      intro row mem
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
      simp [GraphMapCompactCNF.block])
    have count : base.length=p.sources := by simp [base,GraphMapCompactCNF.blocks]
    have active : base.isEmpty=false := Bool.eq_false_iff.mpr (fun empty => by
      have length := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp empty)
      omega)
    dsimp only at sizes
    rw [count,active] at sizes
    simp only [Bool.false_eq_true,ite_false] at sizes
    exact Prod.ext sizes.1 (Prod.ext sizes.2.1 (Prod.ext sizes.2.2.1 sizes.2.2.2))

def relationWidth (widthThree : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets) : Nat :=
  ((GraphMapSupportRows.jobs widthThree mode p positive).map (PairSupportWidths.jobWidth widthThree)).foldr Nat.max 0

theorem live_vector (widthThree compact : Bool) (mode : Mode) (p : Instance)
    (source : 0<p.sources) (host : 2≤p.targets) :
    let possible : 0<p.targets := by omega
    let d := domVector compact p.sources p.targets
    let r := TableScript.total widthThree (GraphMapSupportRows.jobs widthThree mode p possible)
    destinationParameters (GraphMapOneHotSupports.live widthThree compact mode p possible).formula=
      (d.1+r.helpers,d.2.1+r.clauses,d.2.2.1+r.occurrences,max d.2.2.2 (relationWidth widthThree mode p possible)) := by
  let positive : 0<p.targets := by omega
  let first := GraphMapOneHotSupports.domains compact p positive
  let jobs := GraphMapSupportRows.jobs widthThree mode p positive
  let lifted := jobs.map (TableScript.lift (program first.script))
  let last := TableScript.compile widthThree lifted
  let data := domVector compact p.sources p.targets
  let rel := TableScript.total widthThree jobs
  have base := domain_vector compact p source host
  change (first.dimension,(rows first.script).length,((rows first.script).map List.length).sum,
    ClauseCosts.width (rows first.script))=data at base
  have tail := TableScript.compile_shape widthThree lifted
  change last.dimension=first.dimension+(TableScript.total widthThree lifted).helpers ∧
    (rows last.script).length=(TableScript.total widthThree lifted).clauses ∧
    ((rows last.script).map List.length).sum=(TableScript.total widthThree lifted).occurrences at tail
  rw [show TableScript.total widthThree lifted=rel from TableScript.total_lift _ _ _] at tail
  have tailWidth := PairSupportWidths.compile_width widthThree lifted (by
    intro job present
    obtain ⟨origin,found,rfl⟩ := List.mem_map.mp present
    exact PairSupportWidths.lift_binary _ _ (pair_jobs widthThree mode p positive origin found))
  change ClauseCosts.width (rows last.script)=_ at tailWidth
  simp only [lifted,List.map_map,Function.comp_def,PairSupportWidths.width_lift] at tailWidth
  have joint := concat_parameters first.script last.script
  have width := concat_width first.script last.script
  change destinationParameters (FiniteCNF.formula last.dimension (rows (concat first.script last.script)))=_
  rw [SubsetCardinality.formula_parameters,joint.1,joint.2,width,tail.2.1,tail.2.2,tailWidth]
  exact Prod.ext (tail.1.trans (congrArg (·+rel.helpers) (congrArg Prod.fst base)))
    (Prod.ext (congrArg (·+rel.clauses) (congrArg (fun x => x.2.1) base))
      (Prod.ext (congrArg (·+rel.occurrences) (congrArg (fun x => x.2.2.1) base))
        (congrArg (fun w => max w (relationWidth widthThree mode p positive)) (congrArg (fun x => x.2.2.2) base))))

theorem live_narrow (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    ∀ row∈(GraphMapOneHotSupports.live true true mode p positive).formula.clauses,row.length≤3 := by
  let first := GraphMapOneHotSupports.domains true p positive
  let lifted := (GraphMapSupportRows.jobs true mode p positive).map (TableScript.lift (program first.script))
  let last := TableScript.compile true lifted
  have firstBound (row) (mem : row∈rows first.script) : row.length≤3 := by
    have sizes := OneHotPrograms.parameters p.targets (GraphMapCompactCNF.blocks p positive) (by
      intro row mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      simp [GraphMapCompactCNF.block])
    have bound : ClauseCosts.width (rows first.script)≤3 := by
      change ClauseCosts.width (rows (OneHotPrograms.sequence (GraphMapCompactCNF.blocks p positive)).script)≤3
      rw [sizes.2.2.2]
      split
      · omega
      · exact Nat.min_le_right _ _
    exact (ClauseCosts.width_le _ 3).mp bound row mem
  have tailBound := GuardedPrograms.width last.script 3 (TableScript.compile_width lifted)
  have actual : ClauseCosts.width (rows (concat first.script last.script))≤3 := by
    rw [concat_width]
    exact Nat.max_le.mpr ⟨(ClauseCosts.width_le _ _).mpr firstBound,(ClauseCosts.width_le _ _).mpr tailBound⟩
  intro row member
  change row∈(FiniteCNF.formula last.dimension (rows (concat first.script last.script))).clauses at member
  obtain ⟨found,includes,rfl⟩ := List.mem_map.mp member
  change (found.map (fun l => (⟨l.var,l.positive⟩ : Literal last.dimension))).length≤3
  rw [List.length_map]
  exact (ClauseCosts.width_le _ _).mp actual found includes

theorem narrow (mode : Mode) (p : Instance) :
    ∀ row∈((GraphMapOneHotSupports.reduction true true mode).map p).clauses,row.length≤3 := by
  let good (f : CNF) := ∀ row∈f.clauses,row.length≤3
  let live := GraphMapOneHotSupports.live true true mode p
  change good (GraphMapOneHotReduction.compileWith mode p live).formula
  rcases BinaryPlanCompiler.compile_cases mode p live with yes|no|⟨positive,active⟩
  · rw [yes]; simp [good,GraphMapOneHotReduction.trueCNF]
  · rw [no]; simp [good,CSPCNF.falseCNF]
  · rw [active]
    exact live_narrow mode p positive

def three (mode : Mode) : ParsimoniousReduction (GraphMapData.problem mode) NumericRoutes.threeSatProblem where
  map p := ⟨(GraphMapOneHotSupports.reduction true true mode).map p,narrow mode p⟩
  witnesses p := (GraphMapOneHotSupports.reduction true true mode).witnesses p

def outputVector (widthThree compact : Bool) (mode : Mode) (p : Instance) : Nat × Nat × Nat × Nat :=
  if p.sources=0 then (0,0,0,0)
  else if empty : p.targets=0 then (0,1,0,0)
  else if GraphMapOneHotReduction.exceeds mode p then (0,1,0,0)
  else if p.targets=1 then
    if GraphMapOneHotReduction.edgeFree p then (0,0,0,0) else (0,1,0,0)
  else if GraphMapOneHotReduction.hasEmptyRelation mode p then (0,1,0,0)
  else
    let positive := Nat.pos_of_ne_zero empty
    let d := domVector compact p.sources p.targets
    let r := TableScript.total widthThree (GraphMapSupportRows.jobs widthThree mode p positive)
    (d.1+r.helpers,d.2.1+r.clauses,d.2.2.1+r.occurrences,max d.2.2.2 (relationWidth widthThree mode p positive))

theorem parameters (widthThree compact : Bool) (mode : Mode) (p : Instance) :
    destinationParameters ((GraphMapOneHotSupports.reduction widthThree compact mode).map p)=
      outputVector widthThree compact mode p := by
  by_cases zero : p.sources=0
  · simp [GraphMapOneHotSupports.reduction,GraphMapOneHotReduction.compileWith,outputVector,zero]
    rfl
  by_cases empty : p.targets=0
  · simp [GraphMapOneHotSupports.reduction,GraphMapOneHotReduction.compileWith,outputVector,zero,empty]
    rfl
  by_cases over : GraphMapOneHotReduction.exceeds mode p
  · simp [GraphMapOneHotSupports.reduction,GraphMapOneHotReduction.compileWith,outputVector,zero,empty,over]
    rfl
  by_cases one : p.targets=1
  · by_cases free : GraphMapOneHotReduction.edgeFree p=true <;>
      simp [GraphMapOneHotSupports.reduction,GraphMapOneHotReduction.compileWith,outputVector,zero,empty,over,one,free] <;> rfl
  by_cases bad : GraphMapOneHotReduction.hasEmptyRelation mode p=true
  · simp [GraphMapOneHotSupports.reduction,GraphMapOneHotReduction.compileWith,outputVector,zero,empty,over,one,bad]
    rfl
  · simpa [GraphMapOneHotSupports.reduction,GraphMapOneHotReduction.compileWith,outputVector,zero,empty,over,one,bad] using
      live_vector widthThree compact mode p (by omega) (by omega)

end NPFormal.GraphMapOneHotSupportSizes
