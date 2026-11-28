import NPFormal.GraphMap.BinaryPlanRows
import NPFormal.CSP.MatchSupportPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BinaryPlanCompiler
open GadgetSubstitution GuardedPrograms FunctionalBlocks GraphMapRelations
open GraphMapData (Instance)
open BinaryPlanRows (Job truth)

def emit {n : Nat} (widthThree : Bool) : Job (Fin n) → PrefixClauses.Result n
  | .clause row => PrefixClauses.emit widthThree row
  | .matchRows choices => MatchSupportPrograms.emit widthThree choices

theorem emit_valid {n : Nat} (widthThree : Bool) (job : Job (Fin n)) (w : Fin n → Bool) :
    valid (emit widthThree job).script w=truth w job := by
  cases job with
  | clause row => exact PrefixClauses.emit_valid widthThree row w
  | matchRows choices => exact MatchSupportPrograms.valid widthThree choices w

theorem emit_bounded {n : Nat} (job : Job (Fin n)) : Bounded (emit true job).script 3 := by
  cases job with
  | clause row => exact PrefixClauses.bounded row
  | matchRows choices => exact MatchSupportPrograms.bounded choices

def lift {n N : Nat} (p : Program n N) (jobs : List (Job (Fin n))) : List (Job (Fin N)) :=
  jobs.map (BinaryPlanRows.map (Program.liftLiteral p))

theorem lift_truth {n N : Nat} (p : Program n N) (w : Fin n → Bool) (jobs : List (Job (Fin n))) :
    (lift p jobs).all (truth (Program.eval p w))=jobs.all (truth w) := by
  rw [lift,List.all_map]
  apply congrArg (fun f => jobs.all f)
  funext job
  exact BinaryPlanRows.map_truth _ _ _ (fun l => Program.liftLiteral_eval p l w) job

def compile {n : Nat} (widthThree : Bool) (jobs : List (Job (Fin n))) : PrefixClauses.Result n :=
  match jobs with
  | [] => ⟨n,.pure (.nil n)⟩
  | head::tail =>
    let first := emit widthThree head
    let next := compile widthThree (lift (program first.script) tail)
    ⟨next.dimension,concat first.script next.script⟩
termination_by jobs.length
decreasing_by simp [lift]

theorem compile_valid {n : Nat} (widthThree : Bool) (jobs : List (Job (Fin n))) (w : Fin n → Bool) :
    valid (compile widthThree jobs).script w=jobs.all (truth w) := by
  match jobs with
  | [] => rw [compile]; rfl
  | head::tail =>
    let first := emit widthThree head
    let next := lift (program first.script) tail
    have remaining := compile_valid widthThree next (Program.eval (program first.script) w)
    rw [compile]
    change valid (concat first.script (compile widthThree next).script) w=_
    rw [concat_valid,remaining,lift_truth,emit_valid]
    rfl
termination_by jobs.length
decreasing_by simp_all [next,lift]

theorem compile_bounded {n : Nat} (jobs : List (Job (Fin n))) :
    Bounded (compile true jobs).script 3 := by
  match jobs with
  | [] => rw [compile]; trivial
  | head::tail =>
    let first := emit true head
    let next := lift (program first.script) tail
    have child := compile_bounded next
    rw [compile]
    exact concat_bounded first.script (compile true next).script 3 (emit_bounded head) child
termination_by jobs.length
decreasing_by simp_all [next,lift]

def signedCode (p : Instance) (l : Signed (BinaryGraphWords.Port p)) :
    Signed (Fin (p.sources*BinaryGraphWords.bits p.targets)) :=
  ⟨(BinaryGraphWords.coordinates p).encode l.var,l.positive⟩

theorem signed_eval (p : Instance) (l : Signed (BinaryGraphWords.Port p))
    (w : BinaryGraphWords.Port p → Bool) :
    (signedCode p l).eval ((FiniteCNF.assignments (BinaryGraphWords.coordinates p)).encode w)=l.eval w := by
  simp [signedCode,Signed.eval,FiniteCNF.assignments,(BinaryGraphWords.coordinates p).decode_encode]

def layout (widthThree prefer : Bool) (mode : Mode) (p : Instance) :
    List (Job (Fin (p.sources*BinaryGraphWords.bits p.targets))) :=
  (BinaryPlanRows.jobs widthThree prefer mode p).map (BinaryPlanRows.map (signedCode p))

theorem accepts (widthThree prefer : Bool) (mode : Mode) (p : Instance)
    (w : BinaryGraphWords.Port p → Bool) :
    (layout widthThree prefer mode p).all (truth ((FiniteCNF.assignments (BinaryGraphWords.coordinates p)).encode w))=
      (BinaryPlanRows.jobs widthThree prefer mode p).all (truth w) := by
  rw [layout,List.all_map]
  apply congrArg (fun f => (BinaryPlanRows.jobs widthThree prefer mode p).all f)
  funext job
  exact BinaryPlanRows.map_truth _ _ _ (fun l => signed_eval p l w) job

def script (widthThree prefer : Bool) (mode : Mode) (p : Instance) : PrefixClauses.Result
    (p.sources*BinaryGraphWords.bits p.targets) :=
  compile widthThree (layout widthThree prefer mode p)

def live (widthThree prefer : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    GraphMapOneHotReduction.Result mode p :=
  let s := (script widthThree prefer mode p).script
  ⟨output s,(BinaryPlanRows.witnesses widthThree prefer mode p positive).trans
    (((FiniteCNF.assignments (BinaryGraphWords.coordinates p)).restrict _ _ (fun w => by
      change (BinaryPlanRows.jobs widthThree prefer mode p).all (truth w)=true ↔
        valid (compile widthThree (layout widthThree prefer mode p)).script
          ((FiniteCNF.assignments (BinaryGraphWords.coordinates p)).encode w)=true
      rw [compile_valid,accepts])).trans (MemoizedPrograms.cachedWitnesses s))⟩

def reduction (widthThree prefer : Bool) (mode : Mode) :
    ParsimoniousReduction (GraphMapData.problem mode) satProblem where
  map p := (GraphMapOneHotReduction.compileWith mode p (live widthThree prefer mode p)).formula
  witnesses p := (GraphMapOneHotReduction.compileWith mode p (live widthThree prefer mode p)).witnesses

theorem compile_cases (mode : Mode) (p : Instance)
    (live : 0<p.targets → GraphMapOneHotReduction.Result mode p) :
    let f := (GraphMapOneHotReduction.compileWith mode p live).formula
    f=GraphMapOneHotReduction.trueCNF ∨ f=CSPCNF.falseCNF ∨ ∃ positive,f=(live positive).formula := by
  dsimp only
  by_cases zero : p.sources=0
  · left; simp [GraphMapOneHotReduction.compileWith,zero]
  by_cases empty : p.targets=0
  · right; left; simp [GraphMapOneHotReduction.compileWith,zero,empty]
  by_cases over : GraphMapOneHotReduction.exceeds mode p
  · right; left; simp [GraphMapOneHotReduction.compileWith,zero,empty,over]
  by_cases one : p.targets=1
  · by_cases free : GraphMapOneHotReduction.edgeFree p=true
    · left; simp [GraphMapOneHotReduction.compileWith,zero,empty,over,one,free]
    · right; left; simp [GraphMapOneHotReduction.compileWith,zero,empty,over,one,free]
  by_cases bad : GraphMapOneHotReduction.hasEmptyRelation mode p=true
  · right; left; simp [GraphMapOneHotReduction.compileWith,zero,empty,over,one,bad]
  · right; right
    refine ⟨Nat.pos_of_ne_zero empty,?_⟩
    simp [GraphMapOneHotReduction.compileWith,zero,empty,over,one,bad]

theorem narrow (prefer : Bool) (mode : Mode) (p : Instance) :
    ∀ row∈((reduction true prefer mode).map p).clauses,row.length≤3 := by
  let good (f : CNF) := ∀ row∈f.clauses,row.length≤3
  change good ((GraphMapOneHotReduction.compileWith mode p (live true prefer mode p)).formula)
  rcases compile_cases mode p (live true prefer mode p) with yes|no|⟨positive,active⟩
  · rw [yes]; simp [good,GraphMapOneHotReduction.trueCNF]
  · rw [no]; simp [good,CSPCNF.falseCNF]
  · rw [active]
    change ∀ row∈(FiniteCNF.formula _ (rows (script true prefer mode p).script)).clauses,row.length≤3
    intro row present
    obtain ⟨found,mem,rfl⟩ := List.mem_map.mp present
    change (found.map (fun l => (⟨l.var,l.positive⟩ : Literal (script true prefer mode p).dimension))).length≤3
    rw [List.length_map]
    exact GuardedPrograms.width _ 3 (compile_bounded (layout true prefer mode p)) _ mem

def three (prefer : Bool) (mode : Mode) :
    ParsimoniousReduction (GraphMapData.problem mode) NumericRoutes.threeSatProblem where
  map p := ⟨(reduction true prefer mode).map p,narrow prefer mode p⟩
  witnesses p := (reduction true prefer mode).witnesses p

theorem count_eq (widthThree prefer : Bool) (mode : Mode) (p : Instance) :
    let f := (reduction widthThree prefer mode).map p
    EncodingBounds.modelCount f.n (PalomarBridge.formula f)=(GraphMapData.enumerate mode p).values.length :=
  OrdinaryCNF.count_of_equiv _ ((reduction widthThree prefer mode).witnesses p) (GraphMapData.enumerate mode p)

end NPFormal.BinaryPlanCompiler
