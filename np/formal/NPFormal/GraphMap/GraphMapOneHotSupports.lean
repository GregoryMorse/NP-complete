import NPFormal.GraphMap.GraphMapSupportRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapOneHotSupports
open GraphMapRelations GraphMapOneHot GadgetSubstitution FunctionalBlocks GuardedPrograms
open GraphMapData (Instance)
open GraphMapSupportRows (Index)

def domainFormula (p : Instance) (positive : 0<p.targets) : Formula (Index p) :=
  FiniteCNF.reindex (coordinates p positive) (domainRows p)

def domains (compact : Bool) (p : Instance) (positive : 0<p.targets) : PrefixClauses.Result (p.sources*p.targets) :=
  if compact then OneHotPrograms.sequence (GraphMapCompactCNF.blocks p positive) else
    ⟨_,.constrain (.pure (.nil _)) (domainFormula p positive)⟩

theorem compact_domain_valid (p : Instance) (positive : 0<p.targets) (a : Index p → Bool) :
    valid (OneHotPrograms.sequence (GraphMapCompactCNF.blocks p positive)).script a=
      evaluate .cnf (domainFormula p positive) a := by
  rw [OneHotPrograms.valid_eq]
  simp only [GraphMapCompactCNF.blocks,List.all_map,Function.comp_def,GraphMapCompactCNF.block_valid]
  simp [domainFormula,FiniteCNF.reindex,domainRows,evaluate,substitute,
    List.map_flatMap,List.all_flatMap,List.all_map,Function.comp_def,
    PermutationMatrix.oneRows,substLiteral,Signed.neg]

theorem domain_valid (compact : Bool) (p : Instance) (positive : 0<p.targets) (a : Index p → Bool) :
    valid (domains compact p positive).script a=evaluate .cnf (domainFormula p positive) a := by
  cases compact
  · rfl
  · exact compact_domain_valid p positive a

theorem domain_word (p : Instance) (positive : 0<p.targets) (w : Fin p.sources → Fin p.targets) :
    evaluate .cnf (domainFormula p positive) (GraphMapSupportRows.word p positive w)=true := by
  unfold domainFormula GraphMapSupportRows.word
  rw [FiniteCNF.reindex_semantics]
  exact (GraphMapOneHot.domains p _).mpr ((words p).encode w).property

theorem domain_exists (p : Instance) (positive : 0<p.targets) (a : Index p → Bool)
    (admitted : evaluate .cnf (domainFormula p positive) a=true) :
    ∃ w,GraphMapSupportRows.word p positive w=a := by
  let codec := FiniteCNF.assignments (coordinates p positive)
  let raw := codec.decode a
  have lift : evaluate .cnf (domainFormula p positive) (codec.encode raw)=true := by
    rw [codec.encode_decode]
    exact admitted
  have enough : evaluate .cnf (domainRows p) raw=true := by
    rw [domainFormula,FiniteCNF.reindex_semantics] at lift
    exact lift
  let typed : {x : Port p → Bool // Domains x} := ⟨raw,(GraphMapOneHot.domains p raw).mp enough⟩
  refine ⟨(words p).decode typed,?_⟩
  have equal := congrArg Subtype.val ((words p).encode_decode typed)
  exact (congrArg codec.encode equal).trans (codec.encode_decode a)

def script (widthThree compact : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    PrefixClauses.Result (p.sources*p.targets) :=
  let first := domains compact p positive
  let constraints := (GraphMapSupportRows.jobs widthThree mode p positive).map
    (TableScript.lift (program first.script))
  let last := TableScript.compile widthThree constraints
  ⟨last.dimension,concat first.script last.script⟩

theorem validity (widthThree compact : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets)
    (a : Index p → Bool) :
    valid (script widthThree compact mode p positive).script a=
      evaluate .cnf (liveRows mode p positive) a := by
  let first := domains compact p positive
  unfold script
  rw [concat_valid,domain_valid,TableScript.compile_valid]
  simp only [List.all_map,Function.comp_def,TableScript.lift_truth]
  have parts : evaluate .cnf (liveRows mode p positive) a =
      (evaluate .cnf (domainFormula p positive) a &&
        evaluate .cnf (GraphMapCompactCNF.guardsFor mode p positive) a) := by
    simp [liveRows,domainFormula,GraphMapCompactCNF.guardsFor,FiniteCNF.reindex,
      GraphMapOneHot.rows,substitute,List.map_append,evaluate_append]
  rw [parts]
  cases h : evaluate .cnf (domainFormula p positive) a
  · rfl
  · obtain ⟨w,rfl⟩ := domain_exists p positive a h
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [GraphMapSupportRows.valid]
    unfold GraphMapCompactCNF.guardsFor GraphMapSupportRows.word
    rw [FiniteCNF.reindex_semantics]
    exact (GraphMapOneHot.conflicts mode p w).symm

def live (widthThree compact : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    GraphMapOneHotReduction.Result mode p :=
  let s := (script widthThree compact mode p positive).script
  ⟨output s,(symbolicWitnesses mode p).trans
    ((FiniteCNF.reindexWitnesses (coordinates p positive) (GraphMapOneHot.rows mode p)).trans
      (((WitnessEquiv.refl _).restrict _ _ (fun w => by
        change evaluate .cnf (liveRows mode p positive) w=true ↔ valid s w=true
        rw [validity])).trans (MemoizedPrograms.cachedWitnesses s)))⟩

def reduction (widthThree compact : Bool) (mode : Mode) :
    ParsimoniousReduction (GraphMapData.problem mode) satProblem where
  map p := (GraphMapOneHotReduction.compileWith mode p (live widthThree compact mode p)).formula
  witnesses p := (GraphMapOneHotReduction.compileWith mode p (live widthThree compact mode p)).witnesses

theorem count_eq (widthThree compact : Bool) (mode : Mode) (p : Instance) :
    let f := (reduction widthThree compact mode).map p
    EncodingBounds.modelCount f.n (PalomarBridge.formula f)=(GraphMapData.enumerate mode p).values.length :=
  OrdinaryCNF.count_of_equiv _ ((reduction widthThree compact mode).witnesses p) (GraphMapData.enumerate mode p)

end NPFormal.GraphMapOneHotSupports
