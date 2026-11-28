import NPFormal.CSP.OneHotPrograms
import NPFormal.GraphMap.GraphMapOneHotCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapCompactCNF
open GraphMapRelations GraphMapOneHot FunctionalBlocks GuardedPrograms GadgetSubstitution
open GraphMapData (Instance)
open SubsetCardinality (destinationParameters)
open GraphMapOneHotReduction (compileWith exceeds edgeFree hasEmptyRelation)

def block (p : Instance) (positive : 0<p.targets) (v : Fin p.sources) :
    List (Signed (Fin (p.sources*p.targets))) :=
  (List.finRange p.targets).map (fun a => ⟨(coordinates p positive).encode (v,a),true⟩)

theorem block_valid (p : Instance) (positive : 0<p.targets) (v : Fin p.sources)
    (w : Fin (p.sources*p.targets) → Bool) :
    OneHotPrograms.good w (block p positive v) =
      evaluate .cnf (PermutationMatrix.oneRows p.targets
        (fun a => (coordinates p positive).encode (v,a))) w := by
  rw [OneHotPrograms.good,← TerminalOneHot.raw_valid]
  change evaluate .cnf (TerminalOneHot.directRows (block p positive v)) w=_
  apply Bool.eq_iff_iff.mpr
  rw [TerminalOneHot.directRows,evaluate_substitute,PermutationMatrix.oneRows_semantics,
    PermutationMatrix.oneRows_semantics]
  simp only [id_eq]
  have size : (block p positive v).length=p.targets := by simp [block]
  have read (i : Fin (block p positive v).length) :
      pullback (block p positive v).get w i=w ((coordinates p positive).encode (v,i.cast size)) := by
    change ((block p positive v)[i.val]'i.isLt).eval w=_
    simp only [block,List.getElem_map,List.getElem_finRange,Signed.eval,ite_true]
    rfl
  rw [show (fun i => pullback (block p positive v).get w i)=_ from funext read]
  constructor
  · rintro ⟨⟨j,yes⟩,only⟩
    refine ⟨⟨j.cast size,yes⟩,?_⟩
    intro a b ha hb
    have same := only (a.cast size.symm) (b.cast size.symm)
      (by simpa using ha) (by simpa using hb)
    apply Fin.ext
    exact congrArg (fun x : Fin (block p positive v).length => x.val) same
  · rintro ⟨⟨j,yes⟩,only⟩
    refine ⟨⟨j.cast size.symm,by simpa using yes⟩,?_⟩
    intro a b ha hb
    apply Fin.ext
    exact congrArg (fun x : Fin p.targets => x.val) (only _ _ ha hb)

def blocks (p : Instance) (positive : 0<p.targets) : List (List (Signed (Fin (p.sources*p.targets)))) :=
  (List.finRange p.sources).map (block p positive)

def guardsFor (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    Formula (Fin (p.sources*p.targets)) :=
  FiniteCNF.reindex (coordinates p positive) (conflictRows mode p)

def script (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    PrefixClauses.Result (p.sources*p.targets) :=
  let cells := OneHotPrograms.sequence (blocks p positive)
  ⟨cells.dimension,.constrain cells.script ((guardsFor mode p positive).map (List.map (liftLiteral cells.script)))⟩

theorem script_valid (mode : Mode) (p : Instance) (positive : 0<p.targets)
    (w : Fin (p.sources*p.targets) → Bool) :
    valid (script mode p positive).script w=evaluate .cnf (liveRows mode p positive) w := by
  let cell := OneHotPrograms.sequence (blocks p positive)
  unfold script
  rw [constrain_valid,OneHotPrograms.valid_eq]
  have guards :
      evaluate .cnf ((guardsFor mode p positive).map (List.map (liftLiteral cell.script)))
        (Program.eval (program cell.script) w)=evaluate .cnf (guardsFor mode p positive) w := by
    simp [evaluate,List.all_map,List.map_map,Function.comp_def]
  rw [guards]
  simp only [blocks,List.all_map,Function.comp_def,block_valid]
  simp [liveRows,FiniteCNF.reindex,GraphMapOneHot.rows,domainRows,guardsFor,evaluate,substitute,
    List.all_append,List.map_flatMap,List.all_flatMap,List.all_map,Function.comp_def,
    PermutationMatrix.oneRows,substLiteral,Signed.neg]

def live (mode : Mode) (p : Instance) (positive : 0<p.targets) : GraphMapOneHotReduction.Result mode p :=
  let s := (script mode p positive).script
  ⟨output s,(symbolicWitnesses mode p).trans
    ((FiniteCNF.reindexWitnesses (coordinates p positive) (GraphMapOneHot.rows mode p)).trans
      (((WitnessEquiv.refl _).restrict _ _ (fun w => by
        change evaluate .cnf (liveRows mode p positive) w=true ↔ valid (script mode p positive).script w=true
        rw [script_valid])).trans
        (MemoizedPrograms.cachedWitnesses s)))⟩

def compactSAT (mode : Mode) : ParsimoniousReduction (GraphMapData.problem mode) satProblem where
  map p := (GraphMapOneHotReduction.compileWith mode p (live mode p)).formula
  witnesses p := (GraphMapOneHotReduction.compileWith mode p (live mode p)).witnesses

theorem guards_lengths (mode : Mode) (p : Instance) (positive : 0<p.targets)
    {N : Nat} (prior : Script (p.sources*p.targets) N) :
    ((guardsFor mode p positive).map (List.map (liftLiteral prior))).map List.length=
      List.replicate (GraphMapOneHotCosts.conflicts mode p) 2 := by
  simp [guardsFor,FiniteCNF.reindex,substitute,List.map_map,Function.comp_def,
    GraphMapOneHotCosts.conflict_lengths]

theorem live_parameters (mode : Mode) (p : Instance) (source : 0<p.sources)
    (host : 2≤p.targets) :
    let n := p.sources
    let h := p.targets
    let c := GraphMapOneHotCosts.conflicts mode p
    destinationParameters (live mode p (by omega)).formula =
      (n*h+n*(h-3),n*OneHotPrograms.clauses h+c,n*OneHotPrograms.occurrences h+2*c,min h 3) := by
  let positive : 0<p.targets := by omega
  let d := OneHotPrograms.sequence (blocks p positive)
  let g := (guardsFor mode p positive).map (List.map (liftLiteral d.script))
  let c := GraphMapOneHotCosts.conflicts mode p
  have domain := OneHotPrograms.parameters p.targets (blocks p positive) (by
    intro row mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    simp [block])
  have someBlocks : (blocks p positive).isEmpty=false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    have size := congrArg List.length (List.isEmpty_iff.mp empty)
    simp [blocks] at size
    omega
  have lengths : g.map List.length=List.replicate c 2 := guards_lengths mode p positive d.script
  have len := congrArg List.length lengths
  simp only [List.length_map,List.length_replicate] at len
  have occ : (g.map List.length).sum=2*c :=
    (congrArg List.sum lengths).trans (by simp [Nat.mul_comm])
  have width : ClauseCosts.width g≤2 := by
    rw [ClauseCosts.width,lengths,SubsetCardinality.conflict_width]
    split <;> omega
  have cap : 2≤min p.targets 3 := Nat.le_min.mpr ⟨host,by decide⟩
  change d.dimension=_ ∧ _ at domain
  rcases domain with ⟨size,clauses,occurrences,domainWidth⟩
  have domainLength : (blocks p positive).length=p.sources := by simp [blocks]
  simp only [domainLength,someBlocks,Bool.false_eq_true,ite_false] at size clauses occurrences domainWidth
  change destinationParameters (FiniteCNF.formula d.dimension (rows d.script++g))=_
  rw [SubsetCardinality.formula_parameters,List.length_append,List.map_append,List.sum_append,
    ClauseCosts.width_append,clauses,len,occurrences,occ,domainWidth]
  refine Prod.ext size (Prod.ext rfl (Prod.ext rfl ?_))
  exact Nat.max_eq_left (Nat.le_trans width cap)

theorem parameters (mode : Mode) (p : Instance) :
    let n := p.sources
    let h := p.targets
    let c := GraphMapOneHotCosts.conflicts mode p
    destinationParameters ((compactSAT mode).map p)=
      if n=0 then (0,0,0,0)
      else if h=0 then (0,1,0,0)
      else if exceeds mode p then (0,1,0,0)
      else if h=1 then if edgeFree p then (0,0,0,0) else (0,1,0,0)
      else if hasEmptyRelation mode p then (0,1,0,0)
      else (n*h+n*(h-3),n*OneHotPrograms.clauses h+c,n*OneHotPrograms.occurrences h+2*c,min h 3) := by
  by_cases empty : p.sources=0
  · simp only [compactSAT,compileWith,empty,dite_eq_left,ite_true]; rfl
  · simp only [compactSAT,compileWith,empty,dite_eq_right,ite_false]
    by_cases host : p.targets=0
    · simp only [host,dite_eq_left,ite_true]; rfl
    · simp only [host,dite_eq_right,ite_false]
      by_cases doesNotFit : exceeds mode p
      · simp only [doesNotFit,dite_eq_left,ite_true]; rfl
      · simp only [doesNotFit,dite_eq_right,ite_false]
        by_cases one : p.targets=1
        · simp only [one,dite_eq_left,ite_true]
          by_cases free : edgeFree p=true <;>
            simp only [free,dite_eq_left,dite_eq_right,ite_true,ite_false] <;> rfl
        · simp only [one,dite_eq_right,ite_false]
          by_cases bad : hasEmptyRelation mode p=true
          · simp only [bad,dite_eq_left,ite_true]; rfl
          · simp only [bad,dite_eq_right,ite_false]
            exact live_parameters mode p (by omega) (by omega)

theorem narrow (mode : Mode) (p : Instance) : ∀ row ∈ ((compactSAT mode).map p).clauses,row.length≤3 := by
  apply (ClauseCosts.width_le _ 3).mp
  change (destinationParameters ((compactSAT mode).map p)).2.2.2≤3
  rw [parameters]
  repeat' split
  all_goals first | exact Nat.min_le_right _ _ | decide

def compactThree (mode : Mode) : ParsimoniousReduction (GraphMapData.problem mode) NumericRoutes.threeSatProblem where
  map p := ⟨(compactSAT mode).map p,narrow mode p⟩
  witnesses p := (compactSAT mode).witnesses p

theorem count_eq (mode : Mode) (p : Instance) :
    let f := (compactSAT mode).map p
    EncodingBounds.modelCount f.n (PalomarBridge.formula f)=(GraphMapData.enumerate mode p).values.length :=
  OrdinaryCNF.count_of_equiv _ ((compactSAT mode).witnesses p) (GraphMapData.enumerate mode p)

end NPFormal.GraphMapCompactCNF
