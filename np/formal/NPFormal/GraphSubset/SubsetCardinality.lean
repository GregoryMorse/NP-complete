import NPFormal.SubsetKernels
import NPFormal.WeightedRows
import NPFormal.BinaryWidths
import NPFormal.TypedCNF
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetCardinality
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open VertexSubsets SubsetDuality SubsetRows

def cap (kind : SubsetDuality.Kind) (p : Instance) : Int :=
  if isCover kind then p.bound else (p.graph.n : Int)-p.bound

def counted {n : Nat} (kind : SubsetDuality.Kind) (w : Fin n → Bool) : Fin n → Bool :=
  if isCover kind then w else negate w

theorem cap_condition (kind : SubsetDuality.Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    (card (counted kind w) : Int)≤cap kind p ↔ cardinalCondition kind p w := by
  have rest := complement_card w
  unfold counted cap cardinalCondition
  cases isCover kind <;> simp <;> omega

def sourceBit {n : Nat} (kind : SubsetDuality.Kind) (i : Fin n) : Signed (Fin n) :=
  ⟨i,isCover kind⟩

theorem sourceBit_eval {n : Nat} (kind : SubsetDuality.Kind) (i : Fin n) (w : Fin n → Bool) :
    (sourceBit kind i).eval w=counted kind w i := by
  cases flag : isCover kind <;> simp [sourceBit,Signed.eval,counted,negate,flag]

def terms (kind : SubsetDuality.Kind) (n : Nat) : List (WeightedWords.Term (n+1)) :=
  (List.finRange n).map (fun i => (signedInput (sourceBit kind i),1))

theorem terms_length (kind : SubsetDuality.Kind) (n : Nat) : (terms kind n).length=n := by
  rw [terms,List.length_map,List.length_finRange]

theorem terms_mass (kind : SubsetDuality.Kind) (n : Nat) : WeightedWords.mass (terms kind n)=n := by
  simp [WeightedWords.mass,terms,List.map_map,Function.comp_def,List.map_const',
    List.sum_replicate_nat]

theorem terms_total {n : Nat} (kind : SubsetDuality.Kind) (w : Fin n → Bool) :
    WeightedWords.total (terms kind n) (WordCircuits.falseInput w)=card (counted kind w) := by
  unfold VertexSubsets.card
  rw [FiniteRegions.card_mass]
  simp only [WeightedWords.total,terms,List.map_map,Function.comp_def,FiniteRegions.mass,
    FiniteRegions.indicator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [WordCircuits.falseInput,signedInput_extend,sourceBit_eval]

def edgeClause {n : Nat} (kind : SubsetDuality.Kind) (e : Fin n × Fin n) : List (Signed (Fin n)) :=
  [sourceBit kind e.1,sourceBit kind e.2]

def conflictsFormula (kind : SubsetDuality.Kind) (p : Instance) : Formula (Fin p.graph.n) :=
  (conflicts kind p).map (edgeClause kind)

theorem edgeClause_iff {n : Nat} (kind : SubsetDuality.Kind) (w : Fin n → Bool) (u v : Fin n) :
    rowTruth .cnf ((edgeClause kind (u,v)).map (fun l => l.eval w))=true ↔
      pairCondition kind w u v := by
  cases flag : isCover kind <;> cases x : w u <;> cases y : w v <;>
    simp [edgeClause,sourceBit,Signed.eval,rowTruth,pairCondition,flag,x,y]

theorem conflicts_truth (kind : SubsetDuality.Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    evaluate .cnf (conflictsFormula kind p) w=true ↔ edgeCondition kind p w := by
  simp only [evaluate,conflictsFormula,List.all_map,List.all_eq_true,Function.comp_def,edgeCondition]
  exact forall_congr' (fun e => imp_congr_right (fun _ => edgeClause_iff kind w e.1 e.2))

def guarded (kind : SubsetDuality.Kind) (p : Instance) : Script p.graph.n (p.graph.n+1) :=
  sourceConstraints (.pure (WordCircuits.falsePrefix p.graph.n)) (conflictsFormula kind p)

def active (kind : SubsetDuality.Kind) (p : Instance) (b : Nat) : ConstantComparison.Result p.graph.n :=
  let core := WeightedRows.compile (BinaryWidths.width p.graph.n) (terms kind p.graph.n)
    (helper p.graph.n 1 0) b
  ⟨core.dimension,concat (guarded kind p) core.script,core.equal⟩

theorem active_valid (kind : SubsetDuality.Kind) (p : Instance) (b : Nat) (fits : b<p.graph.n)
    (bound : (b : Int)=cap kind p) (w : Fin p.graph.n → Bool) :
    valid (active kind p b).script w=true ↔ SubsetDuality.valid kind p w := by
  let width := BinaryWidths.width p.graph.n
  let t := terms kind p.graph.n
  let zero := helper p.graph.n 1 0
  let arithmetic := WeightedRows.compile width t zero b
  change valid (concat (guarded kind p) arithmetic.script) w=true ↔ _
  rw [concat_valid]
  have noOverflow : WeightedWords.mass t<2^width := by
    change WeightedWords.mass (terms kind p.graph.n)<2^(BinaryWidths.width p.graph.n)
    rw [terms_mass]
    exact BinaryWidths.fits _
  have guard : valid (guarded kind p) w=evaluate .cnf (conflictsFormula kind p) w := by
    unfold guarded
    rw [sourceConstraints_valid]
    rfl
  have state : Program.eval (program (guarded kind p)) w=WordCircuits.falseInput w := rfl
  have ands := WeightedRows.integer_valid width t zero b (Nat.lt_trans fits (BinaryWidths.fits _))
    noOverflow (WordCircuits.falseInput w) (WeightedWords.falseInput_zero w)
  rw [guard,state,ands,Bool.and_eq_true,conflicts_truth,decide_eq_true_eq]
  change edgeCondition kind p w ∧ WeightedWords.total (terms kind p.graph.n) (WordCircuits.falseInput w)≤b ↔ _
  rw [terms_total,source_characterization,and_comm]
  have converted : card (counted kind w)≤b ↔ (card (counted kind w) : Int)≤cap kind p := by
    rw [← bound]
    omega
  rw [converted,cap_condition]

theorem false_source (kind : SubsetDuality.Kind) (p : Instance) (neg : cap kind p<0)
    (w : Solutions (problem kind) p) : False := by
  have value := (cap_condition kind p w.val).mpr ((source_characterization kind p w.val).mp w.property).1
  omega

theorem inactive_valid (kind : SubsetDuality.Kind) (p : Instance) (large : (p.graph.n : Int)≤cap kind p)
    (w : Fin p.graph.n → Bool) :
    evaluate .cnf (conflictsFormula kind p) w=true ↔ SubsetDuality.valid kind p w := by
  have count : card (counted kind w)≤p.graph.n := by
    simpa only [card,FiniteRegions.card,List.length_finRange] using
      List.length_filter_le (counted kind w) (List.finRange p.graph.n)
  have cardGood := (cap_condition kind p w).mp (by omega)
  rw [conflicts_truth,source_characterization,iff_and_self]
  exact fun _ => cardGood

def falseCNF : CNF := ⟨0,[[]]⟩

theorem false_target (w : Solutions satProblem falseCNF) : False := by
  have impossible := (PalomarBridge.satisfied_iff_all falseCNF w.val).mp w.property
  cases impossible

def inactiveOutput (kind : SubsetDuality.Kind) (p : Instance) : CNF :=
  FiniteCNF.formula p.graph.n (conflictsFormula kind p)

def activeOutput (kind : SubsetDuality.Kind) (p : Instance) (b : Nat) : CNF :=
  GuardedPrograms.output (active kind p b).script

def output (kind : SubsetDuality.Kind) (p : Instance) : CNF :=
  if cap kind p<0 then falseCNF else
    if cap kind p<(p.graph.n : Int) then activeOutput kind p (cap kind p).toNat
    else inactiveOutput kind p

def inactiveWitnesses (kind : SubsetDuality.Kind) (p : Instance)
    (large : (p.graph.n : Int)≤cap kind p) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions satProblem (inactiveOutput kind p)) :=
  ((WitnessEquiv.refl (Fin p.graph.n → Bool)).restrict _ _
    (fun w => (inactive_valid kind p large w).symm)).trans
      (FiniteCNF.formulaWitnesses _ (conflictsFormula kind p))

def activeWitnesses (kind : SubsetDuality.Kind) (p : Instance) (nonnegative : 0≤cap kind p)
    (small : cap kind p<(p.graph.n : Int)) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions satProblem (activeOutput kind p (cap kind p).toNat)) :=
  ((WitnessEquiv.refl (Fin p.graph.n → Bool)).restrict _ _ (fun w =>
    (active_valid kind p (cap kind p).toNat (by omega) (Int.toNat_of_nonneg nonnegative) w).symm)).trans
      (MemoizedPrograms.cachedWitnesses (active kind p (cap kind p).toNat).script)

def witnesses (kind : SubsetDuality.Kind) (p : Instance) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions satProblem (output kind p)) := by
  unfold output
  split
  · next neg =>
      exact ⟨fun w => (false_source kind p neg w).elim,fun w => (false_target w).elim,
        fun w => (false_source kind p neg w).elim,fun w => (false_target w).elim⟩
  · next good =>
      split
      · next small => exact activeWitnesses kind p (Int.le_of_not_gt good) small
      · next large => exact inactiveWitnesses kind p (Int.le_of_not_gt large)

def sat (kind : SubsetDuality.Kind) : ParsimoniousReduction (problem kind) satProblem :=
  ⟨output kind,witnesses kind⟩

def conflictCount (kind : SubsetDuality.Kind) (p : Instance) : Nat :=
  (conflicts kind p).length

theorem conflict_lengths (kind : SubsetDuality.Kind) (p : Instance) :
    (conflictsFormula kind p).map List.length=List.replicate (conflictCount kind p) 2 := by
  simp [conflictsFormula,edgeClause,conflictCount,List.map_map,Function.comp_def,List.map_const']

theorem guarded_lengths (kind : SubsetDuality.Kind) (p : Instance) :
    (rows (guarded kind p)).map List.length=1::List.replicate (conflictCount kind p) 2 := by
  simp [guarded,sourceConstraints,GuardedPrograms.rows,Program.rows,FunctionalBlocks.frame,WordCircuits.falsePrefix,
    BooleanCells.falseValue,BooleanCells.falseRows,substitute,List.map_map,Function.comp_def,
    conflict_lengths]

def destinationParameters (f : CNF) : Nat × Nat × Nat × Nat :=
  (f.n,f.clauses.length,(f.clauses.map List.length).sum,ClauseCosts.width f.clauses)

theorem formula_parameters {n : Nat} (f : Formula (Fin n)) :
    destinationParameters (FiniteCNF.formula n f) =
      (n,f.length,(f.map List.length).sum,ClauseCosts.width f) := by
  simp [destinationParameters,FiniteCNF.formula,ClauseCosts.width,List.map_map,Function.comp_def]

theorem conflict_width (c : Nat) :
    (List.replicate c 2).foldr Nat.max 0=(if c=0 then 0 else 2) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.replicate_succ,List.foldr_cons,ih]
    by_cases empty : c=0 <;> simp [empty]

theorem inactive_parameters (kind : SubsetDuality.Kind) (p : Instance) :
    destinationParameters (inactiveOutput kind p)=
      (p.graph.n,conflictCount kind p,2*conflictCount kind p,
        if conflictCount kind p=0 then 0 else 2) := by
  rw [inactiveOutput,formula_parameters]
  have sizes := conflict_lengths kind p
  have count := congrArg List.length sizes
  simp only [List.length_map,List.length_replicate] at count
  rw [count,sizes,ClauseCosts.width,sizes,List.sum_replicate_nat,
    Nat.mul_comm (conflictCount kind p) 2,conflict_width]

theorem active_parameters (kind : SubsetDuality.Kind) (p : Instance) (b : Nat) (fits : b<p.graph.n) :
    let d := BinaryWidths.width p.graph.n
    let z := ConstantComparison.zeroDigits d b
    destinationParameters (activeOutput kind p b)=
      (p.graph.n+1+3*d*p.graph.n+(d-1),
       1+conflictCount kind p+10*d*p.graph.n+3*(d-1)+z,
       1+2*conflictCount kind p+30*d*p.graph.n+7*(d-1)+2*z,3) := by
  let d := BinaryWidths.width p.graph.n
  let zero := helper p.graph.n 1 0
  let core := WeightedRows.compile d (terms kind p.graph.n) zero b
  have sizes := WeightedRows.parameters d (terms kind p.graph.n) zero b
  rw [terms_length] at sizes
  have positive := BinaryWidths.positive p.graph.n
  have full := WeightedRows.width_eq d (terms kind p.graph.n) zero b
    (by rw [terms_length];exact Nat.mul_pos positive (by omega))
  have combined := concat_parameters (guarded kind p) core.script
  have guards := guarded_lengths kind p
  have count := congrArg List.length guards
  simp only [List.length_map,List.length_cons,List.length_replicate] at count
  rw [count,guards] at combined
  have guardWidth : ClauseCosts.width (rows (guarded kind p))≤3 := by
    rw [ClauseCosts.width,guards,List.foldr_cons,conflict_width]
    split <;> decide
  have maxWidth : Nat.max (ClauseCosts.width (rows (guarded kind p))) 3=3 :=
    Nat.max_eq_right guardWidth
  change destinationParameters (FiniteCNF.formula core.dimension (rows (concat (guarded kind p) core.script)))=_
  rw [formula_parameters,concat_width,full,maxWidth]
  simp only [core] at combined
  simp only [List.sum_cons,List.sum_replicate_nat] at combined
  rw [Nat.mul_comm (conflictCount kind p) 2] at combined
  rcases sizes with ⟨variables,clauses,literals⟩
  rw [clauses,literals] at combined
  change (core.dimension,_,_,_)=_
  rw [combined.1,combined.2]
  rw [show core.dimension=_ from variables]
  simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  rfl

theorem parameters (kind : SubsetDuality.Kind) (p : Instance) :
    let n := p.graph.n
    let c := conflictCount kind p
    let d := BinaryWidths.width n
    let z := ConstantComparison.zeroDigits d (cap kind p).toNat
    destinationParameters (output kind p)=
      if cap kind p<0 then (0,1,0,0)
      else if cap kind p<(n : Int) then
        (n+1+3*d*n+(d-1),1+c+10*d*n+3*(d-1)+z,1+2*c+30*d*n+7*(d-1)+2*z,3)
      else (n,c,2*c,if c=0 then 0 else 2) := by
  dsimp only
  unfold output
  split
  · rfl
  · split
    · next h => exact active_parameters kind p _ (by omega)
    · exact inactive_parameters kind p

theorem narrow (kind : SubsetDuality.Kind) (p : Instance) :
    ∀ r∈(output kind p).clauses,r.length≤3 := by
  apply (ClauseCosts.width_le _ 3).mp
  have width := congrArg (fun sizes : Nat × Nat × Nat × Nat => sizes.2.2.2) (parameters kind p)
  change ClauseCosts.width (output kind p).clauses=_ at width
  rw [width]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.zero_le _
      · exact Nat.le_succ _

def three (kind : SubsetDuality.Kind) : ParsimoniousReduction (problem kind) NumericRoutes.threeSatProblem where
  map p := ⟨output kind p,narrow kind p⟩
  witnesses p := witnesses kind p

end NPFormal.SubsetCardinality
