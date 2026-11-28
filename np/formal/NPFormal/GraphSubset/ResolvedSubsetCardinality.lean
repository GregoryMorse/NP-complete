import NPFormal.GraphSubset.SubsetCardinality
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ResolvedSubsetCardinality
open SubsetDuality SubsetKernels SubsetCardinality

def trueCNF : CNF := ⟨0,[]⟩

def emptyWitness : Solutions satProblem trueCNF :=
  ⟨fun i => Fin.elim0 i,fun j => Fin.elim0 j⟩

def knownTrue (kind : Kind) (p : Instance) (boundary : extreme kind p=true)
    (empty : conflictCount kind p=0) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions satProblem trueCNF) where
  encode _ := emptyWitness
  decode _ := ⟨canonical kind p,(canonical_source kind p boundary).mpr empty⟩
  decode_encode w := Subtype.ext (extreme_word kind p boundary w.val w.property).symm
  encode_decode _ := Subtype.ext (funext (fun i => Fin.elim0 i))

def knownFalse (kind : Kind) (p : Instance) (boundary : extreme kind p=true)
    (nonempty : conflictCount kind p≠0) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions satProblem falseCNF) :=
  let impossible := fun w : Solutions (problem kind) p => extreme_empty kind p boundary nonempty w.val w.property
  ⟨fun w => (impossible w).elim,fun w => (false_target w).elim,
   fun w => (impossible w).elim,fun w => (false_target w).elim⟩

def output (kind : Kind) (p : Instance) : CNF :=
  if extreme kind p then
    if conflictCount kind p=0 then trueCNF else falseCNF
  else SubsetCardinality.output kind p

def witnesses (kind : Kind) (p : Instance) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions satProblem (output kind p)) := by
  unfold output
  split
  · next found =>
    split
    · next empty => exact knownTrue kind p found empty
    · next nonempty => exact knownFalse kind p found nonempty
  · exact SubsetCardinality.witnesses kind p

def reduction (kind : Kind) : ParsimoniousReduction (problem kind) satProblem :=
  ⟨output kind,witnesses kind⟩

theorem count_eq (kind : Kind) (p : Instance) (source : Enumeration (Solutions (problem kind) p)) :
    EncodingBounds.modelCount (output kind p).n (PalomarBridge.formula (output kind p))=
      source.values.length :=
  OrdinaryCNF.count_of_equiv (output kind p) (witnesses kind p) source

theorem false_needs_clause (q : CNF) (unsat : Solutions satProblem q → False) :
    1≤q.clauses.length := by
  apply Nat.le_of_not_gt
  intro size
  have noRows := List.length_eq_zero_iff.mp (show q.clauses.length=0 by omega)
  apply unsat
  refine ⟨fun _ => false,(PalomarBridge.satisfied_iff_all q _).mpr ?_⟩
  simp [noRows]

theorem extreme_parameters (kind : Kind) (p : Instance) (boundary : extreme kind p=true) :
    destinationParameters (output kind p)=if conflictCount kind p=0 then (0,0,0,0) else (0,1,0,0) := by
  simp only [output,boundary,ite_true]
  split <;> rfl

def SizeLE (a b : CNF) : Prop :=
  a.n≤b.n ∧ a.clauses.length≤b.clauses.length ∧
    (a.clauses.map List.length).sum≤(b.clauses.map List.length).sum ∧
    ClauseCosts.width a.clauses≤ClauseCosts.width b.clauses

theorem extreme_minimum (kind : Kind) (p : Instance) (boundary : extreme kind p=true)
    (q : CNF) (correct : Solutions satProblem q → Solutions (problem kind) p) :
    SizeLE (output kind p) q := by
  rw [show output kind p=(if conflictCount kind p=0 then trueCNF else falseCNF) from by
    simp only [output,boundary,ite_true]]
  split
  · simp [SizeLE,trueCNF,ClauseCosts.width]
  · next nonempty =>
    have impossible : Solutions satProblem q → False := fun w =>
      extreme_empty kind p boundary nonempty (correct w).val (correct w).property
    simpa [SizeLE,falseCNF,ClauseCosts.width] using false_needs_clause q impossible

theorem strict_positive_requires_variable (q : CNF) (factor : Nat) (strict : 1<factor)
    (scaled : EncodingBounds.modelCount q.n (PalomarBridge.formula q)=factor) : 1≤q.n := by
  have capacity := EncodingBounds.modelCount_bound q.n (PalomarBridge.formula q)
  rw [scaled] at capacity
  cases n : q.n
  · simp [n] at capacity
    omega
  · omega

theorem dominates_reference (kind : Kind) (p : Instance) :
    SizeLE (output kind p) (SubsetCardinality.output kind p) := by
  cases boundary : extreme kind p
  · have same : output kind p=SubsetCardinality.output kind p := by simp [output,boundary]
    rw [same]
    simp [SizeLE]
  · exact extreme_minimum kind p boundary _ (SubsetCardinality.witnesses kind p).decode

theorem actual_cap_zero (kind : Kind) (p : Instance) (boundary : extreme kind p=true) :
    cap kind p=0 := by
  unfold extreme at boundary
  unfold cap
  cases cover : isCover kind <;> simp [cover] at boundary ⊢ <;> omega

theorem cap_zero_iff (kind : Kind) (p : Instance) :
    extreme kind p=true ↔ cap kind p=0 := by
  unfold extreme cap
  cases isCover kind <;> simp <;> omega

theorem parameters (kind : Kind) (p : Instance) :
    let n := p.graph.n
    let c := conflictCount kind p
    let d := BinaryWidths.width n
    let z := ConstantComparison.zeroDigits d (cap kind p).toNat
    destinationParameters (output kind p)=
      if cap kind p<0 then (0,1,0,0)
      else if cap kind p=0 then (0,if c=0 then 0 else 1,0,0)
      else if cap kind p<(n : Int) then
        (n+1+3*d*n+(d-1),1+c+10*d*n+3*(d-1)+z,1+2*c+30*d*n+7*(d-1)+2*z,3)
      else (n,c,2*c,if c=0 then 0 else 2) := by
  by_cases zero : cap kind p=0
  · have selected := (cap_zero_iff kind p).mpr zero
    rw [extreme_parameters kind p selected]
    simp only [zero,Int.lt_irrefl,ite_false,ite_true]
    split <;> rfl
  · have other : ¬extreme kind p=true := fun h => zero ((cap_zero_iff kind p).mp h)
    rw [show output kind p=SubsetCardinality.output kind p from by simp [output,other]]
    simp only [zero,ite_false]
    exact SubsetCardinality.parameters kind p

theorem narrow (kind : Kind) (p : Instance) : ∀ row∈(output kind p).clauses,row.length≤3 := by
  apply (ClauseCosts.width_le _ 3).mp
  have width := congrArg (fun sizes : Nat × Nat × Nat × Nat => sizes.2.2.2) (parameters kind p)
  change ClauseCosts.width (output kind p).clauses=_ at width
  rw [width]
  split
  · exact Nat.zero_le _
  · split
    · split <;> exact Nat.zero_le _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.zero_le _
        · exact Nat.le_succ _

def three (kind : Kind) : ParsimoniousReduction (problem kind) NumericRoutes.threeSatProblem where
  map p := ⟨output kind p,narrow kind p⟩
  witnesses p := witnesses kind p

theorem strictly_smaller (kind : Kind) (p : Instance) (nonzero : 0<p.graph.n)
    (boundary : extreme kind p=true) : (output kind p).n<(SubsetCardinality.output kind p).n := by
  have zero := actual_cap_zero kind p boundary
  have shape := SubsetCardinality.parameters kind p
  dsimp only at shape
  rw [zero] at shape
  have positiveN : (0 : Int)<p.graph.n := by omega
  simp only [Int.toNat_zero,Int.lt_irrefl,ite_false,positiveN,ite_true] at shape
  have variables := congrArg Prod.fst shape
  have opt := extreme_parameters kind p boundary
  have noVariables : (output kind p).n=0 := by
    change (destinationParameters (output kind p)).1=0
    rw [opt]
    split <;> rfl
  rw [noVariables]
  change (destinationParameters (SubsetCardinality.output kind p)).1>0
  rw [variables]
  omega

end NPFormal.ResolvedSubsetCardinality
