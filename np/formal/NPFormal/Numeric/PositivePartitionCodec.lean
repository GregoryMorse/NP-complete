import NPFormal.Numeric.PartitionPolicy
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PositivePartitionCodec
open NumericILP PartitionCore ZeroLayout

private theorem equal_dimension {n m : Nat} (pattern : Pattern n m) (clean : zeros pattern=0) : m=n := by
  have size := dimension pattern
  omega

theorem expanded_copy {n m : Nat} (pattern : Pattern n m) (clean : zeros pattern=0)
    (base : Nat) (i : Fin m) :
    expanded pattern base i=source pattern (Fin.cast (equal_dimension pattern clean) i) := by
  induction pattern generalizing base with
  | empty => exact Fin.elim0 i
  | keep v hp tail ih =>
    have cleanTail : zeros tail=0 := clean
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have same := ih cleanTail base j
      exact same
  | zero tail ih => simp [zeros] at clean

theorem encode_copy {n m : Nat} (pattern : Pattern n m) (clean : zeros pattern=0)
    (x : Fin n → Bool) (i : Fin m) : encode pattern x i=x (Fin.cast (equal_dimension pattern clean) i) := by
  induction pattern with
  | empty => exact Fin.elim0 i
  | keep v hp tail ih =>
    have cleanTail : zeros tail=0 := clean
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih cleanTail (fun k => x k.succ) j
  | zero tail ih => simp [zeros] at clean

theorem zero_count (p : SumInstance) (positive : ∀ i,0<p.items i) : ZeroSum.zeroCount p=0 := by
  rw [ZeroSum.zero_count,List.count_eq_zero]
  intro member
  obtain ⟨i,_,zero⟩ := List.mem_map.mp member
  exact Nat.ne_of_gt (positive i) zero

private theorem pack_cast {n m : Nat} (h : m=n) (items : Fin n → Nat) (target : Nat) :
    SumFields.pack (fun i : Fin m => items (Fin.cast h i)) target=SumFields.pack items target := by
  cases h
  rfl

def canonical (p : SumInstance) : SumInstance := SumFields.pack p.items p.target

theorem output_positive (p : SumInstance) (positive : ∀ i,0<p.items i) :
    ZeroSum.output p=canonical p := by
  let d := ZeroSum.description p
  have clean : zeros d.pattern=0 := zero_count p positive
  have same : ZeroSound.goal d.pattern p.target=p.target := by
    have tags := ZeroSum.tag_mass_formula p
    change tagMass d.pattern (ZeroSound.base d.pattern p.target)=
      ZeroSum.base p*2^zeros d.pattern-ZeroSum.base p at tags
    rw [clean,Nat.pow_zero,Nat.mul_one,Nat.sub_self] at tags
    exact (congrArg (p.target+·) tags).trans (Nat.add_zero _)
  have weights : expanded d.pattern (ZeroSound.base d.pattern p.target)=
      fun i => p.items (Fin.cast (equal_dimension d.pattern clean) i) := by
    funext i
    rw [expanded_copy d.pattern clean,d.original]
  change SumFields.pack _ _=_
  rw [show _ = p.target from same,weights]
  exact pack_cast _ _ _

def canonicalWitnesses (p : SumInstance) : WitnessEquiv (Solutions sumProblem p) (Solutions sumProblem (canonical p)) :=
  (WitnessEquiv.refl _).restrict _ _ (fun _ => Iff.rfl)

private theorem original_map (p : SumInstance) (positive : ∀ i,0<p.items i) (nonempty : 0<p.n)
    (feasible : p.target≤mass p.items) :
    PartitionPolicy.output p=
      (PartitionForward.positive (canonical p) positive).destination := by
  have outside : ¬(p.n=3 ∧ p.target=0 ∧ ∀ i,p.items i=0) := fun h =>
    Nat.ne_of_gt (positive ⟨0,nonempty⟩) (h.2.2 ⟨0,nonempty⟩)
  rw [PartitionPolicy.fallback p outside]
  have notEmpty : ¬(p.n=0 ∧ p.target=0) := fun h => Nat.ne_of_gt nonempty h.1
  simp only [PartitionForward.output,PartitionForward.candidate,dite_eq_right (Nat.not_lt_of_ge feasible),
    dite_eq_right notEmpty,PartitionForward.expanded]
  have same (q : SumInstance) (eq : q=canonical p) (weights : ∀ i,0<q.items i) :
      (PartitionForward.positive q weights).destination =
        (PartitionForward.positive (canonical p) positive).destination := by
    subst q
    rfl
  exact same _ (output_positive p positive) _

def candidate (p : SumInstance) : ReductionChoice.Candidate sumProblem PartitionSum.problem p :=
  if usable : (∀ i,0<p.items i) ∧ 0<p.n ∧ p.target≤mass p.items then
    let direct := PartitionForward.positive (canonical p) usable.1
    ⟨direct.destination,(canonicalWitnesses p).trans direct.witnesses⟩
  else PartitionPolicy.candidate p

def witnesses (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p) (Solutions PartitionSum.problem (candidate p).destination) :=
  (candidate p).witnesses

def reduction : ParsimoniousReduction sumProblem PartitionSum.problem where
  map p := (candidate p).destination
  witnesses := witnesses

theorem map_eq (p : SumInstance) : reduction.map p=PartitionPolicy.output p := by
  change (candidate p).destination=_
  unfold candidate
  split
  · rename_i usable
    exact (original_map p usable.1 usable.2.1 usable.2.2).symm
  · rfl

end NPFormal.PositivePartitionCodec
