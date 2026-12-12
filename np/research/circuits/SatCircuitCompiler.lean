import BooleanCircuitModel
import NPFormal.TypedCNF
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatCircuitCompiler
open BooleanCircuitModel

def negative (p : CNF) : List (Fin p.n) :=
  (List.finRange p.n).filter (fun v => p.clauses.any (fun c => c.any (fun l => l.index == v && !l.positive)))

def long (p : CNF) : List (Fin p.clauses.length) :=
  (List.finRange p.clauses.length).filter (fun c => decide (2 ≤ (p.clauses.get c).length))

abbrev afterNeg (p : CNF) := p.n + (negative p).length
abbrev afterOr (p : CNF) := afterNeg p + (long p).length

theorem negative_listed (p : CNF) (c : List (Literal p.n)) (l : Literal p.n)
    (hc : c ∈ p.clauses) (hl : l ∈ c) (neg : l.positive=false) : l.index ∈ negative p := by
  apply List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
  exact List.any_eq_true.mpr ⟨c,hc,List.any_eq_true.mpr ⟨l,hl,by simp [neg]⟩⟩

theorem long_listed (p : CNF) (c : Fin p.clauses.length) :
    c ∈ long p ↔ 2 ≤ (p.clauses.get c).length := by simp [long]

abbrev negBank (p : CNF) : List Gate := (negative p).map (fun i => .neg i.val)

def literalRef (p : CNF) (l : Literal p.n) : Nat :=
  if l.positive then l.index.val else p.n+(negative p).idxOf l.index

theorem literal_bound (p : CNF) (c : List (Literal p.n)) (l : Literal p.n)
    (hc : c ∈ p.clauses) (hl : l ∈ c) : literalRef p l<afterNeg p := by
  have declared := l.index.isLt
  cases pol : l.positive
  · have rank := List.idxOf_lt_length_of_mem (negative_listed p c l hc hl pol)
    simp only [literalRef,pol,Bool.false_eq_true,ite_false,afterNeg]
    omega
  · simp only [literalRef,pol,ite_true,afterNeg]
    omega

abbrev orBank (p : CNF) : List Gate :=
  (long p).map (fun c => .disj ((p.clauses.get c).map (literalRef p)))

theorem neg_scoped (p : CNF) : ∀ g ∈ negBank p,g.scoped p.n=true := by
  intro g h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  simp [Gate.scoped,Gate.arguments,v.isLt]

theorem or_scoped (p : CNF) : ∀ g ∈ orBank p,g.scoped (afterNeg p)=true := by
  intro g h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  apply (scoped_iff _ _).mpr
  intro i known
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp known
  exact literal_bound p _ l (List.get_mem _ _) hl

def clauseRef (p : CNF) (i : Fin p.clauses.length) : Nat :=
  if i ∈ long p then afterNeg p+(long p).idxOf i
  else ((p.clauses.get i).head?.map (literalRef p)).getD 0

def NonemptyRows (p : CNF) := ∀ c ∈ p.clauses,c ≠ []

theorem clause_bound (p : CNF) (clean : NonemptyRows p) (i : Fin p.clauses.length) :
    clauseRef p i < afterOr p := by
  unfold clauseRef
  split
  · rename_i h
    have rank := List.idxOf_lt_length_of_mem h
    change afterNeg p+(long p).idxOf i < afterNeg p+(long p).length
    omega
  · cases h : p.clauses.get i with
    | nil => exact (clean _ (List.get_mem _ _) h).elim
    | cons l rest =>
      have member : l∈p.clauses.get i := by rw [h]; exact List.mem_cons_self
      have bound := literal_bound p _ l (List.get_mem _ _) member
      simp only [h,List.head?_cons,Option.map_some,Option.getD_some]
      change literalRef p l < afterNeg p+(long p).length
      omega

def clauseRefs (p : CNF) : List Nat := (List.finRange p.clauses.length).map (clauseRef p)

def gates (p : CNF) : List Gate :=
  negBank p++orBank p++(if 1 < p.clauses.length then [Gate.conj (clauseRefs p)] else [])

theorem core_well_formed (p : CNF) : wellFormed p.n (negBank p++orBank p)=true := by
  rw [well_formed_append]
  have order : p.n+(negBank p).length=afterNeg p := by simp [negBank]
  rw [order,bank_scoped p.n p.n _ (Nat.le_refl _) (neg_scoped p),
    bank_scoped (afterNeg p) (afterNeg p) _ (Nat.le_refl _) (or_scoped p)]
  rfl

theorem core_length (p : CNF) : p.n+(negBank p++orBank p).length = afterOr p := by
  simp only [negBank,orBank,List.length_map,List.length_append,afterNeg,afterOr]
  omega

def live (p : CNF) (nonzero : 0 < p.clauses.length) (clean : NonemptyRows p) : Circuit where
  inputs := p.n
  gates := gates p
  output := .node (if 1 < p.clauses.length then afterOr p else clauseRef p ⟨0,nonzero⟩)
  ordered := by
    change wellFormed p.n ((negBank p++orBank p)++_) = true
    rw [well_formed_append,core_well_formed,Bool.true_and,core_length]
    split
    · have h : (Gate.conj (clauseRefs p)).scoped (afterOr p)=true := by
        apply (scoped_iff _ _).mpr
        intro v hv
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
        exact clause_bound p clean i
      simp [wellFormed,h]
    · rfl
  output_safe := by
    unfold gates
    change decide ((if 1 < p.clauses.length then afterOr p else clauseRef p ⟨0,nonzero⟩) < _)=true
    split
    · rename_i many
      simp only [List.length_append,List.length_cons,List.length_nil,decide_eq_true_eq]
      have size := core_length p
      simp only [List.length_append] at size
      omega
    · rename_i one
      rw [List.append_nil,core_length,decide_eq_true_eq]
      exact clause_bound p clean ⟨0,nonzero⟩

abbrev inputs {p : CNF} (w : Fin p.n → Bool) := BooleanCircuitModel.assignment w

abbrev negValues (p : CNF) (w : Fin p.n → Bool) := execute (inputs w) (negBank p)

abbrev coreValues (p : CNF) (w : Fin p.n → Bool) := execute (negValues p w) (orBank p)

@[simp] theorem inputs_length {p : CNF} (w : Fin p.n → Bool) : (inputs w).length=p.n := List.length_ofFn

@[simp] theorem neg_values_length (p : CNF) (w : Fin p.n → Bool) : (negValues p w).length = afterNeg p := by
  simp only [execute_length,inputs_length,negBank,List.length_map]

@[simp] theorem core_values_length (p : CNF) (w : Fin p.n → Bool) : (coreValues p w).length = afterOr p := by
  rw [execute_length,neg_values_length,List.length_map]

theorem literal_value (p : CNF) (w : Fin p.n → Bool) (c : List (Literal p.n)) (l : Literal p.n)
    (hc : c∈p.clauses) (hl : l∈c) : read (negValues p w) (literalRef p l) = l.eval w := by
  cases pol : l.positive
  · have rank := List.idxOf_lt_length_of_mem (negative_listed p c l hc hl pol)
    let ix : Fin (negBank p).length := ⟨(negative p).idxOf l.index,by simpa only [negBank,List.length_map] using rank⟩
    have h := bank_read (inputs w) (negBank p) (by simpa only [inputs_length] using neg_scoped p) ix
    have row : (negBank p).get ix = Gate.neg l.index.val := by
      change ((negative p).map _)[ix.val]'ix.isLt = _
      rw [List.getElem_map]
      exact congrArg (fun v : Fin p.n => Gate.neg v.val) (List.getElem_idxOf rank)
    rw [row,inputs_length] at h
    simpa [ix,literalRef,Literal.eval,Gate.value,pol,read_assignment] using h
  · simp only [literalRef,Literal.eval,pol,ite_true]
    rw [execute_retains _ _ _ (by rw [inputs_length]; exact l.index.isLt),read_assignment]

theorem clause_value (p : CNF) (w : Fin p.n → Bool) (clean : NonemptyRows p)
    (i : Fin p.clauses.length) : read (coreValues p w) (clauseRef p i) =
      (p.clauses.get i).any (fun l => l.eval w) := by
  have hc : p.clauses.get i ∈ p.clauses := List.get_mem _ _
  unfold clauseRef
  split
  · rename_i longClause
    have rank := List.idxOf_lt_length_of_mem longClause
    let ix : Fin (orBank p).length := ⟨(long p).idxOf i,by simpa only [orBank,List.length_map] using rank⟩
    have h := bank_read (negValues p w) (orBank p) (by simpa only [neg_values_length] using or_scoped p) ix
    have row : (orBank p).get ix = Gate.disj ((p.clauses.get i).map (literalRef p)) := by
      change ((long p).map _)[ix.val]'ix.isLt = _
      rw [List.getElem_map]
      exact congrArg (fun c : Fin p.clauses.length => Gate.disj ((p.clauses.get c).map (literalRef p)))
        (List.getElem_idxOf rank)
    rw [row,neg_values_length] at h
    rw [show afterNeg p+(long p).idxOf i=afterNeg p+ix.val from rfl,h]
    simp only [Gate.value,List.any_map,Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨l,hl,h⟩ => ⟨l,hl,(literal_value p w _ l hc hl).symm.trans h⟩,
      fun ⟨l,hl,h⟩ => ⟨l,hl,(literal_value p w _ l hc hl).trans h⟩⟩
  · rename_i short
    have atMost : (p.clauses.get i).length<2 := Nat.lt_of_not_ge (fun h => short ((long_listed p i).mpr h))
    cases shape : p.clauses.get i with
    | nil => exact (clean _ hc shape).elim
    | cons l rest =>
      have single : rest=[] := by simp only [shape,List.length_cons] at atMost; exact List.length_eq_zero_iff.mp (by omega)
      subst rest
      simp only [List.head?_cons,Option.map_some,Option.getD_some,List.any_cons,List.any_nil,Bool.or_false]
      have h : l ∈ p.clauses.get i := by rw [shape]; exact List.mem_cons_self
      rw [execute_retains _ _ _ (by rw [neg_values_length]; exact literal_bound p _ _ hc h),literal_value p w _ _ hc h]

theorem all_refs (p : CNF) (w : Fin p.n → Bool) (clean : NonemptyRows p) :
    (clauseRefs p).all (read (coreValues p w))=true ↔ p.Satisfied w := by
  rw [PalomarBridge.satisfied_iff_all]
  simp only [clauseRefs,List.all_map,Function.comp_def,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro test c found
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp found
    exact (clause_value p w clean i).symm.trans (test i)
  · intro test i
    exact (clause_value p w clean i).trans (test _ (List.get_mem _ _))

theorem live_correct (p : CNF) (w : Fin p.n → Bool) (nonzero : 0<p.clauses.length) (clean : NonemptyRows p) :
    accepts (live p nonzero clean) w = true ↔ p.Satisfied w := by
  change read (execute (inputs w) (gates p)) _ = true ↔ _
  unfold gates
  rw [execute_append,execute_append]
  split
  · rename_i many
    change read (coreValues p w ++ [(clauseRefs p).all (read (coreValues p w))]) (afterOr p)=true ↔ _
    have h : read (coreValues p w ++ [(clauseRefs p).all (read (coreValues p w))])
        (afterOr p) = (clauseRefs p).all (read (coreValues p w)) := by
      unfold BooleanCircuitModel.read
      rw [List.getElem?_append_right (by simp)]
      simp [core_values_length]
    rw [h,all_refs p w clean]
  · rename_i one
    change read (coreValues p w) (clauseRef p ⟨0,nonzero⟩)=true ↔ _
    rw [clause_value p w clean]
    rw [PalomarBridge.satisfied_iff_all,List.all_eq_true]
    constructor
    · intro accepted c hc
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
      have fit := i.isLt
      have eq : i = ⟨0,nonzero⟩ := Fin.ext (by omega)
      rw [eq]
      exact accepted
    · intro accepted
      exact accepted _ (List.get_mem _ _)

def falseCircuit : Circuit := ⟨0,[],.constant false,rfl,rfl⟩

def trueCircuit (n : Nat) : Circuit := ⟨n,[],.constant true,rfl,rfl⟩

theorem unsat_of_empty (p : CNF) (empty : []∈p.clauses) (w : Solutions satProblem p) : False := by
  have sat := (PalomarBridge.satisfied_iff_all p w.val).mp w.property
  have no := List.all_eq_true.mp sat [] empty
  contradiction

def output (p : CNF) : Circuit :=
  if empty : []∈p.clauses then falseCircuit
  else if h : 0<p.clauses.length then live p h (fun _ member nil => empty (nil ▸ member))
  else trueCircuit p.n

def reduction : ParsimoniousReduction satProblem problem where
  map := output
  witnesses p := by
    change WitnessEquiv (Solutions satProblem p) (Solutions problem (output p))
    unfold output
    split
    · exact FiniteResolution.empty (unsat_of_empty p ‹[]∈p.clauses›) (fun w => by
        have bad : false=true := w.property
        contradiction)
    · split
      · exact (WitnessEquiv.refl _).restrict _ _ (fun w => (live_correct p w _ _).symm)
      · have nil : p.clauses=[] := List.length_eq_zero_iff.mp (by omega)
        exact (WitnessEquiv.refl _).restrict _ _ (fun w => by
          change p.Satisfied w ↔ true=true
          rw [PalomarBridge.satisfied_iff_all p w,nil]
          rfl)

def three : ParsimoniousReduction NumericRoutes.threeSatProblem problem := TypedCNF.inclusion.trans reduction

theorem negative_bank_minimum (p : CNF) (candidate : List (Fin p.n))
    (provides : ∀ i∈negative p,i∈candidate) : (negBank p).length ≤ candidate.length := by
  have distinct : (negative p).Nodup := (List.nodup_finRange _).filter _
  rw [negBank,List.length_map]
  exact distinct.length_le_of_subset provides

theorem dimensions (p : CNF) :
    (gates p).length = (negative p).length+(long p).length+(if 1<p.clauses.length then 1 else 0) ∧
    wires (gates p) = (negative p).length + ((long p).map (fun i => (p.clauses.get i).length)).sum
      +(if 1<p.clauses.length then p.clauses.length else 0) := by
  unfold gates wires
  have ones : ∀ xs : List (Fin p.n), (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; omega
  split <;> simp [negBank,orBank,Gate.arguments,clauseRefs,List.sum_append,List.map_map,List.map_const,Nat.add_assoc,
    Function.comp_def,ones]

end NPFormal.SatCircuitCompiler
