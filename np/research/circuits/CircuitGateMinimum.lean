import CircuitCosts
import NPFormal.IsolatedModels
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CircuitGateMinimum
open GadgetSubstitution FunctionalBlocks CircuitGateBlocks CircuitCosts
local notation "flipBit" => IsolatedModels.flip

def directAnd {n : Nat} (narrow : Bool) (args : List (Signed (Fin n))) : Fragment n narrow :=
  let gate := CircuitGateBlocks.orGate narrow (args.map Signed.neg)
  {gate with output := gate.output.neg}

theorem direct_and_value {n : Nat} (narrow : Bool) (args : List (Signed (Fin n))) (x : Fin n → Bool) :
    let f := directAnd narrow args
    f.output.eval (f.program.eval x)=args.all (fun l => l.eval x) := by
  have h := or_value narrow (args.map Signed.neg) x
  dsimp only at h
  simp only [directAnd,eval_neg,h]
  clear h
  induction args with
  | nil => rfl
  | cons a args ih =>
    cases ha : a.eval x <;> simp [ha,List.any_map,Function.comp_def]
    simpa [List.any_map,Function.comp_def] using congrArg Bool.not ih

theorem direct_and_shape {n : Nat} (narrow : Bool) (args : List (Signed (Fin n))) :
    Shape (directAnd narrow args).program (orCost narrow args.length) := by
  simpa only [directAnd,List.length_map] using or_shape narrow (args.map Signed.neg)

theorem raw_direct_dominates (arity : Nat) (many : 2<arity) :
    (orCost false arity).helpers < (andCost (arity-1)).helpers ∧
    (orCost false arity).clauses < (andCost (arity-1)).clauses ∧
    (orCost false arity).occurrences < (andCost (arity-1)).occurrences := by
  simp only [orCost,andCost,Bool.false_eq_true,ite_false]
  constructor
  · omega
  · constructor <;> omega

theorem narrow_fold_dominates (arity : Nat) (many : 2<arity) :
    (andCost (arity-1)).helpers = (orCost true arity).helpers ∧
    (andCost (arity-1)).clauses < (orCost true arity).clauses ∧
    (andCost (arity-1)).occurrences < (orCost true arity).occurrences := by
  simp only [orCost,andCost,ite_true]
  constructor
  · omega
  · constructor <;> omega

def outOf {n : Nat} (w : Fin (n+1) → Bool) : Bool := w (Fin.last n)
def someIn {n : Nat} (w : Fin (n+1) → Bool) : Bool := (List.finRange n).any (fun i => w i.castSucc)
def Correct {n : Nat} (rows : Formula (Fin (n+1))) : Prop :=
  ∀ w,evaluate .cnf rows w=true ↔ outOf w=someIn w

def zeroWord (n : Nat) : Fin (n+1) → Bool := fun _ => false
abbrev badHub (n : Nat) := flipBit (zeroWord n) (Fin.last n)

theorem input_ne_output {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro same
  have val := congrArg Fin.val same
  have inside := i.isLt
  change i.val=n at val
  omega

theorem someIn_hot {n : Nat} (i : Fin n) : someIn (flipBit (zeroWord n) i.castSucc)=true := by
  apply List.any_eq_true.mpr
  exact ⟨i,List.mem_finRange _,by simp [IsolatedModels.flip,zeroWord]⟩

theorem someIn_hub (n : Nat) : someIn (badHub n)=false := by
  simp [someIn,IsolatedModels.flip,zeroWord,List.any_eq_false,input_ne_output]

theorem zero_isolated {n : Nat} (rows : Formula (Fin (n+1))) (valid : Correct rows) :
    ∀ i,evaluate .cnf rows (flipBit (zeroWord n) i)=false := by
  intro i
  apply Bool.eq_false_iff.mpr
  intro accepts
  have same := (valid _).mp accepts
  refine Fin.lastCases ?_ (fun j => ?_) i same
  · simp [outOf,IsolatedModels.flip,zeroWord,someIn,input_ne_output]
  · intro jSame
    have value : outOf (flipBit (zeroWord n) j.castSucc)=false := by
      simp [outOf,IsolatedModels.flip,zeroWord,Ne.symm (input_ne_output j)]
    rw [value,someIn_hot] at jSame
    contradiction

theorem flip_hub_valid {n : Nat} (rows : Formula (Fin (n+1))) (valid : Correct rows) :
    ∀ i,evaluate .cnf rows (flipBit (badHub n) i)=true := by
  intro i
  apply (valid _).mpr
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [outOf,someIn,IsolatedModels.flip,zeroWord,input_ne_output]
  · have output : outOf (flipBit (badHub n) j.castSucc)=true := by
      simp [outOf,IsolatedModels.flip,zeroWord,Ne.symm (input_ne_output j)]
    rw [output]
    symm
    exact List.any_eq_true.mpr ⟨j,List.mem_finRange _,by simp [IsolatedModels.flip,zeroWord,input_ne_output]⟩

theorem wide_row {n : Nat} (rows : Formula (Fin (n+1))) (valid : Correct rows) :
    ∃ row ∈ rows,n+1 ≤ row.length := by
  have reject := zero_isolated rows valid (Fin.last n)
  rw [CNFSlices.evaluate_eq] at reject
  obtain ⟨row,member,bad⟩ := List.all_eq_false.mp reject
  have ports : ∀ i : Fin (n+1),i∈row.map Signed.var := by
    intro i
    have before := List.all_eq_true.mp ((CNFSlices.evaluate_eq _ _) ▸ flip_hub_valid rows valid i) _ member
    obtain ⟨l,hl,on⟩ := List.any_eq_true.mp before
    have after : row.any (fun l => l.eval (flipBit (flipBit (badHub n) i) i))=false := by
      have same : flipBit (flipBit (badHub n) i) i = badHub n := by
        funext j
        by_cases hit : j=i <;> simp [IsolatedModels.flip,hit]
      rw [same]
      exact Bool.eq_false_iff.mpr bad
    exact List.mem_map.mpr ⟨l,hl,IsolatedModels.critical_coordinate _ _ _ l hl on after⟩
  exact ⟨row,member,by simpa using
    (List.nodup_finRange (n+1)).length_le_of_subset (fun i _ => ports i)⟩

theorem every_row_binary {n : Nat} (rows : Formula (Fin (n+1))) (valid : Correct rows) (arity : 0<n) :
    ∀ row∈rows,2≤row.length := by
  have zeros : evaluate .cnf rows (zeroWord n)=true := (valid _).mpr (by simp [outOf,someIn,zeroWord])
  have ones : evaluate .cnf rows (fun _ => true)=true := (valid _).mpr (by
    simp only [outOf]
    symm
    exact List.any_eq_true.mpr ⟨⟨0,arity⟩,List.mem_finRange _,rfl⟩)
  intro row whereRow
  have f := List.all_eq_true.mp ((CNFSlices.evaluate_eq _ _) ▸ zeros) row whereRow
  have t := List.all_eq_true.mp ((CNFSlices.evaluate_eq _ _) ▸ ones) row whereRow
  cases row with
  | nil => simp at f
  | cons l rest =>
    cases rest with
    | nil => cases h : l.positive <;> simp [Signed.eval,zeroWord,h] at f t
    | cons l' tail => simp

theorem minimum_two_per_row {V : Type} (rows : Formula V) (minWidth : ∀ r∈rows,2≤r.length) :
    2*rows.length≤(rows.map List.length).sum := by
  induction rows with
  | nil => simp
  | cons a rest ih =>
    have head := minWidth a List.mem_cons_self
    have tail := ih (fun r hr => minWidth r (List.mem_cons_of_mem _ hr))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem weighted_row {V : Type} (rows : Formula V) (row : List (Signed V)) (seen : row∈rows)
    (minWidth : ∀ r∈rows,2≤r.length) : row.length+2*(rows.length-1)≤(rows.map List.length).sum := by
  induction rows with
  | nil => simp at seen
  | cons r rs ih =>
    rcases List.mem_cons.mp seen with h|h
    · subst r
      have tail := minimum_two_per_row rs (fun r hr => minWidth r (List.mem_cons_of_mem _ hr))
      simp only [List.length_cons,Nat.add_sub_cancel,List.map_cons,List.sum_cons]
      omega
    · have tail := ih h (fun x hx => minWidth x (List.mem_cons_of_mem _ hx))
      have first := minWidth r List.mem_cons_self
      have positive : 0<rs.length := List.length_pos_of_mem h
      simp only [List.length_cons,Nat.add_sub_cancel,List.map_cons,List.sum_cons]
      omega

theorem helper_free_minimum {n : Nat} (rows : Formula (Fin (n+1))) (valid : Correct rows) (arity : 0<n) :
    n+1≤rows.length ∧ 3*n+1≤(rows.map List.length).sum ∧ n+1≤ClauseCosts.width rows := by
  have zero : evaluate .cnf rows (zeroWord n)=true := (valid _).mpr (by simp [outOf,someIn,zeroWord])
  have many := IsolatedModels.clause_lower rows (zeroWord n) zero (zero_isolated rows valid)
  obtain ⟨row,seen,wide⟩ := wide_row rows valid
  have weight := weighted_row rows row seen (every_row_binary rows valid arity)
  have fits := (ClauseCosts.width_le rows _).mp (Nat.le_refl _) row seen
  exact ⟨many,by omega,by omega⟩

def positivePins (n : Nat) : List (Signed (Fin n)) := (List.finRange n).map (fun i => ⟨i,true⟩)

theorem raw_correct (n : Nat) : Correct (orRows (positivePins n)) := by
  intro w
  let layout := PrivateLayout.join n 1 Bool
  let word := layout.decode w
  have pair : layout.encode (word.1,word.2)=w := layout.encode_decode w
  have h := or_semantics (positivePins n) word.1 word.2
  rw [pair,BooleanCells.values_iff] at h
  have readOut : word.2 0=outOf w := by
    change w (Fin.natAdd n (0 : Fin 1))=w (Fin.last n)
    rfl
  rw [readOut] at h
  simpa [positivePins,word,layout,PrivateLayout.join,Signed.eval,someIn,Fin.castSucc,Function.comp_def] using h

theorem minimum_attained (n : Nat) (positive : 0<n) :
    let rows := orRows (positivePins n)
    Correct rows ∧ rows.length=n+1 ∧ (rows.map List.length).sum=3*n+1 ∧
      ClauseCosts.width rows=n+1 := by
  have dims := raw_or_dimensions (positivePins n)
  have length : (positivePins n).length=n := by simp [positivePins]
  rw [length] at dims
  have valid := raw_correct n
  refine ⟨valid,dims.1,dims.2,Nat.le_antisymm ?_ (helper_free_minimum _ valid positive).2.2⟩
  apply (ClauseCosts.width_le _ _).mpr
  intro row member
  rcases List.mem_cons.mp member with long|short
  · subst row
    simp [length]
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp short
    simp
    omega

end NPFormal.CircuitGateMinimum
