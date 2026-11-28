import ZeroWeights
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ZeroStats
open PartitionCore ZeroLayout

def originalValues : {n m : Nat} → Pattern n m → List Nat
  | _,_,.empty => []
  | _,_,.keep value _ tail => value::originalValues tail
  | _,_,.zero tail => 0::originalValues tail

def sourceMax : {n m : Nat} → Pattern n m → Nat
  | _,_,.empty => 0
  | _,_,.keep value _ tail => max value (sourceMax tail)
  | _,_,.zero tail => sourceMax tail

def tagLargest : {n m : Nat} → Pattern n m → Nat → Nat
  | _,_,.empty,_ => 0
  | _,_,.keep _ _ tail,base => tagLargest tail base
  | _,_,.zero tail,base => max base (tagLargest tail (2*base))

theorem original_values {n m : Nat} (p : Pattern n m) :
    (List.finRange n).map (source p)=originalValues p := by
  induction p with
  | empty => rfl
  | keep value positive tail ih =>
    simp only [source,originalValues,List.finRange_succ,List.map_cons,List.map_map,
      Function.comp_def,Fin.cases_zero,Fin.cases_succ]
    rw [ih]
  | zero tail ih =>
    simp only [source,originalValues,List.finRange_succ,List.map_cons,List.map_map,
      Function.comp_def,Fin.cases_zero,Fin.cases_succ]
    rw [ih]

theorem zero_count {n m : Nat} (p : Pattern n m) : zeros p=(originalValues p).count 0 := by
  induction p with
  | empty => rfl
  | keep value positive tail ih => simp [originalValues,zeros,ih,Nat.ne_of_gt positive]
  | zero tail ih => simp [originalValues,zeros,ih]

theorem maximum_source {n m : Nat} (p : Pattern n m) :
    UnsignedFields.maximum ((List.finRange n).map (source p))=sourceMax p := by
  rw [original_values]
  induction p with
  | empty => rfl
  | keep value positive tail ih => simpa only [originalValues,sourceMax,UnsignedFields.maximum] using congrArg (max value) ih
  | zero tail ih => simpa only [originalValues,sourceMax,UnsignedFields.maximum,Nat.zero_max] using ih

theorem maximum_expanded {n m : Nat} (p : Pattern n m) (base : Nat) :
    UnsignedFields.maximum ((List.finRange m).map (expanded p base))=max (sourceMax p) (tagLargest p base) := by
  induction p generalizing base with
  | empty => rfl
  | keep value positive tail ih =>
    simp only [expanded,List.finRange_succ,List.map_cons,List.map_map,Function.comp_def,
      Fin.cases_zero,Fin.cases_succ,UnsignedFields.maximum,sourceMax,tagLargest]
    rw [ih,Nat.max_assoc]
  | zero tail ih =>
    simp only [expanded,List.finRange_succ,List.map_cons,List.map_map,Function.comp_def,
      Fin.cases_zero,Fin.cases_succ,UnsignedFields.maximum,sourceMax,tagLargest]
    rw [ih]
    omega

theorem tag_largest_formula {n m : Nat} (p : Pattern n m) (base : Nat) :
    tagLargest p base=if zeros p=0 then 0 else base*2^(zeros p-1) := by
  induction p generalizing base with
  | empty => rfl
  | keep value positive tail ih => exact ih base
  | zero tail ih =>
    change max base (tagLargest tail (2*base))=if zeros tail+1=0 then 0 else base*2^(zeros tail+1-1)
    rw [ih]
    by_cases none : zeros tail=0
    · simp [none]
    · have exponent : (zeros tail-1)+1=zeros tail := by omega
      have product : (2*base)*2^(zeros tail-1)=base*2^(zeros tail) := by
        calc
          (2*base)*2^(zeros tail-1)=base*(2^(zeros tail-1)*2) := by
            simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          _=base*2^(zeros tail) := by
            rw [← Nat.pow_succ]
            change base*2^((zeros tail-1)+1)=_
            rw [exponent]
      have lower : base≤base*2^(zeros tail) := by
        have scaled := Nat.mul_le_mul_left base (Nat.succ_le_of_lt (Nat.two_pow_pos (zeros tail)))
        simpa only [Nat.mul_one] using scaled
      simp only [none,ite_false,Nat.add_sub_cancel,Nat.succ_ne_zero,product,Nat.max_eq_right lower]

end NPFormal.ZeroStats
