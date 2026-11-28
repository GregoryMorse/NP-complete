import NPFormal.PermutationMatrix
import NPFormal.PrivateLayout
set_option linter.unusedSimpArgs false

namespace NPFormal.FinitePairCounts
open PermutationMatrix

theorem sum_add (n : Nat) (f g : Fin n → Nat) :
    PrivateBlocks.sum n (fun i => f i+g i)=PrivateBlocks.sum n f+PrivateBlocks.sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [PrivateBlocks.sum,ih]; omega

def above (n : Nat) (i : Fin n) : Nat := ((List.finRange n).filter (fun j => i.val<j.val)).length

theorem above_castSucc (n : Nat) (i : Fin n) : above (n+1) i.castSucc=above n i+1 := by
  simp [above,List.finRange_succ_last,List.filter_map,Function.comp_def,i.isLt]

theorem above_last (n : Nat) : above (n+1) (Fin.last n)=0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro i _
  simp only [Fin.val_last,Bool.eq_false_iff,decide_eq_true_eq]
  have := i.isLt
  omega

theorem pairs_sum (n : Nat) : (pairs n).length=PrivateBlocks.sum n (above n) := by
  simp only [pairs,List.length_flatMap,List.length_map]
  exact PrivateLayout.finRange_sum n _

theorem pairs_succ (n : Nat) : (pairs (n+1)).length=(pairs n).length+n := by
  rw [pairs_sum,PrivateBlocks.sum,above_last]
  have cast : (fun i : Fin n => above (n+1) i.castSucc)=(fun i => above n i+1) :=
    funext (above_castSucc n)
  rw [cast,sum_add,PrivateBlocks.sum_constant,← pairs_sum]
  omega

theorem pairs_double (n : Nat) : 2*(pairs n).length=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs_succ,Nat.mul_add,ih]
    cases n with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one,Nat.mul_succ,Nat.succ_mul,Nat.mul_add]; omega

theorem pairs_length (n : Nat) : (pairs n).length=n*(n-1)/2 := by
  have h := pairs_double n
  omega

theorem positive_length (n : Nat) : ((List.finRange n).filter (fun i => 0<i.val)).length=n-1 := by
  cases n with
  | zero => rfl
  | succ n =>
    have unchanged : ((List.finRange n).filter (fun _ => true))=List.finRange n :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    simp [List.finRange_succ,List.filter_map,Function.comp_def,unchanged]

def between (n : Nat) (i : Fin n) : Nat :=
  ((List.finRange n).filter (fun j => 0<j.val && j.val<i.val)).length

theorem between_castSucc (n : Nat) (i : Fin n) : between (n+1) i.castSucc=between n i := by
  have no : ¬n<i.val := by have := i.isLt; omega
  simp [between,List.finRange_succ_last,List.filter_map,Function.comp_def,no]

theorem between_last (n : Nat) : between (n+1) (Fin.last n)=n-1 := by
  have all : ∀ i : Fin n, (0<i.val && i.val<n)=(decide (0<i.val)) := by
    intro i
    simp [i.isLt]
  simp only [between,List.finRange_succ_last,List.filter_append,List.filter_map,Function.comp_def,
    Fin.val_castSucc,Fin.val_last,List.filter_cons,List.filter_nil,Nat.lt_irrefl,
    decide_false,Bool.and_false,Bool.false_eq_true,ite_false,List.append_nil]
  have same : (fun i : Fin n => 0<i.val && i.val<n)=(fun i => decide (0<i.val)) := funext all
  rw [same,List.length_map,positive_length]

theorem filter_ne_length (n : Nat) (u : Fin n) :
    ((List.finRange n).filter (fun v => u != v)).length=n-1 := by
  have partition := List.length_eq_countP_add_countP (fun v : Fin n => v==u) (l:=List.finRange n)
  have one : ((List.finRange n).filter (fun v => v==u)).length=1 := by
    rw [List.filter_beq,(List.nodup_finRange n).count_of_mem (List.mem_finRange u)]
    rfl
  simp only [List.countP_eq_length_filter,List.length_finRange] at partition
  rw [one] at partition
  have same : (fun v : Fin n => decide (¬(v==u)=true))=(fun v => u != v) := by
    funext v
    by_cases eq : u=v
    · subst v; simp
    · simp [eq,Ne.symm eq]
  rw [same] at partition
  omega

end NPFormal.FinitePairCounts
