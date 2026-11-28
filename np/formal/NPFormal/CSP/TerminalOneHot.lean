import NPFormal.PrefixClauses
import NPFormal.PermutationMatrix
import NPFormal.FinitePairCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TerminalOneHot
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open PermutationMatrix (oneRows oneRows_semantics ExactlyOne)

def directRows {n : Nat} (entries : List (Signed (Fin n))) : Formula (Fin n) :=
  substitute entries.get (oneRows entries.length id)

def raw {n : Nat} (entries : List (Signed (Fin n))) : PrefixClauses.Result n :=
  ⟨n,.constrain (.pure (.nil n)) (directRows entries)⟩

def extend {n : Nat} (a b : Signed (Fin n)) : Script n (n+1) :=
  .block (.constrain (.pure (.nil n)) [[a.neg,b.neg]]) (BooleanCells.disj a b)

def compile {n : Nat} (entries : List (Signed (Fin n))) : PrefixClauses.Result n :=
  match entries with
  | a::b::c::d::tail =>
    let rest := compile (helper n 1 0::(c::d::tail).map (signedInput (h:=1)))
    ⟨rest.dimension,concat (extend a b) rest.script⟩
  | _ => raw entries
termination_by entries.length
decreasing_by simp

theorem count_as_indices (entries : List Bool) :
    entries.count true=((List.finRange entries.length).filter entries.get).length := by
  have listed : (List.finRange entries.length).map entries.get=entries := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  calc
    _ = ((List.finRange entries.length).map entries.get).count true := by rw [listed]
    _ = _ := by
      rw [List.count_eq_length_filter,List.filter_map,List.length_map]
      simp [Function.comp_def]
      rfl

theorem count_one (entries : List Bool) : entries.count true=1 ↔ ExactlyOne entries.get := by
  rw [count_as_indices]
  constructor
  · intro size
    obtain ⟨winner,form⟩ := List.length_eq_one_iff.mp size
    have wins : entries.get winner=true := by
      have present : winner ∈ (List.finRange entries.length).filter entries.get := by simp [form]
      exact (List.mem_filter.mp present).2
    refine ⟨⟨winner,wins⟩,?_⟩
    intro i j a b
    have selected (v : Fin entries.length) (pass : entries.get v=true) : v=winner := by
      have mem := List.mem_filter.mpr ⟨List.mem_finRange v,pass⟩
      rw [form] at mem
      exact List.mem_singleton.mp mem
    exact (selected i a).trans (selected j b).symm
  · rintro ⟨⟨winner,yes⟩,only⟩
    have mem : winner ∈ (List.finRange entries.length).filter entries.get :=
      List.mem_filter.mpr ⟨List.mem_finRange winner,yes⟩
    have unique : ((List.finRange entries.length).filter entries.get).Nodup :=
      (List.nodup_finRange _).filter _
    have up := unique.length_le_of_subset (l₂:=[winner]) (fun j h =>
      List.mem_singleton.mpr (only j winner (List.mem_filter.mp h).2 yes))
    have low := List.length_pos_of_mem mem
    simp only [List.length_singleton] at up
    omega

theorem raw_valid {n : Nat} (entries : List (Signed (Fin n))) (w : Fin n → Bool) :
    valid (raw entries).script w=decide ((entries.map (fun l => l.eval w)).count true=1) := by
  apply Bool.eq_iff_iff.mpr
  change evaluate .cnf (directRows entries) w=true ↔ _
  rw [decide_eq_true_eq,count_one,directRows,evaluate_substitute,oneRows_semantics]
  have size : (entries.map (fun l => l.eval w)).length=entries.length := List.length_map _
  have bits (i : Fin (entries.map (fun l => l.eval w)).length) :
      (entries.map (fun l => l.eval w)).get i=(entries.get (i.cast size)).eval w := by
    simp [List.get_eq_getElem]
  change ExactlyOne (fun i => (entries.get i).eval w) ↔ _
  constructor
  · rintro ⟨⟨win,yes⟩,only⟩
    refine ⟨⟨win.cast size.symm,?_⟩,?_⟩
    · simpa [bits] using yes
    · intro a b ha hb
      rw [bits] at ha hb
      apply Fin.ext
      exact congrArg (fun x : Fin entries.length => x.val) (only _ _ ha hb)
  · rintro ⟨⟨win,yes⟩,only⟩
    rw [bits] at yes
    refine ⟨⟨win.cast size,yes⟩,?_⟩
    intro a b ha hb
    have same := only (a.cast size.symm) (b.cast size.symm)
      (by simpa [bits] using ha) (by simpa [bits] using hb)
    apply Fin.ext
    exact congrArg (fun x : Fin (entries.map (fun l => l.eval w)).length => x.val) same

theorem merge (a b : Bool) (tail : List Bool) :
    (!(a && b) && decide (((a || b)::tail).count true=1))=
      decide ((a::b::tail).count true=1) := by
  cases a <;> cases b <;> simp [List.count_cons] <;> omega

theorem extend_valid {n : Nat} (a b : Signed (Fin n)) (w : Fin n → Bool) :
    valid (extend a b) w= !(a.eval w && b.eval w) := by
  change evaluate .cnf (substitute (lift n 1) [[a.neg,b.neg]])
    (FunctionalBlocks.extend (BooleanCells.disj a b) w)=_
  rw [evaluate_lift,read_extend]
  cases a with | mk i pa => cases b with | mk j pb =>
    cases pa <;> cases pb <;> simp [evaluate,rowTruth,Signed.neg,Signed.eval,Bool.not_and]

theorem compile_valid {n : Nat} (entries : List (Signed (Fin n))) (w : Fin n → Bool) :
    valid (compile entries).script w=decide ((entries.map (fun l => l.eval w)).count true=1) := by
  match entries with
  | [] => rw [compile]; exact raw_valid _ _; simp
  | [a] => rw [compile]; exact raw_valid _ _; simp
  | [a,b] => rw [compile]; exact raw_valid _ _; simp
  | [a,b,c] => rw [compile]; exact raw_valid _ _; simp
  | a::b::c::d::tail =>
    let rest := helper n 1 0::(c::d::tail).map (signedInput (h:=1))
    have step := compile_valid rest (Program.eval (program (extend a b)) w)
    rw [compile]
    change valid (concat (extend a b) (compile rest).script) w=_
    rw [concat_valid,extend_valid,step]
    simp only [rest,List.map_cons,List.map_map,Function.comp_def,extend,program,Program.eval,
      helper_extend,signedInput_extend,BooleanCells.disj,BooleanCells.values]
    exact merge _ _ _
termination_by entries.length
decreasing_by simp_all [rest]

theorem raw_lengths {n : Nat} (entries : List (Signed (Fin n))) :
    (rows (raw entries).script).map List.length =
      entries.length::List.replicate (entries.length*(entries.length-1)/2) 2 := by
  simp [raw,rows,Program.rows,directRows,substitute,List.map_map,Function.comp_def,
    oneRows,FinitePairCounts.pairs_length,List.map_const']

theorem extend_lengths {n : Nat} (a b : Signed (Fin n)) :
    (rows (extend a b)).map List.length=[2,3,2,2] := by
  simp [extend,rows,Program.rows,frame,substitute,BooleanCells.disj,BooleanCells.orRows]

theorem raw_width {n : Nat} (entries : List (Signed (Fin n))) :
    ClauseCosts.width (rows (raw entries).script)=entries.length := by
  simp only [ClauseCosts.width,raw_lengths,List.foldr_cons]
  apply Nat.max_eq_left
  by_cases enough : 2≤entries.length
  · have top (k : Nat) : (List.replicate k 2).foldr Nat.max 0≤2 := by
      induction k with
      | zero => decide
      | succ k ih => rw [List.replicate_succ,List.foldr_cons]; exact Nat.max_le.mpr ⟨Nat.le_refl _,ih⟩
    exact Nat.le_trans (top _) enough
  · have zero : entries.length*(entries.length-1)/2=0 := by
      have : entries.length=0 ∨ entries.length=1 := by omega
      rcases this with h|h <;> simp [h]
    simp [zero]

theorem compile_shape {n : Nat} (entries : List (Signed (Fin n))) :
    let d := entries.length
    let r := compile entries
    r.dimension=n+(d-3) ∧
      (rows r.script).length=(if d≤3 then 1+d*(d-1)/2 else 4*d-8) ∧
      ((rows r.script).map List.length).sum=(if d≤3 then d+2*(d*(d-1)/2) else 9*d-18) ∧
      ClauseCosts.width (rows r.script)=min 3 d := by
  have terminal (ls : List (Signed (Fin n))) (short : ls.length≤3) :
      let r := raw ls
      r.dimension=n+(ls.length-3) ∧ (rows r.script).length=1+ls.length*(ls.length-1)/2 ∧
        ((rows r.script).map List.length).sum=ls.length+2*(ls.length*(ls.length-1)/2) ∧
        ClauseCosts.width (rows r.script)=min 3 ls.length := by
    have len := congrArg List.length (raw_lengths ls)
    simp only [List.length_map,List.length_cons,List.length_replicate] at len
    simp only [len,raw_width,raw_lengths,List.sum_cons,List.sum_replicate_nat,Nat.min_eq_right short]
    refine ⟨?_,by omega,?_,True.intro⟩
    · simp [raw,Nat.sub_eq_zero_of_le short]
    · rw [Nat.mul_comm]
  match entries with
  | [] => rw [compile]; simpa using terminal [] (by simp); simp
  | [a] => rw [compile]; simpa using terminal [a] (by simp); simp
  | [a,b] => rw [compile]; simpa using terminal [a,b] (by simp); simp
  | [a,b,c] => rw [compile]; simpa using terminal [a,b,c] (by simp); simp
  | a::b::c::d::tail =>
    let rest := helper n 1 0::(c::d::tail).map (signedInput (h:=1))
    have child := compile_shape rest
    have length : rest.length=tail.length+3 := by simp [rest]
    have firstCount := congrArg List.length (extend_lengths a b)
    simp only [List.length_map] at firstCount
    have firstOccurrences := congrArg List.sum (extend_lengths a b)
    change (rows (extend a b)).length=4 at firstCount
    change ((rows (extend a b)).map List.length).sum=9 at firstOccurrences
    have firstWidth : ClauseCosts.width (rows (extend a b))=3 := by
      rw [ClauseCosts.width,extend_lengths]
      rfl
    rw [compile]
    change (compile rest).dimension=_ ∧ (rows (concat (extend a b) (compile rest).script)).length=_ ∧
      ((rows (concat (extend a b) (compile rest).script)).map List.length).sum=_ ∧
      ClauseCosts.width (rows (concat (extend a b) (compile rest).script))=_
    dsimp only at child
    have subLarge : 3≤rest.length := by omega
    have width : 3≤(a::b::c::d::tail).length := by simp only [List.length_cons]; omega
    have whole : ¬tail.length+1+1+1+1≤3 := by omega
    refine ⟨?_,?_,?_,?_⟩
    · rw [child.1,length]
      simp only [List.length_cons]
      omega
    · rw [(concat_parameters (extend a b) (compile rest).script).1,firstCount,child.2.1,length]
      simp only [List.length_cons,whole,ite_false]
      by_cases empty : tail.length=0
      · simp [empty]
      · have no : ¬tail.length+3≤3 := by omega
        simp only [no,ite_false]
        omega
    · rw [(concat_parameters (extend a b) (compile rest).script).2,firstOccurrences,child.2.2.1,length]
      simp only [List.length_cons,whole,ite_false]
      by_cases empty : tail.length=0
      · simp [empty]
      · have no : ¬tail.length+3≤3 := by omega
        simp only [no,ite_false]
        omega
    · rw [concat_width,firstWidth,child.2.2.2,Nat.min_eq_left subLarge,Nat.min_eq_left width]
      rfl
termination_by entries.length
decreasing_by simp_all [rest]

end NPFormal.TerminalOneHot
