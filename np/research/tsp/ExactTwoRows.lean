import NPFormal.ClausePrograms
import NPFormal.FiniteRegions
import NPFormal.Numeric.SmallOnes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactTwoRows
open GadgetSubstitution GuardedPrograms
open FiniteRegions (card)

def omissions {A : Type} : List A → List (List A)
  | [] => []
  | a::rest => rest :: (omissions rest).map (List.cons a)

/-- Lexicographic combinations of positions, with repetitions of values preserved. -/
def combinations {A : Type} : Nat → List A → List (List A)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,a::rest => ((combinations k rest).map (List.cons a))++combinations (k+1) rest

theorem some_selected {A : Type} (p : A → Bool) (xs : List A) :
    xs.any p=true ↔ 0<card xs p := by
  constructor
  · intro nonempty
    obtain ⟨x,member,hit⟩ := List.any_eq_true.mp nonempty
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨member,hit⟩)
  · intro nonempty
    obtain ⟨x,xs',same⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos nonempty)
    have member : x∈xs.filter p := same.symm ▸ List.mem_cons_self ..
    exact List.any_eq_true.mpr ⟨x,(List.mem_filter.mp member).1,(List.mem_filter.mp member).2⟩

theorem every_omission {A : Type} (p : A → Bool) (xs : List A) (nonempty : xs≠[]) :
    (omissions xs).all (fun row => row.any p)=true ↔ 2≤card xs p := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    simp only [omissions,List.all_cons,List.all_map,Function.comp_def,List.any_cons,Bool.and_eq_true]
    rw [some_selected p rest]
    cases head : p a
    · have unchanged : card (a::rest) p=card rest p := by simp [card,head]
      rw [unchanged]
      simp only [Bool.false_or]
      cases rest with
      | nil => simp [card]
      | cons b tail =>
        rw [ih (by simp)]
        omega
    · have added : card (a::rest) p=card rest p+1 := by simp [card,head]
      rw [added]
      simp only [Bool.true_or,List.all_eq_true,and_true,implies_true]
      omega

theorem some_combination {A : Type} (p : A → Bool) (xs : List A) (k : Nat) :
    (combinations k xs).any (fun row => row.all p)=true ↔ k≤card xs p := by
  induction xs generalizing k with
  | nil => cases k <;> simp [combinations,card]
  | cons a rest ih =>
    cases k with
    | zero => simp [combinations]
    | succ k =>
      simp only [combinations,List.any_append,List.any_map,Function.comp_def,List.all_cons]
      cases head : p a
      · have unchanged : card (a::rest) p=card rest p := by simp [card,head]
        simp [head,unchanged,ih,List.any_eq_true]
      · have added : card (a::rest) p=card rest p+1 := by simp [card,head]
        simp only [head,Bool.true_and,Bool.or_eq_true,ih,added]
        omega

def raw {n : Nat} (args : List (Signed (Fin n))) : Formula (Fin n) :=
  if args.length<2 then [[]] else omissions args ++ (combinations 3 args).map (List.map Signed.neg)

theorem raw_valid {n : Nat} (args : List (Signed (Fin n))) (w : Fin n → Bool) :
    evaluate .cnf (raw args) w=true ↔ card args (fun l => l.eval w)=2 := by
  let active := fun l : Signed (Fin n) => l.eval w
  by_cases small : args.length<2
  · rw [raw,ite_eq_left small]
    have bound := List.length_filter_le active args
    change card args active≤args.length at bound
    simp [evaluate,rowTruth,show card args active≠2 by omega,active]
  · have nonempty : args≠[] := by intro nil; simp [nil] at small
    rw [raw,ite_eq_right small,evaluate_append]
    simp only [Bool.and_eq_true,evaluate,rowTruth,List.any_map,Function.comp_def,id_eq]
    change ((omissions args).all (fun row => row.any active)=true ∧ _) ↔ card args active=2
    rw [every_omission active args nonempty]
    have neg_row (row : List (Signed (Fin n))) :
        (row.map Signed.neg).any (fun l => l.eval w)= !(row.all active) := by
      induction row with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.map_cons,List.any_cons,List.all_cons,eval_neg,ih,Bool.not_and]
        rfl
    simp only [List.all_map,Function.comp_def,neg_row,← List.not_any_eq_all_not,Bool.not_eq_true]
    have limit : (!(combinations 3 args).any (fun row => row.all active))=true ↔ ¬3≤card args active := by
      rw [← some_combination active args 3]
      cases (combinations 3 args).any (fun row => row.all active) <;> simp
    rw [limit]
    omega

def compile {n : Nat} (narrow : Bool) (args : List (Signed (Fin n))) : PrefixClauses.Result n :=
  ClausePrograms.compile narrow (raw args)

theorem valid {n : Nat} (narrow : Bool) (args : List (Signed (Fin n))) (w : Fin n → Bool) :
    GuardedPrograms.valid (compile narrow args).script w=true ↔ card args (fun l => l.eval w)=2 := by
  rw [compile,ClausePrograms.compile_valid,raw_valid]

theorem omissions_count {A : Type} (xs : List A) : (omissions xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp [omissions,ih]

theorem omission_width {A : Type} (xs : List A) (ys : List A) (member : ys∈omissions xs) :
    ys.length=xs.length-1 := by
  induction xs generalizing ys with
  | nil => cases member
  | cons a rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · obtain ⟨suffix,inTail,rfl⟩ := List.mem_map.mp later
      have h := ih suffix inTail
      have positive : 0<rest.length := by
        rw [← omissions_count rest]
        exact List.length_pos_of_mem inTail
      simp only [List.length_cons]
      omega

theorem combinations_count {A : Type} (xs : List A) (k : Nat) :
    (combinations k xs).length=SmallOnes.binomial xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k => simp [combinations,SmallOnes.binomial,ih,Nat.add_comm]

theorem combination_width {A : Type} (xs : List A) (k : Nat) (ys : List A)
    (member : ys∈combinations k xs) : ys.length=k := by
  induction xs generalizing k ys with
  | nil =>
    cases k with
    | zero => simp [combinations] at member; simp [member]
    | succ _ => cases member
  | cons a rest ih =>
    cases k with
    | zero => simp [combinations] at member; simp [member]
    | succ k =>
      rcases List.mem_append.mp member with earlier | later
      · obtain ⟨suffix,inTail,rfl⟩ := List.mem_map.mp earlier
        simp [ih k suffix inTail]
      · exact ih (k+1) ys later

theorem raw_parameters {n : Nat} (args : List (Signed (Fin n))) (large : 2≤args.length) :
    (raw args).length=args.length+SmallOnes.binomial args.length 3 ∧
    ((raw args).map List.length).sum=args.length*(args.length-1)+3*SmallOnes.binomial args.length 3 := by
  rw [raw,ite_eq_right (Nat.not_lt.mpr large)]
  refine ⟨by simp [omissions_count,combinations_count],?_⟩
  rw [List.map_append,List.sum_append]
  have omitted : FiniteRegions.mass (omissions args) List.length=
      (args.length-1)*args.length := by
    have same := List.map_congr_left (f:=List.length) (g:=fun _ => args.length-1) (omission_width args)
    unfold FiniteRegions.mass
    rw [same,← FiniteRegions.mass,FiniteRegions.mass_const,omissions_count]
  have triples : (((combinations 3 args).map (List.map Signed.neg)).map List.length).sum=
      3*SmallOnes.binomial args.length 3 := by
    rw [List.map_map]
    have same := List.map_congr_left (l:=(combinations 3 args))
      (f:=List.length ∘ List.map Signed.neg) (g:=fun _ => 3) (fun row mem =>
        (List.length_map _).trans (combination_width args 3 row mem))
    rw [same,← FiniteRegions.mass,FiniteRegions.mass_const,combinations_count]
  change FiniteRegions.mass (omissions args) List.length + _ = _
  rw [omitted,triples,Nat.mul_comm (args.length-1)]

end NPFormal.ExactTwoRows
