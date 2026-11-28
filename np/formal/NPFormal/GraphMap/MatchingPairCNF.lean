import NPFormal.ClauseCosts
import NPFormal.BitCodes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MatchingPairCNF
open GadgetSubstitution

abbrev Port := Bool × Fin 4

def word (a b : Fin 4) (slot : Port) : Bool :=
  slot.2 == (if slot.1 then b else a)

def clause (a b : Fin 4) (row : List (Signed Port)) : Bool :=
  row.any (fun l => l.eval (word a b))

def Realizes (rows : Formula Port) : Prop :=
  ∀ a b,rows.all (clause a b)=true ↔ a=b

def emitted : Formula Port :=
  (List.finRange 4).map (fun i => [⟨(false,i),false⟩,⟨(true,i),true⟩])

theorem emitted_correct : Realizes emitted := by unfold Realizes; decide

theorem emitted_size :
    (emitted.length,(emitted.map List.length).sum,ClauseCosts.width emitted)=(4,8,2) := rfl

def leftFalse (a : Fin 4) (row : List (Signed Port)) : Bool :=
  row.all (fun l => l.var.1 || !l.eval (word a a))

def rightFalse (b : Fin 4) (row : List (Signed Port)) : Bool :=
  row.all (fun l => !l.var.1 || !l.eval (word b b))

theorem false_iff (a b : Fin 4) (row : List (Signed Port)) :
    clause a b row=false ↔ leftFalse a row=true ∧ rightFalse b row=true := by
  induction row with
  | nil => simp [clause,leftFalse,rightFalse]
  | cons l row ih =>
    rcases l with ⟨⟨side,index⟩,sign⟩
    cases side
    · let value := (⟨(false,index),sign⟩ : Signed Port).eval (word a a)
      change (value || clause a b row)=false ↔
        (!value && leftFalse a row)=true ∧ rightFalse b row=true
      simp only [Bool.or_eq_false_iff,ih,Bool.and_eq_true,Bool.not_eq_true',and_assoc]
    · let value := (⟨(true,index),sign⟩ : Signed Port).eval (word b b)
      change (value || clause a b row)=false ↔
        leftFalse a row=true ∧ (!value && rightFalse b row)=true
      simp only [Bool.or_eq_false_iff,ih,Bool.and_eq_true,Bool.not_eq_true',and_left_comm]

theorem separates (rows : Formula Port) (ok : Realizes rows) (a b : Fin 4) (different : a≠b) :
    ∃ i : Fin rows.length,leftFalse a (rows.get i)=true ∧ leftFalse b (rows.get i)=false := by
  have rejected : rows.all (clause a b)≠true := fun yes => different ((ok a b).mp yes)
  have existsRow : ∃ r ∈ rows,clause a b r=false := by
    apply Classical.byContradiction
    intro none
    apply rejected
    apply List.all_eq_true.mpr
    intro r mem
    cases pass : clause a b r
    · exact (none ⟨r,mem,pass⟩).elim
    · rfl
  obtain ⟨r,mem,fail⟩ := existsRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  obtain ⟨first,last⟩ := (false_iff a b (rows.get i)).mp fail
  refine ⟨i,first,Bool.eq_false_iff.mpr ?_⟩
  intro both
  have bad := (false_iff b b (rows.get i)).mpr ⟨both,last⟩
  have accepted := List.all_eq_true.mp ((ok b b).mpr rfl) (rows.get i) (List.get_mem rows i)
  exact Bool.false_ne_true (bad.symm.trans accepted)

def chain (mask : Fin 8) : Fin 3 := ⟨([0,0,1,0,2,2,1,0] : List Nat).getD mask.val 0,by
  have verified : ∀ m : Fin 8,([0,0,1,0,2,2,1,0] : List Nat).getD m.val 0<3 := by decide
  exact verified mask⟩

def below (u v : Fin 8) : Bool :=
  (List.finRange 3).all (fun i => !((BitCodes.equivalence 3).decode u i) ||
    (BitCodes.equivalence 3).decode v i)

theorem chain_comparable (u v : Fin 8) (same : chain u=chain v) :
    below u v=true ∨ below v u=true := by
  have checked : ∀ x y : Fin 8,chain x=chain y → below x y=true ∨ below y x=true := by decide
  exact checked u v same

def signature (rows : Formula Port) (a : Fin 4) (i : Fin 3) : Bool :=
  if fits : i.val<rows.length then leftFalse a (rows.get ⟨i.val,fits⟩) else false

theorem signature_incomparable (rows : Formula Port) (ok : Realizes rows) (small : rows.length≤3)
    (a b : Fin 4) (neq : a≠b) :
    below ((BitCodes.equivalence 3).encode (signature rows a))
      ((BitCodes.equivalence 3).encode (signature rows b))≠true := by
  intro alleged
  obtain ⟨j,yes,no⟩ := separates rows ok a b neq
  let i : Fin 3 := ⟨j.val,Nat.lt_of_lt_of_le j.isLt small⟩
  unfold below at alleged
  rw [(BitCodes.equivalence 3).decode_encode,(BitCodes.equivalence 3).decode_encode] at alleged
  have contradiction := List.all_eq_true.mp alleged i (List.mem_finRange i)
  have fits : i.val<rows.length := j.isLt
  simp [signature,fits,show (⟨i.val,fits⟩ : Fin rows.length)=j from rfl,yes,no] at contradiction
  change leftFalse a (rows.get j)=false ∨ leftFalse b (rows.get j)=true at contradiction
  rcases contradiction with left|right
  · exact Bool.false_ne_true (left.symm.trans yes)
  · exact Bool.false_ne_true (no.symm.trans right)

theorem clauses_minimum (rows : Formula Port) (ok : Realizes rows) : 4≤rows.length := by
  apply Nat.le_of_not_gt
  intro small
  let color (a : Fin 4) : Fin 3 := chain ((BitCodes.equivalence 3).encode (signature rows a))
  have distinct (a b : Fin 4) (neq : a≠b) : color a≠color b := by
    intro same
    rcases chain_comparable _ _ same with first|second
    · exact signature_incomparable rows ok (by omega) a b neq first
    · exact signature_incomparable rows ok (by omega) b a (Ne.symm neq) second
  have unique : ((List.finRange 4).map color).Nodup :=
    (List.nodup_finRange 4).map color distinct
  have impossible := unique.length_le_of_subset (l₂:=List.finRange 3) (fun i _ => List.mem_finRange i)
  simp only [List.length_map,List.length_finRange] at impossible
  omega

theorem every_row_length (rows : Formula Port) (ok : Realizes rows) :
    ∀ row∈rows,2≤row.length := by
  intro row present
  have accepts (a : Fin 4) : clause a a row=true :=
    List.all_eq_true.mp ((ok a a).mpr rfl) _ present
  cases row with
  | nil => have bad := accepts ⟨0,by decide⟩; simp [clause] at bad
  | cons l rest =>
    cases rest with
    | cons b tail => simp
    | nil =>
      let i := l.var.2
      have diagonals (v : Fin 4) : word v v l.var=(i==v) := by
        simp [word,i]
      cases polarity : l.positive
      · have bad := accepts i
        simp [clause,Signed.eval,polarity,diagonals] at bad
      · let different : Fin 4 := if i=0 then 1 else 0
        have neq : i≠different := by
          by_cases zero : i=0 <;> simp [different,zero]
        have bad := accepts different
        simp [clause,Signed.eval,polarity,diagonals,neq] at bad

theorem minimum (rows : Formula Port) (ok : Realizes rows) :
    4≤rows.length ∧ 8≤(rows.map List.length).sum ∧ 2≤ClauseCosts.width rows := by
  have clauses := clauses_minimum rows ok
  have every := every_row_length rows ok
  have literals (rs : Formula Port) (bounds : ∀ row∈rs,2≤row.length) :
      2*rs.length≤(rs.map List.length).sum := by
    induction rs with
    | nil => simp
    | cons row rest ih =>
      have first := bounds row (by simp)
      have last := ih (fun r mem => bounds r (by simp [mem]))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
      omega
  refine ⟨clauses,by have := literals rows every; omega,?_⟩
  have nonempty : 0<rows.length := by omega
  let row := rows[0]'nonempty
  by_cases small : ClauseCosts.width rows≤1
  · have bound := (ClauseCosts.width_le rows 1).mp small row (List.getElem_mem _)
    have actual := every row (List.getElem_mem _)
    omega
  · omega

def renamed (e : WitnessEquiv (Fin 4) (Fin 4)) (port : Port) : Signed Port :=
  ⟨(port.1,if port.1 then e.encode port.2 else port.2),true⟩

theorem pullback_word (e : WitnessEquiv (Fin 4) (Fin 4)) (a b : Fin 4) :
    pullback (renamed e) (word a b)=word a (e.decode b) := by
  funext x
  rcases x with ⟨side,v⟩
  cases side
  · rfl
  · change (e.encode v==b)=(v==e.decode b)
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨(fun same => (e.decode_encode v).symm.trans (congrArg e.decode same)),
      fun same => (congrArg e.encode same).trans (e.encode_decode b)⟩

theorem relabel_eval (e : WitnessEquiv (Fin 4) (Fin 4)) (f : Formula Port) (a b : Fin 4) :
    (substitute (renamed e) f).all (clause a b) = f.all (clause a (e.decode b)) := by
  change ((substitute (renamed e) f).all (fun row => row.any (fun l => l.eval (word a b))))=
    (f.all (fun row => row.any (fun l => l.eval (word a (e.decode b)))))
  simpa only [evaluate,rowTruth,clause,List.any_map,Function.comp_def,id_eq] using
    (evaluate_substitute .cnf (renamed e) f (word a b)).trans
      (congrArg (evaluate .cnf f) (pullback_word e a b))

theorem relabel_attain (e : WitnessEquiv (Fin 4) (Fin 4)) :
    ∀ a b,(substitute (renamed e) emitted).all (clause a b)=true ↔ e.encode a=b := by
  intro a b
  rw [relabel_eval,emitted_correct]
  exact ⟨fun equal => (congrArg e.encode equal).trans (e.encode_decode b),fun equal => by
    rw [← equal,e.decode_encode]⟩

theorem relabel_minimum (e : WitnessEquiv (Fin 4) (Fin 4)) (f : Formula Port)
    (ok : ∀ a b,f.all (clause a b)=true ↔ e.encode a=b) :
    4≤f.length ∧ 8≤(f.map List.length).sum ∧ 2≤ClauseCosts.width f := by
  have same : Realizes (substitute (renamed e.symm) f) := by
    intro a b
    rw [relabel_eval]
    change f.all (clause a (e.encode b))=true ↔ a=b
    exact (ok a (e.encode b)).trans ⟨e.encode_injective,congrArg e.encode⟩
  have bound := minimum _ same
  rw [(substitution_sizes _ _).1,(substitution_sizes _ _).2,ClauseCosts.width_substitute] at bound
  exact bound

end NPFormal.MatchingPairCNF
