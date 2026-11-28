import NPFormal.BitCodes
import NPFormal.ClauseCosts
import NPFormal.GuardedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.UnsignedBoundClauses
open GadgetSubstitution

def borrow {n : Nat} (i : Fin n) : Signed (Fin (n+1)) := ⟨i.castSucc,true⟩

def high {n : Nat} : Signed (Fin (n+1)) := ⟨Fin.last n,false⟩

def rows : (n : Nat) → (Fin n → Bool) → Formula (Fin n)
  | 0,_ => []
  | n+1,digits =>
    let low := substitute borrow (rows n (fun i => digits i.castSucc))
    if digits (Fin.last n) then low.map (fun row => row ++ [high])
    else low ++ [[high]]

theorem augment_semantics {V : Type} (rows : Formula V) (literal : Signed V) (w : V → Bool) :
    evaluate .cnf (rows.map (fun row => row++[literal])) w=
      (evaluate .cnf rows w || literal.eval w) := by
  cases b : literal.eval w <;>
    simp [evaluate,List.all_map,Function.comp_def,List.map_append,rowTruth,List.any_append,b]

theorem retained_semantics {n : Nat} (rows : Formula (Fin n)) (w : Fin (n+1) → Bool) :
    evaluate .cnf (substitute borrow rows) w=
      evaluate .cnf rows (fun i => w i.castSucc) := by
  rw [evaluate_substitute]
  rfl

theorem valid (n : Nat) (digits w : Fin n → Bool) :
    evaluate .cnf (rows n digits) w=true ↔ BitCodes.encode n w≤BitCodes.encode n digits := by
  induction n with
  | zero => simp [rows,evaluate,BitCodes.encode]
  | succ n ih =>
    let lowDigits : Fin n → Bool := fun i => digits i.castSucc
    let lowWord : Fin n → Bool := fun i => w i.castSucc
    have same := ih lowDigits lowWord
    have wordFits := BitCodes.encode_lt n lowWord
    have digitFits := BitCodes.encode_lt n lowDigits
    have evalHigh : (high : Signed (Fin (n+1))).eval w= !w (Fin.last n) := rfl
    have unit : evaluate .cnf [[high]] w= !w (Fin.last n) := by
      simp [evaluate,rowTruth,evalHigh]
    change evaluate .cnf
      (if digits (Fin.last n) then (substitute borrow (rows n lowDigits)).map (fun row => row++[high])
       else substitute borrow (rows n lowDigits) ++ [[high]]) w=true ↔
      BitCodes.encode n lowWord+(if w (Fin.last n) then 2^n else 0)≤
        BitCodes.encode n lowDigits+(if digits (Fin.last n) then 2^n else 0)
    cases d : digits (Fin.last n) <;> cases x : w (Fin.last n)
    · simpa only [d,x,Bool.false_eq_true,ite_false,GuardedPrograms.evaluate_append,retained_semantics,
        unit,Bool.not_false,Bool.and_true,Nat.add_zero] using same
    · simp only [d,x,Bool.false_eq_true,ite_false,ite_true,GuardedPrograms.evaluate_append,retained_semantics,
        unit,Bool.not_true,Bool.and_false,Nat.add_zero,false_iff]
      omega
    · simp only [d,x,ite_true,Bool.false_eq_true,ite_false,augment_semantics,evalHigh,
        Bool.not_false,Bool.or_true,Nat.add_zero,true_iff]
      omega
    · simp only [d,x,ite_true,augment_semantics,retained_semantics,evalHigh,Bool.not_true,Bool.or_false,
        Nat.add_le_add_iff_right]
      exact same

def bounded (n b : Nat) : Formula (Fin n) := rows n (TemplateBridge.world n b)

theorem bounded_valid (n b : Nat) (fits : b<2^n) (w : Fin n → Bool) :
    evaluate .cnf (bounded n b) w=true ↔ BitCodes.encode n w≤b := by
  rw [bounded,valid,BitCodes.encode_world _ _ fits]

def lengths : (n : Nat) → (Fin n → Bool) → List Nat
  | 0,_ => []
  | n+1,digits =>
    let low := lengths n (fun i => digits i.castSucc)
    if digits (Fin.last n) then low.map (·+1) else low++[1]

theorem row_lengths (n : Nat) (digits : Fin n → Bool) :
    (rows n digits).map List.length=lengths n digits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rows,lengths]
    let low := rows n (fun i => digits i.castSucc)
    have raw : (substitute borrow low).map List.length=low.map List.length :=
      (substitution_sizes borrow low).2
    have aug : ((substitute borrow low).map (fun row => row++[high])).map List.length =
        ((substitute borrow low).map List.length).map (·+1) := by
      simp [List.map_map,Function.comp_def]
    cases t : digits (Fin.last n) <;>
      simp only [t,Bool.false_eq_true,ite_false,ite_true,List.map_append,raw,aug,low,ih] <;> rfl

end NPFormal.UnsignedBoundClauses
