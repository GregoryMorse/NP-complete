import AxisSemantics
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

/-! Clause-by-clause refinement of the retained OR axis emitter. Gate rows are
emitted first, followed by exclusion rows and the final acceptance row. -/
namespace NPFormal.AxisRows
open GadgetSubstitution

def gate {V : Type} (seen selected next : V) : Formula V :=
  [[⟨seen,true⟩,⟨selected,true⟩,⟨next,false⟩],
   [⟨seen,false⟩,⟨next,true⟩],[⟨selected,false⟩,⟨next,true⟩]]

def exclusion {V : Type} (seen selected : V) : List (Signed V) :=
  [⟨seen,false⟩,⟨selected,false⟩]

def gates {V : Type} (seen : V) : List (V × V) → Formula V
  | [] => []
  | (selected,next)::tail => gate seen selected next ++ gates next tail

def remaining {V : Type} (seen last : V) : List (V × V) → Formula V
  | [] => [exclusion seen last,[⟨seen,true⟩,⟨last,true⟩]]
  | (selected,next)::tail => exclusion seen selected :: remaining next last tail

def rows {V : Type} (first last : V) (middle : List (V × V)) : Formula V :=
  gates first middle ++ remaining first last middle

def values {V : Type} (a : V → Bool) (middle : List (V × V)) : List (Bool × Bool) :=
  middle.map fun entry => (a entry.1,a entry.2)

theorem evaluate_append {V : Type} (xs ys : Formula V) (a : V → Bool) :
    evaluate .cnf (xs++ys) a=(evaluate .cnf xs a && evaluate .cnf ys a) := by
  simp only [evaluate,List.all_append]

theorem evaluate_gate {V : Type} (seen selected next : V) (a : V → Bool) :
    evaluate .cnf (gate seen selected next) a =
      ((a seen || a selected || !(a next)) && (!(a seen) || a next) &&
        (!(a selected) || a next)) := by
  simp [evaluate,gate,rowTruth,Signed.eval,Bool.and_assoc,Bool.or_assoc]

theorem evaluate_exclusion {V : Type} (seen selected : V) (a : V → Bool) :
    evaluate .cnf [exclusion seen selected] a = (!(a seen) || !(a selected)) := by
  simp [evaluate,exclusion,rowTruth,Signed.eval]

theorem evaluate_rows {V : Type} (first last : V) (middle : List (V × V)) (a : V → Bool) :
    evaluate .cnf (rows first last middle) a=AxisSemantics.accept (a first) (a last) (values a middle) := by
  induction middle generalizing first with
  | nil =>
    simp [rows,gates,remaining,exclusion,values,evaluate,rowTruth,Signed.eval,
      AxisSemantics.accept,AxisSemantics.finish,Bool.and_comm]
  | cons entry tail ih =>
    obtain ⟨selected,next⟩ := entry
    change evaluate .cnf ((gate first selected next ++ gates next tail) ++
        ([exclusion first selected] ++ remaining next last tail)) a =
      (AxisSemantics.step (a first) (a selected) (a next) &&
        AxisSemantics.accept (a next) (a last) (values a tail))
    rw [←ih next]
    simp only [rows,evaluate_append,evaluate_gate,evaluate_exclusion,AxisSemantics.step]
    ac_rfl

theorem clause_count {V : Type} (first last : V) (middle : List (V × V)) :
    (rows first last middle).length=4*middle.length+2 := by
  induction middle generalizing first with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨selected,next⟩ := entry
    have size := ih next
    simp only [rows,gates,remaining,gate,List.length_append,List.length_cons,List.length_nil] at size ⊢
    omega

theorem literal_count {V : Type} (first last : V) (middle : List (V × V)) :
    ClauseCosts.cost id (rows first last middle)=9*middle.length+4 := by
  induction middle generalizing first with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨selected,next⟩ := entry
    have size := ih next
    change ClauseCosts.cost id ((gate first selected next ++ gates next tail) ++
      ([exclusion first selected] ++ remaining next last tail))=9*(List.length (⟨selected,next⟩::tail))+4
    simp only [rows,ClauseCosts.append,List.length_cons] at size ⊢
    have gateCost : ClauseCosts.cost id (gate first selected next)=7 := rfl
    have exclusionCost : ClauseCosts.cost id [exclusion first selected]=2 := rfl
    omega

theorem width_bound {V : Type} (first last : V) (middle : List (V × V)) :
    ClauseCosts.width (rows first last middle)≤3 := by
  induction middle generalizing first with
  | nil => simp [rows,gates,remaining,exclusion,ClauseCosts.width]
  | cons entry tail ih =>
    obtain ⟨selected,next⟩ := entry
    have tailWidth := ih next
    change ClauseCosts.width ((gate first selected next ++ gates next tail) ++
      ([exclusion first selected] ++ remaining next last tail))≤3
    simp only [rows,ClauseCosts.width_append,Nat.max_le] at tailWidth ⊢
    exact ⟨⟨by simp [gate,ClauseCosts.width],tailWidth.1⟩,
      ⟨by simp [exclusion,ClauseCosts.width],tailWidth.2⟩⟩

abbrev Variable (m : Nat) := Sum (Fin (m+2)) (Fin m)

def start {m : Nat} : Variable m := .inl 0

def last {m : Nat} : Variable m := .inl (Fin.last (m+1))

def prefixVariable {m : Nat} (i : Fin (m+1)) : Variable m :=
  Fin.cases (.inl 0) Sum.inr i

def middle {m : Nat} : List (Variable m × Variable m) :=
  List.ofFn fun i : Fin m => (.inl i.succ.castSucc,.inr i)

def allocated (m : Nat) : Formula (Variable m) := rows start last middle

theorem allocated_cost (m : Nat) :
    (allocated m).length=4*m+2 ∧ ClauseCosts.cost id (allocated m)=9*m+4 ∧
      ClauseCosts.width (allocated m)≤3 := by
  refine ⟨?_,?_,width_bound _ _ _⟩
  · simp [allocated,clause_count,middle]
  · simp [allocated,literal_count,middle]

theorem accepted {m : Nat} (a : Variable m → Bool) :
    evaluate .cnf (allocated m) a=true ↔
      AxisSemantics.prefixes (a start) (values a middle) ∧
        AxisSemantics.bit (a start)+AxisSemantics.choices (values a middle)+
          AxisSemantics.bit (a last)=1 := by
  rw [allocated,evaluate_rows,AxisSemantics.trace_valid]

end NPFormal.AxisRows
