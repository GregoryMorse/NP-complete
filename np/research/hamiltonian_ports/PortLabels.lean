import PortTraversal
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortLabels

def rowLength (occurrences : Nat) : Nat := 3*occurrences+2

def rowLengths (widths : List Nat) : Nat := (widths.map rowLength).sum

def rowsFrom (start : Nat) : List Nat → List (List Nat)
  | [] => []
  | k::tail => List.range' start (rowLength k) :: rowsFrom (start+rowLength k) tail

theorem rowLengths_formula (widths : List Nat) : rowLengths widths=3*widths.sum+2*widths.length := by
  induction widths with
  | nil => rfl
  | cons k ks ih =>
    change (rowLengths (k::ks))=_
    simp only [rowLengths,List.map_cons,List.sum_cons,List.length_cons,rowLength] at *
    omega

theorem rows_flatten (start : Nat) (widths : List Nat) :
    (rowsFrom start widths).flatten=List.range' start (rowLengths widths) := by
  induction widths generalizing start with
  | nil => rfl
  | cons k ks ih =>
    simp only [rowsFrom,List.flatten_cons,ih]
    rw [List.range'_append_1]
    rfl

def rowStart (widths : List Nat) (j : Nat) : Nat := 1+rowLengths (widths.take j)

theorem next_row (widths : List Nat) (j : Fin widths.length) :
    rowStart widths (j.val+1)=rowStart widths j.val+rowLength (widths.get j) := by
  have fits := j.isLt
  simp only [rowStart,List.take_succ_eq_append_getElem fits,rowLengths,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
  rfl

theorem rowStarts_mono (widths : List Nat) {i j : Nat} (order : i≤j) :
    rowStart widths i≤rowStart widths j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  simp only [rowStart,List.take_add,rowLengths,List.map_append,List.sum_append]
  omega

theorem ordered_rows (widths : List Nat) {i j : Fin widths.length} (before : i.val<j.val)
    {a : Nat} (position : a<rowLength (widths.get i)) :
    rowStart widths i.val+a<rowStart widths j.val := by
  have bound := rowStarts_mono widths (Nat.succ_le_of_lt before)
  rw [next_row widths i] at bound
  omega

theorem row_at (start : Nat) (widths : List Nat) (j : Nat) (h : j<widths.length) :
    (rowsFrom start widths)[j]?=some (List.range' (start+rowLengths (widths.take j)) (rowLength (widths[j]'h))) := by
  induction widths generalizing start j with
  | nil => simp at h
  | cons k ks ih =>
    cases j with
    | zero => simp [rowsFrom,rowLengths]
    | succ j =>
      have size : j<ks.length := Nat.lt_of_succ_lt_succ h
      have index := ih (start+rowLength k) j size
      simpa only [rowsFrom,List.getElem?_cons_succ,List.getElem_cons_succ,List.take_succ_cons,rowLengths,
        List.map_cons,List.sum_cons,Nat.add_assoc] using index

def clauseStart (widths : List Nat) : Nat := 1+rowLengths widths
def connectorStart (widths : List Nat) (clauses : Nat) : Nat := clauseStart widths+clauses
def terminal (widths : List Nat) (clauses : Nat) : Nat := connectorStart widths clauses+(widths.length-1)
def labels (widths : List Nat) (clauses : Nat) : List Nat :=
  [0] ++ (rowsFrom 1 widths).flatten ++ List.range' (clauseStart widths) clauses ++
  List.range' (connectorStart widths clauses) (widths.length-1) ++ [terminal widths clauses]

theorem row_before_clauses (widths : List Nat) (j : Fin widths.length) {a : Nat}
    (position : a<rowLength (widths.get j)) : rowStart widths j.val+a<clauseStart widths := by
  have bound := rowStarts_mono widths (Nat.succ_le_of_lt j.isLt)
  rw [next_row widths j] at bound
  have final : rowStart widths widths.length=clauseStart widths := by
    simp [rowStart,clauseStart]
  omega

theorem labels_range (widths : List Nat) (clauses : Nat) :
    labels widths clauses=List.range (terminal widths clauses+1) := by
  simp only [labels,rows_flatten,clauseStart,connectorStart,terminal]
  have root : [0]=List.range' 0 1 := rfl
  have join (a b : Nat) : List.range' 0 a ++ List.range' a b=List.range' 0 (a+b) := by
    simpa only [Nat.zero_add] using (List.range'_append_1 (s:=0) (m:=a) (n:=b))
  rw [root,join,join,join]
  rw [show [1+rowLengths widths+clauses+(widths.length-1)]=
    List.range' (1+rowLengths widths+clauses+(widths.length-1)) 1 by rfl]
  rw [join]
  exact List.range_eq_range'.symm

theorem vertices (widths : List Nat) (clauses : Nat) :
    (labels widths clauses).length =
      if widths.isEmpty then clauses+2 else 3*widths.length+3*widths.sum+clauses+1 := by
  rw [labels_range,List.length_range]
  cases widths with
  | nil => simp [terminal,connectorStart,clauseStart,rowLengths]; omega
  | cons k tail =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,terminal,connectorStart,clauseStart,
      rowLengths_formula,List.length_cons,List.sum_cons]
    omega

theorem labels_nodup (widths : List Nat) (clauses : Nat) : (labels widths clauses).Nodup := by
  rw [labels_range]
  exact List.nodup_range

end NPFormal.PortLabels
