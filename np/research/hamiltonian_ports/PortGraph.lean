import GuardedClauses
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph
open GuardedClauses PortChain

/-- Every occurrence has a separate slot even if a clause repeats a literal. -/
structure Tape {r : Nat} (width : Fin r → Nat) (m : Nat) where
  positive : (j : Fin r) → Fin (width j) → Bool
  owner : (j : Fin r) → Fin (width j) → Fin m

def rowSize (d : Nat) : Nat := 3*d+2

/-- Spine zero is the root. Positive interior spine coordinates are
connectors, and the final one is the terminal. -/
inductive Vertex {r : Nat} (width : Fin r → Nat) (m : Nat) where
  | spine : Fin (r+1) → Vertex width m
  | row : (j : Fin r) → Fin (rowSize (width j)) → Vertex width m
  | clause : Fin m → Vertex width m
  deriving DecidableEq

def left (d : Nat) : Fin (rowSize d) := ⟨0,by unfold rowSize; omega⟩
def right (d : Nat) : Fin (rowSize d) := ⟨3*d+1,by unfold rowSize; omega⟩
def guard {d : Nat} (i : Fin (d+1)) : Fin (rowSize d) := ⟨3*i.val,by unfold rowSize; have := i.isLt; omega⟩
def portA {d : Nat} (i : Fin d) : Fin (rowSize d) := ⟨3*i.val+1,by unfold rowSize; have := i.isLt; omega⟩
def portB {d : Nat} (i : Fin d) : Fin (rowSize d) := ⟨3*i.val+2,by unfold rowSize; have := i.isLt; omega⟩

def firstInner (d : Nat) : Fin (rowSize d) := ⟨1,by unfold rowSize; omega⟩
def lastInner (d : Nat) : Fin (rowSize d) := guard (Fin.last d)
def nextInner {d : Nat} (i : Fin d) : Fin (rowSize d) :=
  ⟨3*(i.val+1)+1,by unfold rowSize; have := i.isLt; omega⟩

def entry {d : Nat} (positive : Fin d → Bool) (i : Fin d) : Fin (rowSize d) :=
  if positive i then portA i else portB i
def leave {d : Nat} (positive : Fin d → Bool) (i : Fin d) : Fin (rowSize d) :=
  if positive i then portB i else portA i

theorem entry_ne_leave {d : Nat} (positive : Fin d → Bool) (i : Fin d) :
    entry positive i≠leave positive i := by
  cases h : positive i <;> simp only [entry,leave,h,Bool.false_eq_true,ite_false,ite_true] <;>
    intro same <;> have value := congrArg Fin.val same <;> simp only [portA,portB] at value <;> omega

theorem entry_injective {d : Nat} (positive : Fin d → Bool) {i j : Fin d}
    (same : entry positive i=entry positive j) : i=j := by
  apply Fin.ext
  have value := congrArg Fin.val same
  cases hi : positive i <;> cases hj : positive j <;>
    simp only [entry,hi,hj,Bool.false_eq_true,ite_false,ite_true,portA,portB] at value <;> omega

theorem leave_injective {d : Nat} (positive : Fin d → Bool) {i j : Fin d}
    (same : leave positive i=leave positive j) : i=j := by
  apply Fin.ext
  have value := congrArg Fin.val same
  cases hi : positive i <;> cases hj : positive j <;>
    simp only [leave,hi,hj,Bool.false_eq_true,ite_false,ite_true,portA,portB] at value <;> omega

def adjacentOffsets (a b : Nat) : Prop := a+1=b ∨ b+1=a

def bypass {d : Nat} (positive : Fin d → Bool) (a b : Nat) : Prop :=
  ∃ i,(entry positive i).val=a ∧ (leave positive i).val=b

def line {d : Nat} (mandatory : Bool) (positive : Fin d → Bool) (a b : Nat) : Prop :=
  adjacentOffsets a b ∧ (mandatory=true → ¬bypass positive a b)

def Arc {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) :
    Vertex width m → Vertex width m → Prop
  | .spine s,.row j b => s=j.castSucc ∧ (b=left _ ∨ b=right _)
  | .row j a,.spine s => s=j.succ ∧ (a=left _ ∨ a=right _)
  | .spine s,.spine q => s=Fin.last r ∧ q=0
  | .row j a,.row k b => j=k ∧ line mandatory (t.positive j) a.val b.val
  | .row j a,.clause c => ∃ i, a=entry (t.positive j) i ∧ t.owner j i=c
  | .clause c,.row j b => ∃ i, b=leave (t.positive j) i ∧ t.owner j i=c
  | _,_ => False

instance instDecidableArc {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool)
    (u v : Vertex width m) : Decidable (Arc t mandatory u v) := by
  cases u <;> cases v <;> unfold Arc
  all_goals first | infer_instance | unfold line adjacentOffsets bypass; infer_instance

def row {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (j : Fin r) : Row (Vertex width m) (width j) where
  guardAt i := .row j (guard i)
  leftPort i := .row j (portA i)
  rightPort i := .row j (portB i)
  clauseAt i := .clause (t.owner j i)
  positive := t.positive j
  separator i same := by
    have offsets := (Vertex.row.inj same).2
    have value := congrArg Fin.val (eq_of_heq offsets)
    simp only [portA,portB] at value
    omega

theorem first_inner {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (j : Fin r) :
    GuardedRows.first (row t j) (.row j (right _)) = .row j (firstInner _) := by
  unfold GuardedRows.first
  split
  · rfl
  · rename_i h
    have z : width j=0 := by omega
    congr 1
    exact Fin.ext (by simp [right,firstInner,z])

theorem next_inner {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (j : Fin r) (i : Fin (width j)) :
    GuardedRows.following (row t j) (.row j (right _)) i = .row j (nextInner i) := by
  unfold GuardedRows.following
  split
  · rfl
  · rename_i h
    have z : i.val+1=width j := by have := i.isLt; omega
    congr 1
    exact Fin.ext (by simp [right,nextInner,z])

end NPFormal.PortGraph
