import DeletionLogic
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionClauseLogic
open DeletionLogic GadgetSubstitution

local instance {n : Nat} : BEq (Wire n) := ⟨fun a b => decide (a=b)⟩

local instance {n : Nat} : LawfulBEq (Wire n) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def tautology {n : Nat} (zero : Wire n) (row : List (Wire n)) : Bool :=
  decide (zero.neg∈row) || row.any (fun a => decide (a.neg∈row))

def clean {n : Nat} (zero : Wire n) (row : List (Wire n)) : List (Wire n) :=
  ((row.filter (fun a => decide (a≠zero))).eraseDups).mergeSort (fun a b => decide (intId a≤intId b))

def normalizeRow {n : Nat} (zero : Wire n) (row : List (Wire n)) : Option (List (Wire n)) :=
  if tautology zero row then none else some (clean zero row)

def normalize {n : Nat} (zero : Wire n) (cs : Formula (Fin n)) : Formula (Fin n) :=
  cs.filterMap (normalizeRow zero)

theorem clean_mem {n : Nat} (zero : Wire n) (row : List (Wire n)) (a : Wire n) :
    a∈clean zero row ↔ a∈row ∧ a≠zero := by
  simp [clean]

theorem tautology_truth {n : Nat} (zero : Wire n) (row : List (Wire n)) (w : Fin n → Bool)
    (fixed : zero.eval w=false) (skip : tautology zero row=true) :
    row.any (fun l => l.eval w)=true := by
  apply List.any_eq_true.mpr
  rcases Bool.or_eq_true_iff.mp skip with trueBit | pair
  · exact ⟨zero.neg,of_decide_eq_true trueBit,by simp [fixed]⟩
  · obtain ⟨l,member,opposite⟩ := List.any_eq_true.mp pair
    cases bit : l.eval w
    · exact ⟨l.neg,of_decide_eq_true opposite,by simp [bit]⟩
    · exact ⟨l,member,bit⟩

theorem clean_truth {n : Nat} (zero : Wire n) (row : List (Wire n)) (w : Fin n → Bool)
    (fixed : zero.eval w=false) :
    (clean zero row).any (fun l => l.eval w)=row.any (fun l => l.eval w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,clean_mem]
  constructor
  · rintro ⟨l,⟨member,_⟩,good⟩
    exact ⟨l,member,good⟩
  · rintro ⟨l,member,good⟩
    refine ⟨l,⟨member,?_⟩,good⟩
    intro same
    rw [same,fixed] at good
    cases good

theorem normalized_truth {n : Nat} (zero : Wire n) (cs : Formula (Fin n)) (w : Fin n → Bool)
    (fixed : zero.eval w=false) : evaluate .cnf (normalize zero cs) w=evaluate .cnf cs w := by
  induction cs with
  | nil => rfl
  | cons row rest ih =>
    have rowEq (r : List (Wire n)) : rowTruth .cnf (r.map (fun l => l.eval w))=r.any (fun l => l.eval w) := by
      simp [rowTruth,List.any_map,Function.comp_def]
    have live : evaluate .cnf (row::rest) w=
        (row.any (fun l => l.eval w) && evaluate .cnf rest w) :=
      congrArg (fun b => b && evaluate .cnf rest w) (rowEq row)
    cases skip : tautology zero row
    · have compiled : normalize zero (row::rest)=clean zero row::normalize zero rest :=
        List.filterMap_cons_some (by simp [normalizeRow,skip])
      rw [compiled]
      change (rowTruth .cnf ((clean zero row).map (fun l => l.eval w)) && evaluate .cnf (normalize zero rest) w)=_
      rw [ih,rowEq,clean_truth zero row w fixed,live]
    · have compiled : normalize zero (row::rest)=normalize zero rest :=
        List.filterMap_cons_none (by simp [normalizeRow,skip])
      rw [compiled,ih,live,tautology_truth zero row w fixed skip,Bool.true_and]

end NPFormal.DeletionClauseLogic
