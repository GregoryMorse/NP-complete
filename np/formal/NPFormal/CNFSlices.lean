import NPFormal.GadgetSubstitution
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CNFSlices
open GadgetSubstitution

/-- Substitute a private assignment and retain the ordinary boundary literals. -/
def boundary {B H : Type} (l : Signed (Sum B H)) : Option (Signed B) :=
  match l.var with | .inl i => some ⟨i,l.positive⟩ | .inr _ => none

def fixed {B H : Type} (tag : H → Bool) (l : Signed (Sum B H)) : Bool :=
  match l.var with | .inl _ => false | .inr i => tag i == l.positive

def isPrivate {B H : Type} (l : Signed (Sum B H)) : Bool :=
  match l.var with | .inl _ => false | .inr _ => true

def boundaryRow {B H : Type} (row : List (Signed (Sum B H))) : List (Signed B) := row.filterMap boundary

def restrict {B H : Type} (tag : H → Bool) (rows : Formula (Sum B H)) : Formula B :=
  (rows.filter (fun row => !(row.any (fixed tag)))).map boundaryRow

def varying {B H : Type} (rows : Formula (Sum B H)) : Formula (Sum B H) :=
  rows.filter (fun row => row.any isPrivate)

def slice {B H : Type} (tag : H → Bool) (rows : Formula (Sum B H)) : Formula B :=
  restrict tag (varying rows)

def retained {B H : Type} (tag : H → Bool) (row : List (Signed (Sum B H))) : Bool :=
  row.any isPrivate && !(row.any (fixed tag))

theorem slice_length {B H : Type} (tag : H → Bool) (rows : Formula (Sum B H)) :
    (slice tag rows).length=(rows.filter (retained tag)).length := by
  simp only [slice,restrict,varying,List.length_map,List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro row _
  exact Bool.and_comm _ _

theorem slice_member {B H : Type} (tag : H → Bool) (rows : Formula (Sum B H))
    (row : List (Signed (Sum B H))) (member : row∈rows) (kept : retained tag row=true) :
    boundaryRow row∈slice tag rows := by
  have flags := Bool.and_eq_true_iff.mp kept
  exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨member,flags.1⟩,flags.2⟩,rfl⟩

theorem row_truth {B H : Type} (row : List (Signed (Sum B H))) (w : B → Bool) (tag : H → Bool) :
    row.any (fun l => l.eval (Sum.elim w tag))=
      (row.any (fixed tag) || (boundaryRow row).any (fun l => l.eval w)) := by
  induction row with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.any_cons,ih]
    cases l with
    | mk v positive =>
      cases v <;> cases positive <;>
        simp [boundaryRow,boundary,fixed,Signed.eval,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

theorem evaluate_eq {V : Type} (rows : Formula V) (w : V → Bool) :
    evaluate .cnf rows w=rows.all (fun row => row.any (fun l => l.eval w)) := by
  simp [evaluate,rowTruth,List.any_map,Function.comp_def]

theorem restrict_truth {B H : Type} (tag : H → Bool) (rows : Formula (Sum B H)) (w : B → Bool) :
    evaluate .cnf (restrict tag rows) w=evaluate .cnf rows (Sum.elim w tag) := by
  simp only [evaluate_eq,restrict,List.all_map,List.all_filter,Function.comp_def]
  apply List.all_congr rfl
  intro row
  rw [row_truth]
  cases row.any (fixed tag) <;> rfl

theorem no_private_fixed {B H : Type} (tag : H → Bool) (row : List (Signed (Sum B H)))
    (none : row.any isPrivate=false) : row.any (fixed tag)=false := by
  apply List.any_eq_false.mpr
  intro l member
  have no := List.any_eq_false.mp none l member
  cases l with
  | mk v positive => cases v <;> simp_all [isPrivate,fixed]

theorem all_congr_on {A : Type} (xs : List A) (p q : A → Bool)
    (same : ∀ a∈xs,p a=q a) : xs.all p=xs.all q := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.all_cons,List.all_cons,same a (by simp),ih (fun b member => same b (by simp [member]))]

theorem varying_truth {B H : Type} (rows : Formula (Sum B H)) (w : B → Bool) (tag : H → Bool)
    (redundant : ∀ row∈rows,row.any isPrivate=false → (boundaryRow row).any (fun l => l.eval w)=true) :
    evaluate .cnf (varying rows) (Sum.elim w tag)=evaluate .cnf rows (Sum.elim w tag) := by
  simp only [evaluate_eq,varying,List.all_filter]
  apply all_congr_on
  intro row member
  cases flag : row.any isPrivate with
  | false => rw [row_truth,no_private_fixed tag row flag,redundant row member flag];rfl
  | true => rfl

theorem slice_truth {B H : Type} (tag : H → Bool) (rows : Formula (Sum B H)) (w : B → Bool)
    (redundant : ∀ row∈rows,row.any isPrivate=false → (boundaryRow row).any (fun l => l.eval w)=true) :
    evaluate .cnf (slice tag rows) w=evaluate .cnf rows (Sum.elim w tag) := by
  rw [slice,restrict_truth,varying_truth rows w tag redundant]

theorem row_lengths {B H : Type} (row : List (Signed (Sum B H))) :
    (boundaryRow row).length+(row.filter isPrivate).length=row.length := by
  induction row with
  | nil => rfl
  | cons l rest ih =>
    cases l with
    | mk v positive => cases v <;>
      simp [boundaryRow,List.filterMap_cons,boundary,isPrivate,List.filter_cons] at ih ⊢ <;> omega

theorem boundary_width {B H : Type} (row : List (Signed (Sum B H))) (k : Nat)
    (width : row.length≤k+1) (present : row.any isPrivate=true) : (boundaryRow row).length≤k := by
  obtain ⟨l,member,selected⟩ := List.any_eq_true.mp present
  have positive := List.length_pos_of_mem (List.mem_filter.mpr ⟨member,selected⟩)
  have total := row_lengths row
  omega

theorem width {B H : Type} (tag : H → Bool) (rows : Formula (Sum B H)) (k : Nat)
    (prior : ∀ row∈rows,row.length≤k+1) : ∀ row∈slice tag rows,row.length≤k := by
  intro row member
  obtain ⟨source,selected,rfl⟩ := List.mem_map.mp member
  have varyingMember := (List.mem_filter.mp selected).1
  have original := List.mem_filter.mp varyingMember
  exact boundary_width source k (prior source original.1) original.2

def pad {B : Type} {h : Nat} (rows : Formula (Sum B (Fin h))) : Formula (Sum B (Fin (h+1))) :=
  substitute (fun v => match v with | .inl i => ⟨.inl i,true⟩ | .inr i => ⟨.inr i.castSucc,true⟩) rows

theorem pad_truth {B : Type} {h : Nat} (rows : Formula (Sum B (Fin h)))
    (w : B → Bool) (tag : Fin h → Bool) (free : Bool) :
    evaluate .cnf (pad rows) (Sum.elim w (Fin.lastCases free tag))=evaluate .cnf rows (Sum.elim w tag) := by
  rw [pad,evaluate_substitute]
  congr 1
  funext v
  cases v <;> simp [pullback,Signed.eval]

end NPFormal.CNFSlices
