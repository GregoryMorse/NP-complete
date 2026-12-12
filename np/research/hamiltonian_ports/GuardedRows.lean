import PortChain
import PortEndpoints
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.GuardedRows
open PortTraversal PortChain PortEndpoints

def first {V : Type} {n : Nat} (row : Row V n) (right : V) : V :=
  if h : 0<n then row.leftPort ⟨0,h⟩ else right

def following {V : Type} {n : Nat} (row : Row V n) (right : V) (i : Fin n) : V :=
  if h : i.val+1<n then row.leftPort ⟨i.val+1,h⟩ else right

def last {V : Type} {n : Nat} (row : Row V n) : V := row.guardAt (Fin.last n)

structure Layout {V : Type} (arc : V → V → Prop) (n : Nat) where
  row : Row V n
  before : V
  after : V
  right : V
  endpoints : Ends arc before after (row.guardAt 0) right (first row right) (last row)
  guardsIn : ∀ i u,arc u (row.guardAt i.succ) → u=row.rightPort i ∨ u=following row right i
  guardsOut : ∀ i u,arc (row.guardAt i.succ) u → u=row.rightPort i ∨ u=following row right i
  ports : ∀ i,localSpec arc (row.positive i) (row.guardAt i.castSucc) (row.leftPort i)
    (row.rightPort i) (row.guardAt i.succ) (row.clauseAt i)

noncomputable def Layout.direction {V : Type} {arc : V → V → Prop} {n : Nat}
    (layout : Layout arc n) (t : Tour arc) : Bool :=
  @ite _ (t.nextOf layout.before=layout.row.guardAt 0) (Classical.propDecidable _) true false

def Layout.endsFollow {V : Type} {arc : V → V → Prop} {n : Nat} (layout : Layout arc n)
    (t : Tour arc) (dir : Bool) : Prop :=
  if dir then
    t.nextOf layout.before=layout.row.guardAt 0 ∧
    t.nextOf (layout.row.guardAt 0)=first layout.row layout.right ∧
    t.nextOf (last layout.row)=layout.right ∧ t.nextOf layout.right=layout.after
  else
    t.nextOf layout.before=layout.right ∧ t.nextOf layout.right=last layout.row ∧
    t.nextOf (first layout.row layout.right)=layout.row.guardAt 0 ∧
    t.nextOf (layout.row.guardAt 0)=layout.after

theorem Layout.ordered {V : Type} {arc : V → V → Prop} {n : Nat} (layout : Layout arc n)
    (t : Tour arc) : layout.endsFollow t (layout.direction t) := by
  classical
  rcases ordered_row t layout.endpoints with forward|backward
  · have dir : layout.direction t=true := by simp [Layout.direction,forward.1]
    rw [dir]
    exact forward
  · have different : t.nextOf layout.before≠layout.row.guardAt 0 := by
      rw [backward.1]
      exact layout.endpoints.apart.symm
    have dir : layout.direction t=false := by simp [Layout.direction,different]
    rw [dir]
    exact backward

theorem Layout.slot_spec {V : Type} {arc : V → V → Prop} {n : Nat} (layout : Layout arc n)
    (t : Tour arc) : layout.row.spec t := by
  let r := layout.row
  have guards (i : Fin n) := guard_touches t (r.guardAt i.succ) (r.rightPort i)
    (following r layout.right i) (layout.guardsIn i) (layout.guardsOut i)
  intro i
  refine ⟨layout.ports i,?_,(guards i).1⟩
  cases value : i.val with
  | zero =>
    have size : 0<n := by have := i.isLt; omega
    have point : (⟨0,size⟩ : Fin n)=i := Fin.ext value.symm
    have guard : (0 : Fin (n+1))=i.castSucc := Fin.ext value.symm
    rcases ordered_row t layout.endpoints with forward|backward
    · exact Or.inl (by simpa only [first,dite_eq_left size,point,guard] using forward.2.1)
    · exact Or.inr (by simpa only [first,dite_eq_left size,point,guard] using backward.2.2.1)
  | succ k =>
    let previous : Fin n := ⟨k,by have := i.isLt; omega⟩
    have nextLt : previous.val+1<n := by rw [← value]; exact i.isLt
    have nextPoint : (⟨previous.val+1,nextLt⟩ : Fin n)=i := Fin.ext value.symm
    have same : previous.succ=i.castSucc := Fin.ext value.symm
    simpa only [following,dite_eq_left nextLt,nextPoint,same] using (guards previous).2

theorem Layout.direction_matches {V : Type} {arc : V → V → Prop} {n : Nat}
    (layout : Layout arc n) (t : Tour arc) (dir : Bool) (points : ∀ i,layout.row.approach t dir i) :
    ∀ i,layout.row.approach t (layout.direction t) i := by
  intro i
  have nonempty : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let p : Fin n := ⟨0,nonempty⟩
  have left : p.castSucc=0 := Fin.ext rfl
  have zero := points p
  have ends := layout.ordered t
  cases wanted : layout.direction t <;> cases dir
  · exact points i
  · simp only [wanted,Layout.endsFollow,Bool.false_eq_true,ite_false,first,dite_eq_left nonempty] at ends
    have go : t.nextOf (layout.row.guardAt 0)=layout.row.leftPort p := by
      exact left ▸ zero.1
    exact (t.no_two _ ((congrArg t.nextOf go).trans ends.2.2.1)).elim
  · simp only [wanted,Layout.endsFollow,ite_true,first,dite_eq_left nonempty] at ends
    have go : t.nextOf (layout.row.leftPort p)=layout.row.guardAt 0 := by
      exact left ▸ zero.2
    exact (t.no_two _ ((congrArg t.nextOf ends.2.1).trans go)).elim
  · exact points i

theorem Layout.approach_unique {V : Type} {arc : V → V → Prop} {n : Nat} (layout : Layout arc n)
    (t : Tour arc) (i : Fin n) (d e : Bool) (a : layout.row.approach t d i)
    (b : layout.row.approach t e i) : d=e := by
  cases d <;> cases e
  · rfl
  · exact (t.no_two _ ((congrArg t.nextOf b.1).trans a.2)).elim
  · exact (t.no_two _ ((congrArg t.nextOf a.1).trans b.2)).elim
  · rfl

theorem Layout.exact {V : Type} {arc : V → V → Prop} {n : Nat} (layout : Layout arc n) (t : Tour arc)
    (noBypass : ∀ i,omittedBypass arc (layout.row.positive i) (layout.row.leftPort i) (layout.row.rightPort i)) :
    layout.endsFollow t (layout.direction t) ∧
    ∀ i,layout.row.approach t (layout.direction t) i ∧
      layout.row.middle t (layout.direction t) (layout.direction t == layout.row.positive i) i := by
  obtain ⟨d,h⟩ := exact_row layout.row t (layout.slot_spec t) noBypass
  have aligned := layout.direction_matches t d (fun i => (h i).1)
  refine ⟨layout.ordered t,fun i => ⟨aligned i,?_⟩⟩
  have same := layout.approach_unique t i d (layout.direction t) (h i).1 (aligned i)
  exact same ▸ (h i).2

theorem Layout.optional {V : Type} {arc : V → V → Prop} {n : Nat} (layout : Layout arc n) (t : Tour arc) :
    ∃ (detour : Fin n → Bool),layout.endsFollow t (layout.direction t) ∧
      ∀ i,layout.row.approach t (layout.direction t) i ∧ layout.row.middle t (layout.direction t) (detour i) i ∧
        (detour i=true → layout.direction t=layout.row.positive i) := by
  obtain ⟨d,via,h⟩ := optional_row layout.row t (layout.slot_spec t)
  have aligned := layout.direction_matches t d (fun i => (h i).1)
  refine ⟨via,layout.ordered t,fun i => ⟨aligned i,?_⟩⟩
  have same := layout.approach_unique t i d (layout.direction t) (h i).1 (aligned i)
  exact same ▸ (h i).2

end NPFormal.GuardedRows
