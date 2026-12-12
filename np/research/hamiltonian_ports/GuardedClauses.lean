import GuardedRows
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.GuardedClauses
open PortTraversal PortChain GuardedRows

def Row.entry {V : Type} {n : Nat} (row : Row V n) (i : Fin n) : V :=
  if row.positive i then row.leftPort i else row.rightPort i

theorem entry_visits {V : Type} {arc : V → V → Prop} {n : Nat} (row : Row V n) (t : Tour arc)
    (i : Fin n) (dir via : Bool)
    (approach : row.approach t dir i) (middle : row.middle t dir via i)
    (permitted : via=true → dir=row.positive i)
    (apart : row.clauseAt i≠row.leftPort i ∧ row.clauseAt i≠row.rightPort i ∧
      row.clauseAt i≠row.guardAt i.castSucc ∧ row.clauseAt i≠row.guardAt i.succ) :
    t.nextOf (Row.entry row i)=row.clauseAt i ↔ via=true := by
  have different {v : V} (ne : row.clauseAt i≠v) {p : V} (h : t.nextOf p=v) :
      t.nextOf p≠row.clauseAt i := fun same => ne (same.symm.trans h)
  unfold Row.entry
  cases pol : row.positive i <;> cases dir <;> cases via <;>
    simp only [pol,Bool.false_eq_true,ite_false,ite_true] at *
  · exact ⟨fun h => different apart.1 middle h,False.elim⟩
  · exact ⟨fun _ => True.intro,fun _ => middle.1⟩
  · exact ⟨fun h => different apart.2.2.2 approach.2 h,False.elim⟩
  · cases permitted True.intro
  · exact ⟨fun h => different apart.2.2.1 approach.2 h,False.elim⟩
  · exact (permitted True.intro).elim
  · exact ⟨fun h => different apart.2.1 middle h,False.elim⟩
  · exact ⟨fun _ => True.intro,fun _ => middle.1⟩

abbrev Position (r : Nat) (width : Fin r → Nat) := (row : Fin r) × Fin (width row)

structure Layout {V : Type} (arc : V → V → Prop) (r m : Nat) (width : Fin r → Nat) where
  rows : (j : Fin r) → GuardedRows.Layout arc (width j)
  clause : Fin m → V
  arity : Fin m → Nat
  atSlot : (c : Fin m) → Fin (arity c) → Position r width
  belongs : ∀ c q, (rows (atSlot c q).1).row.clauseAt (atSlot c q).2=clause c
  isolated : ∀ j (i : Fin (width j)),
    let row := (rows j).row
    row.clauseAt i≠row.leftPort i ∧ row.clauseAt i≠row.rightPort i ∧
    row.clauseAt i≠row.guardAt i.castSucc ∧ row.clauseAt i≠row.guardAt i.succ
  uniqueEntry : ∀ c (i j : Fin (arity c)),
    Row.entry (rows (atSlot c i).1).row (atSlot c i).2=
    Row.entry (rows (atSlot c j).1).row (atSlot c j).2 → i=j
  incoming : ∀ c v,arc v (clause c) → ∃ q,Row.entry (rows (atSlot c q).1).row (atSlot c q).2=v

def Layout.entry {V : Type} {arc : V → V → Prop} {r m : Nat} {width : Fin r → Nat}
    (layout : Layout arc r m width) (c : Fin m) (q : Fin (layout.arity c)) : V :=
  Row.entry (layout.rows (layout.atSlot c q).1).row (layout.atSlot c q).2

noncomputable def Layout.assignment {V : Type} {arc : V → V → Prop} {r m : Nat} {width : Fin r → Nat}
    (layout : Layout arc r m width) (t : Tour arc) (j : Fin r) : Bool := (layout.rows j).direction t

def Layout.lit {V : Type} {arc : V → V → Prop} {r m : Nat} {width : Fin r → Nat}
    (layout : Layout arc r m width) (bits : Fin r → Bool) (c : Fin m) (q : Fin (layout.arity c)) : Bool :=
  let slot := layout.atSlot c q
  bits slot.1 == (layout.rows slot.1).row.positive slot.2

theorem Layout.exact_clauses {V : Type} {arc : V → V → Prop} {r m : Nat} {width : Fin r → Nat}
    (layout : Layout arc r m width) (t : Tour arc)
    (mandatory : ∀ j (i : Fin (width j)),
      let row := (layout.rows j).row
      omittedBypass arc (row.positive i) (row.leftPort i) (row.rightPort i)) :
    ∀ c, PermutationMatrix.ExactlyOne (layout.lit (layout.assignment t) c) := by
  intro c
  apply clause_once t (layout.clause c) (layout.entry c) _ (layout.uniqueEntry c) (layout.incoming c)
  intro q
  let p := layout.atSlot c q
  let l := layout.rows p.1
  have row := (l.exact t (mandatory p.1)).2 p.2
  let dir := l.direction t
  let pos := l.row.positive p.2
  have permitted : (dir == pos)=true → dir=pos := eq_of_beq
  have h := entry_visits l.row t p.2 dir (dir == pos) row.1 row.2 permitted (layout.isolated p.1 p.2)
  rw [layout.belongs c q] at h
  exact h

theorem Layout.optional_clauses {V : Type} {arc : V → V → Prop} {r m : Nat} {width : Fin r → Nat}
    (layout : Layout arc r m width) (t : Tour arc) :
    ∀ c, ∃ q, layout.lit (layout.assignment t) c q=true := by
  let detour (j : Fin r) := Classical.choose ((layout.rows j).optional t)
  have rule (j : Fin r) := (Classical.choose_spec ((layout.rows j).optional t)).2
  intro c
  let chosen (q : Fin (layout.arity c)) := detour (layout.atSlot c q).1 (layout.atSlot c q).2
  have one : PermutationMatrix.ExactlyOne chosen := by
    apply clause_once t (layout.clause c) (layout.entry c) chosen (layout.uniqueEntry c) (layout.incoming c)
    intro q
    let p := layout.atSlot c q
    let l := layout.rows p.1
    have row := rule p.1 p.2
    have h := entry_visits l.row t p.2 (l.direction t) (detour p.1 p.2)
      row.1 row.2.1 row.2.2 (layout.isolated p.1 p.2)
    rw [layout.belongs c q] at h
    exact h
  obtain ⟨q,h⟩ := one.1
  exact ⟨q,beq_iff_eq.mpr ((rule _ _).2.2 h)⟩

end NPFormal.GuardedClauses
