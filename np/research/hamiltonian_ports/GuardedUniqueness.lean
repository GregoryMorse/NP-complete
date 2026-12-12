import GuardedClauses
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.GuardedUniqueness
open PortTraversal PortChain GuardedRows GuardedClauses

def RowPosition {V : Type} {arc : V → V → Prop} {n : Nat}
    (l : GuardedRows.Layout arc n) (v : V) : Prop :=
  v=l.before ∨ v=l.right ∨ (∃ i,v=l.row.guardAt i) ∨
    ∃ i,v=l.row.leftPort i ∨ v=l.row.rightPort i

theorem row_successors {V : Type} {arc : V → V → Prop} {n : Nat} (l : GuardedRows.Layout arc n)
    (t u : Tour arc) (d : Bool)
    (tEnds : l.endsFollow t d) (uEnds : l.endsFollow u d)
    (tRow : ∀ i,l.row.approach t d i ∧ l.row.middle t d (d == l.row.positive i) i)
    (uRow : ∀ i,l.row.approach u d i ∧ l.row.middle u d (d == l.row.positive i) i)
    {v : V} (inRow : RowPosition l v) : t.nextOf v=u.nextOf v := by
  have compare {v w : V} (x : t.nextOf v=w) (y : u.nextOf v=w) : t.nextOf v=u.nextOf v := x.trans y.symm
  rcases inRow with rfl|rfl|⟨j,rfl⟩|⟨i,rfl|rfl⟩
  · cases d <;> exact compare tEnds.1 uEnds.1
  · cases d
    · exact compare tEnds.2.1 uEnds.2.1
    · exact compare tEnds.2.2.2 uEnds.2.2.2
  · cases d
    · by_cases atStart : j.val=0
      · have zero : j=0 := Fin.ext atStart
        rw [zero]
        exact compare tEnds.2.2.2 uEnds.2.2.2
      · have bound : j.val-1<n := by have := j.isLt; omega
        let i : Fin n := ⟨j.val-1,bound⟩
        have same : i.succ=j := Fin.ext (by change j.val-1+1=j.val; omega)
        rw [← same]
        exact compare (tRow i).1.1 (uRow i).1.1
    · by_cases atEnd : j.val=n
      · have lastGuard : j=Fin.last n := Fin.ext atEnd
        rw [lastGuard]
        exact compare tEnds.2.2.1 uEnds.2.2.1
      · have bound : j.val<n := by have := j.isLt; omega
        let i : Fin n := ⟨j.val,bound⟩
        have same : i.castSucc=j := Fin.ext rfl
        rw [← same]
        exact compare (tRow i).1.1 (uRow i).1.1
  · cases d
    · exact compare (tRow i).1.2 (uRow i).1.2
    · have a := (tRow i).2
      have b := (uRow i).2
      cases polarity : l.row.positive i <;> rw [polarity] at a b
      · exact compare a b
      · exact compare a.1 b.1
  · cases d
    · have a := (tRow i).2
      have b := (uRow i).2
      cases polarity : l.row.positive i <;> rw [polarity] at a b
      · exact compare a.1 b.1
      · exact compare a b
    · exact compare (tRow i).1.2 (uRow i).1.2

def Coverage {V : Type} {arc : V → V → Prop} {r m : Nat} {width : Fin r → Nat}
    (layout : GuardedClauses.Layout arc r m width) : Prop :=
  ∀ v, (∃ j,RowPosition (layout.rows j) v) ∨ (∃ c,v=layout.clause c) ∨
    ∃ w,∀ x,arc v x → x=w

theorem exact_successor_unique {V : Type} {arc : V → V → Prop} {r m : Nat} {width : Fin r → Nat}
    (layout : GuardedClauses.Layout arc r m width) (covers : Coverage layout) (t u : Tour arc)
    (mandatory : ∀ j (i : Fin (width j)),
      let row := (layout.rows j).row
      omittedBypass arc (row.positive i) (row.leftPort i) (row.rightPort i))
    (bits : layout.assignment t=layout.assignment u) : t.nextOf=u.nextOf := by
  have identical (j : Fin r) : (layout.rows j).direction u=(layout.rows j).direction t :=
    (congrFun bits j).symm
  have tRows (j : Fin r) := (layout.rows j).exact t (mandatory j)
  have uRows (j : Fin r) := (layout.rows j).exact u (mandatory j)
  funext v
  rcases covers v with ⟨j,h⟩|⟨c,rfl⟩|⟨w,forced⟩
  · have other := uRows j
    rw [identical j] at other
    exact row_successors (layout.rows j) t u _ (tRows j).1 other.1 (tRows j).2 other.2 h
  · obtain ⟨q,h⟩ := (layout.exact_clauses t mandatory c).1
    let p := layout.atSlot c q
    let l := layout.rows p.1
    have chosen : (l.direction t == l.row.positive p.2)=true := h
    have tThrough := (tRows p.1).2 p.2 |>.2
    have uThrough := (uRows p.1).2 p.2 |>.2
    change l.row.middle t (l.direction t) (l.direction t == l.row.positive p.2) p.2 at tThrough
    change l.row.middle u (l.direction u) (l.direction u == l.row.positive p.2) p.2 at uThrough
    rw [identical p.1,chosen] at uThrough
    rw [chosen] at tThrough
    have clause : l.row.clauseAt p.2=layout.clause c := layout.belongs c q
    rw [← clause]
    cases dir : l.direction t <;> rw [dir] at tThrough uThrough
    · exact tThrough.2.trans uThrough.2.symm
    · exact tThrough.2.trans uThrough.2.symm
  · exact (forced _ (t.follows v)).trans (forced _ (u.follows v)).symm

theorem next_in_traversal {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool)
    (p : PermutationMatrix.Permutation n) (valid : HamiltonianMatrix.Traversal adjacent p.val) (i : Fin n) :
    (fromTraversal large adjacent p valid).nextOf (p.val i)=p.val (HamiltonianMatrix.next i) := by
  let order := permutationOrder p
  change order.encode (HamiltonianMatrix.next (order.decode (order.encode i)))=_
  rw [order.decode_encode]
  rfl

theorem rooted_permutation_unique {n : Nat} (large : 3≤n) (adjacent : Fin n → Fin n → Bool)
    (p q : PermutationMatrix.Permutation n) (hp : HamiltonianMatrix.Traversal adjacent p.val)
    (hq : HamiltonianMatrix.Traversal adjacent q.val) (root : p.val ⟨0,by omega⟩=q.val ⟨0,by omega⟩)
    (successor : (fromTraversal large adjacent p hp).nextOf=(fromTraversal large adjacent q hq).nextOf) : p=q := by
  apply Subtype.ext
  funext i
  have along (k : Nat) (bound : k<n) : p.val ⟨k,bound⟩=q.val ⟨k,bound⟩ := by
    induction k with
    | zero => exact root
    | succ k ih =>
      let earlier : Fin n := ⟨k,by omega⟩
      have index : HamiltonianMatrix.next earlier=⟨k+1,bound⟩ := by
        apply Fin.ext
        change (k+1)%n=k+1
        exact Nat.mod_eq_of_lt bound
      rw [← index, ← next_in_traversal large adjacent p hp, ← next_in_traversal large adjacent q hq,
        successor,ih earlier.isLt]
  exact along i.val i.isLt

theorem exact_traversal_injective {n r m : Nat} {width : Fin r → Nat} (large : 3≤n)
    (adjacent : Fin n → Fin n → Bool) (layout : GuardedClauses.Layout (fun u v => adjacent u v=true) r m width)
    (covers : Coverage layout)
    (mandatory : ∀ j (i : Fin (width j)),
      let row := (layout.rows j).row
      omittedBypass (fun u v => adjacent u v=true) (row.positive i) (row.leftPort i) (row.rightPort i))
    (p q : PermutationMatrix.Permutation n) (hp : HamiltonianMatrix.Traversal adjacent p.val)
    (hq : HamiltonianMatrix.Traversal adjacent q.val) (root : p.val ⟨0,by omega⟩=q.val ⟨0,by omega⟩)
    (bits : layout.assignment (fromTraversal large adjacent p hp)=layout.assignment (fromTraversal large adjacent q hq)) :
    p=q :=
  rooted_permutation_unique large adjacent p q hp hq root
    (exact_successor_unique layout covers _ _ mandatory bits)

end NPFormal.GuardedUniqueness
