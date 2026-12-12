import SelectorEncode
import SelectorRowSuccessors
import SelectorSourceWitnesses
import NPFormal.Counting

namespace NPFormal.SelectorBijection

open SelectorLabels SelectorGraph SelectorTourPorts SelectorSuffix SelectorPathPositions
open SelectorPathDecode SelectorEncode SelectorRowSuccessors SelectorSource SelectorSourceCycle SelectorSourceWitnesses
open PermutationMatrix HamiltonianMatrix SelectorShapes

private theorem exterior_successor {p k : Nat} {pairs : Fin p → Fin k × Fin k}
    {outside : List (Fin k × Fin k)} {room : 2 ≤ k}
    (path : SourcePath pairs outside room) (tour : Permutation (TargetOrder p k))
    (short : 2 ≤ TargetOrder p k) (rooted : tour.val (zero (TargetOrder p k) short) = label (.connector 0))
    (split : TourSuffix pairs tour path.chosen)
    (read : ∀ i, roleAt tour (exteriorAddress i) = .exterior (path.order.val i)) (j : Fin k) :
    tour.val (next (exteriorAddress j)) =
      if more : j.val+1<k then label (.exterior (path.order.val ⟨j.val+1,more⟩))
      else label (.port path.chosen true) := by
  have inside := j.isLt
  have nextBound : 11*p+j.val+1 < TargetOrder p k := by
    change 11*p+j.val+1 < 11*p+1+k
    omega
  by_cases more : j.val+1<k
  · rw [dite_eq_left more]
    let following : Fin k := ⟨j.val+1,more⟩
    have advance : next (exteriorAddress (p:=p) j) = exteriorAddress following := by
      apply Fin.ext
      change (11*p+j.val+1)%(TargetOrder p k)=11*p+(j.val+1)
      rw [Nat.mod_eq_of_lt nextBound]
      omega
    rw [advance]
    exact val_of_role tour _ (read following)
  · rw [dite_eq_right more]
    have advance : next (exteriorAddress (p:=p) j) = position tour (.port path.chosen true) := by
      apply Fin.ext
      change (11*p+j.val+1)%(TargetOrder p k)=(position tour (.port path.chosen true)).val
      rw [Nat.mod_eq_of_lt nextBound,exit_index split short rooted]
      change 11*p+j.val+1=11*p+1+k-1
      omega
    rw [advance,position_label]

private theorem same_successor {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (path : SourcePath pairs outside room) (a b : RootedTarget pairs outside large)
    (asplit : TourSuffix pairs a.val path.chosen) (bsplit : TourSuffix pairs b.val path.chosen)
    (aread : ∀ i, roleAt a.val (exteriorAddress i) = .exterior (path.order.val i))
    (bread : ∀ i, roleAt b.val (exteriorAddress i) = .exterior (path.order.val i))
    (v : Vertex p k) :
    a.val.val (next (position a.val v)) = b.val.val (next (position b.val v)) := by
  have short : 2 ≤ TargetOrder p k := by omega
  have rowsA (i : Fin p) := row_successors pairs outside large a.val a.property.1 i _
    (direction_of_selection pairs outside large a.val a.property.1 path.chosen asplit i)
  have rowsB (i : Fin p) := row_successors pairs outside large b.val b.property.1 i _
    (direction_of_selection pairs outside large b.val b.property.1 path.chosen bsplit i)
  cases v with
  | row i s => exact ((rowsA i).2 s).trans ((rowsB i).2 s).symm
  | connector c =>
    by_cases atEnd : c = Fin.last p
    · subst c
      have atEntry (tour : Permutation (TargetOrder p k)) (split : TourSuffix pairs tour path.chosen) :
          tour.val (next (position tour (.connector (Fin.last p)))) = label (.port path.chosen false) := by
        rw [← entry_after_terminal split short,position_label]
      exact (atEntry a.val asplit).trans (atEntry b.val bsplit).symm
    · have bounded := c.isLt
      have notLast : c.val ≠ p := fun h => atEnd (Fin.ext h)
      let i : Fin p := ⟨c.val,by omega⟩
      have same : i.castSucc=c := Fin.ext rfl
      rw [← same]
      exact (rowsA i).1.trans (rowsB i).1.symm
  | port i exit =>
    by_cases selected : i=path.chosen
    · subst i
      cases exit
      · exact asplit.live.2.1.trans bsplit.live.2.1.symm
      · exact asplit.live.2.2.2.trans bsplit.live.2.2.2.symm
    · have ac := asplit.closed i selected
      have bc := bsplit.closed i selected
      cases exit
      · exact ac.2.1.trans bc.2.1.symm
      · exact ac.2.2.2.trans bc.2.2.2.symm
  | exterior u =>
    obtain ⟨j,value⟩ := path.order.property.2 u
    have aAt : position a.val (.exterior u) = exteriorAddress j := by
      have role := aread j
      rw [value] at role
      rw [← role,position_roleAt]
    have bAt : position b.val (.exterior u) = exteriorAddress j := by
      have role := bread j
      rw [value] at role
      rw [← role,position_roleAt]
    rw [aAt,bAt]
    exact (exterior_successor path a.val short a.property.2 asplit aread j).trans
      (exterior_successor path b.val short b.property.2 bsplit bread j).symm

theorem decode_injective {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k) :
    Function.Injective (decode pairs outside room large) := by
  intro a b same
  let path := decode pairs outside room large a
  obtain ⟨aSplit,aRead⟩ := decode_spec pairs outside room large a
  have bSpec := decode_spec pairs outside room large b
  rw [← same] at bSpec
  have equal := same_successor pairs outside room large path a b aSplit bSpec.1 aRead bSpec.2
  have short : 2 ≤ TargetOrder p k := by omega
  apply Subtype.ext
  apply SelectorTraversal.rooted_reconstruction_unique short a.val b.val
    (a.property.2.trans b.property.2.symm)
  intro i j names
  let v := roleAt a.val i
  have left : position a.val v=i := position_roleAt a.val i
  have right : position b.val v=j :=
    b.val.property.1 _ _ ((position_label b.val v).trans ((label_roleAt a.val i).trans names))
  simpa only [left,right] using equal v

theorem encode_decode {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (tour : RootedTarget pairs outside large) :
    encode pairs outside room large (decode pairs outside room large tour) = tour :=
  decode_injective pairs outside room large (decode_encode pairs outside room large _)

noncomputable def targetWitnesses {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k) :
    WitnessEquiv (SourcePath pairs outside room) (RootedTarget pairs outside large) where
  encode := encode pairs outside room large
  decode := decode pairs outside room large
  decode_encode := decode_encode pairs outside room large
  encode_decode := encode_decode pairs outside room large

noncomputable def cycleWitnesses {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k)
    (large : 3 ≤ TargetOrder p k)
    (valid : ∀ i, ValidPair edges anchor (pairs i))
    (covers : ∀ pair, ValidPair edges anchor pair → ∃ j, pairs j=pair)
    (unique : Function.Injective pairs) :
    WitnessEquiv (AnchoredCycle edges anchor room) (RootedTarget pairs (exteriorArcs anchor edges) large) :=
  (sourceWitnesses pairs anchor edges room valid covers unique).symm.trans
    (targetWitnesses pairs (exteriorArcs anchor edges) room large)

theorem cycle_count {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k)
    (large : 3 ≤ TargetOrder p k)
    (valid : ∀ i, ValidPair edges anchor (pairs i))
    (covers : ∀ pair, ValidPair edges anchor pair → ∃ j, pairs j=pair)
    (unique : Function.Injective pairs)
    (source : Enumeration (AnchoredCycle edges anchor room))
    (target : Enumeration (RootedTarget pairs (exteriorArcs anchor edges) large)) :
    source.values.length=target.values.length := by
  classical
  letI : BEq (RootedTarget pairs (exteriorArcs anchor edges) large) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (RootedTarget pairs (exteriorArcs anchor edges) large) :=
    { eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _ }
  exact witness_count_eq (cycleWitnesses pairs anchor edges room large valid covers unique) source target

end NPFormal.SelectorBijection
