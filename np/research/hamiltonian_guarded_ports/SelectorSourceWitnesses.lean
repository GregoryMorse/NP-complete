import SelectorSourceCycle
import NPFormal.Witness

namespace NPFormal.SelectorSourceWitnesses

open SelectorSource SelectorPathDecode SelectorSourceCycle
open PermutationMatrix HamiltonianMatrix TraversalNeighbors

private theorem position_away {k : Nat} (anchor : Fin (k+1)) (word : Permutation (k+1))
    (root : word.val 0=anchor) (i : Fin k) : word.val i.succ ≠ anchor := by
  intro same
  have equality := congrArg Fin.val (word.property.1 _ _ (same.trans root.symm))
  change i.val+1=0 at equality
  omega

/-- Drop the rooted anchor and pack the remaining labels in their cycle order. -/
def unanchoredOrder {k : Nat} (anchor : Fin (k+1)) (word : Permutation (k+1))
    (root : word.val 0=anchor) : Permutation k := by
  let read := fun i : Fin k => pack anchor (word.val i.succ) (position_away anchor word root i)
  have read_expanded (i : Fin k) : expand anchor (read i) = word.val i.succ :=
    expand_pack anchor _ _
  refine ⟨read,?_,?_⟩
  · intro i j equality
    have atSame := (read_expanded i).symm.trans ((congrArg (expand anchor) equality).trans (read_expanded j))
    have index := congrArg Fin.val (word.property.1 _ _ atSame)
    change i.val+1=j.val+1 at index
    exact Fin.ext (by omega)
  · intro u
    obtain ⟨atU,appears⟩ := word.property.2 (expand anchor u)
    cases atU using Fin.cases with
    | zero => exact (expand_away anchor u (appears.symm.trans root)).elim
    | succ i =>
      have named : expand anchor (read i) = expand anchor u := (read_expanded i).trans appears
      have asSubtype : (⟨expand anchor (read i),expand_away anchor (read i)⟩ : {v // v ≠ anchor}) =
          ⟨expand anchor u,expand_away anchor u⟩ := Subtype.ext named
      have packed := congrArg (fun v : {v // v ≠ anchor} => pack anchor v.val v.property) asSubtype
      exact ⟨i,by simpa only [pack_expand] using packed⟩

@[simp] theorem unanchoredOrder_expands {k : Nat} (anchor : Fin (k+1))
    (word : Permutation (k+1)) (root : word.val 0=anchor) (i : Fin k) :
    expand anchor ((unanchoredOrder anchor word root).val i) = word.val i.succ :=
  expand_pack anchor (word.val i.succ) (position_away anchor word root i)

theorem anchored_unanchored {k : Nat} (anchor : Fin (k+1))
    (word : Permutation (k+1)) (root : word.val 0=anchor) :
    anchoredOrder anchor (unanchoredOrder anchor word root) = word := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => exact root.symm
  | succ i => exact unanchoredOrder_expands anchor word root i

theorem unanchored_anchored {k : Nat} (anchor : Fin (k+1)) (word : Permutation k) :
    unanchoredOrder anchor (anchoredOrder anchor word) (anchoredOrder_zero anchor word) = word := by
  apply Subtype.ext
  funext i
  exact pack_expand anchor (word.val i)

private theorem next_of_succ_indices {n : Nat} (i j : Fin n) (successor : j.val=i.val+1) :
    next i.succ = j.succ := by
  apply Fin.ext
  change (i.val+1+1)%(n+1)=j.val+1
  rw [← successor]
  exact Nat.mod_eq_of_lt (by have := j.isLt; omega)

private theorem last_step {n : Nat} (short : 2 ≤ n) : next (last n short) = zero n short := by
  apply Fin.ext
  change (n-1+1)%n=0
  rw [show n-1+1=n by omega, Nat.mod_self]

/-- Every rooted and oriented source cycle names a path if the pair table
    contains each valid ordered pair at the anchor. -/
noncomputable def cyclePath {p k : Nat} (pairs : Fin p → Fin k × Fin k) (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k)
    (covers : ∀ pair, ValidPair edges anchor pair → ∃ j, pairs j=pair)
    (cycle : AnchoredCycle edges anchor room) : SourcePath pairs (exteriorArcs anchor edges) room := by
  have short : 2 ≤ k+1 := by omega
  let word := unanchoredOrder anchor cycle.val cycle.property.2.1
  let ends := (word.val (zero k room),word.val (last k room))
  have start : expand anchor ends.1 = cycle.val.val (first (k+1) short) :=
    unanchoredOrder_expands anchor cycle.val cycle.property.2.1 (zero k room)
  have finish : expand anchor ends.2 = cycle.val.val (last (k+1) short) := by
    have index : (last k room).succ=last (k+1) short := Fin.ext (by change k-1+1=k+1-1; omega)
    exact (unanchoredOrder_expands anchor cycle.val cycle.property.2.1 (last k room)).trans
      (congrArg cycle.val.val index)
  have legitimate : ValidPair edges anchor ends := by
    refine ⟨?_,?_,?_⟩
    · have step := cycle.property.1 (zero (k+1) short)
      rwa [next_zero short, cycle.property.2.1, ← start] at step
    · have step := cycle.property.1 (last (k+1) short)
      rwa [last_step short, cycle.property.2.1, ← finish] at step
    · rw [start,finish]
      exact cycle.property.2.2
  let choice := Classical.choose (covers ends legitimate)
  have pair_eq := Classical.choose_spec (covers ends legitimate)
  refine ⟨choice,word,(congrArg Prod.fst pair_eq).symm,(congrArg Prod.snd pair_eq).symm,?_⟩
  intro i j successor
  have step := cycle.property.1 i.succ
  rw [next_of_succ_indices i j successor] at step
  apply (exterior_mem anchor edges _ _).mpr
  have named (s : Fin k) : expand anchor (word.val s) = cycle.val.val s.succ :=
    unanchoredOrder_expands anchor cycle.val cycle.property.2.1 s
  rw [named i,named j]
  exact of_decide_eq_true step

theorem cyclePath_order {p k : Nat} (pairs : Fin p → Fin k × Fin k) (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k)
    (covers : ∀ pair, ValidPair edges anchor pair → ∃ j, pairs j=pair)
    (cycle : AnchoredCycle edges anchor room) :
    (cyclePath pairs anchor edges room covers cycle).order =
      unanchoredOrder anchor cycle.val cycle.property.2.1 := rfl

noncomputable def sourceWitnesses {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k)
    (valid : ∀ i, ValidPair edges anchor (pairs i))
    (covers : ∀ pair, ValidPair edges anchor pair → ∃ j, pairs j=pair)
    (unique : Function.Injective pairs) :
    WitnessEquiv (SourcePath pairs (exteriorArcs anchor edges) room) (AnchoredCycle edges anchor room) where
  encode path := restoreAnchor pairs anchor edges room path (valid path.chosen)
  decode := cyclePath pairs anchor edges room covers
  decode_encode path := by
    let restored := restoreAnchor pairs anchor edges room path (valid path.chosen)
    let returned := cyclePath pairs anchor edges room covers restored
    have sameOrder : returned.order=path.order := by
      change (cyclePath pairs anchor edges room covers restored).order = path.order
      rw [cyclePath_order]
      exact unanchored_anchored anchor path.order
    have endpoints (w : SourcePath pairs (exteriorArcs anchor edges) room) :
        (w.order.val (zero k room),w.order.val (last k room))=pairs w.chosen :=
      Prod.ext w.first_vertex w.last_vertex
    have samePair : pairs returned.chosen=pairs path.chosen := by
      rw [← endpoints returned, sameOrder, endpoints path]
    exact sourcePath_ext (unique samePair) sameOrder
  encode_decode cycle := by
    apply Subtype.ext
    change anchoredOrder anchor (cyclePath pairs anchor edges room covers cycle).order = cycle.val
    rw [cyclePath_order]
    exact anchored_unanchored anchor cycle.val cycle.property.2.1

end NPFormal.SelectorSourceWitnesses
