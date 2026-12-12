import SelectorPathDecode

namespace NPFormal.SelectorSourceCycle

open SelectorSuffix SelectorSource SelectorPathDecode
open PermutationMatrix HamiltonianMatrix

def undirectedArc {n : Nat} (edges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  decide ((u,v) ∈ edges ∨ (v,u) ∈ edges)

def ValidPair {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (anchor : Fin (k+1)) (pair : Fin k × Fin k) : Prop :=
  undirectedArc edges anchor (expand anchor pair.1) = true ∧
  undirectedArc edges (expand anchor pair.2) anchor = true ∧
  (expand anchor pair.1).val < (expand anchor pair.2).val

abbrev AnchoredCycle {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (anchor : Fin (k+1)) (room : 2 ≤ k) :=
  {cycle : Permutation (k+1) // Traversal (undirectedArc edges) cycle.val ∧
    cycle.val (zero (k+1) (by omega)) = anchor ∧
    (cycle.val (first (k+1) (by omega))).val < (cycle.val (last (k+1) (by omega))).val}

private theorem expand_injective {k : Nat} (anchor : Fin (k+1)) :
    Function.Injective (expand anchor) := by
  intro u v equality
  have asSubtype : (⟨expand anchor u, expand_away anchor u⟩ : {x // x ≠ anchor}) =
      ⟨expand anchor v, expand_away anchor v⟩ := Subtype.ext equality
  simpa only [pack_expand] using
    congrArg (fun x : {x // x ≠ anchor} => pack anchor x.val x.property) asSubtype

def anchoredOrder {k : Nat} (anchor : Fin (k+1)) (word : Permutation k) :
    Permutation (k+1) := by
  let expandOrder : Fin (k+1) → Fin (k+1) :=
    Fin.cases anchor (fun i => expand anchor (word.val i))
  refine ⟨expandOrder,?_,?_⟩
  · intro i j equality
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (expand_away anchor _ equality.symm).elim
    · exact (expand_away anchor _ equality).elim
    · have eq := word.property.1 _ _ (expand_injective anchor equality)
      exact congrArg Fin.succ eq
  · intro x
    by_cases same : x=anchor
    · exact ⟨0,same.symm⟩
    · obtain ⟨i,name⟩ := word.property.2 (pack anchor x same)
      refine ⟨i.succ,?_⟩
      change expand anchor (word.val i) = x
      rw [name,expand_pack]

@[simp] theorem anchoredOrder_zero {k : Nat} (anchor : Fin (k+1)) (word : Permutation k) :
    (anchoredOrder anchor word).val 0 = anchor := rfl

@[simp] theorem anchoredOrder_succ {k : Nat} (anchor : Fin (k+1)) (word : Permutation k) (i : Fin k) :
    (anchoredOrder anchor word).val i.succ = expand anchor (word.val i) := rfl

/-- Restore the anchor and keep the orientation selected by the ordered pair. -/
def restoreAnchor {p k : Nat} (pairs : Fin p → Fin k × Fin k) (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k)
    (path : SourcePath pairs (exteriorArcs anchor edges) room)
    (pairValid : ValidPair edges anchor (pairs path.chosen)) : AnchoredCycle edges anchor room := by
  have short : 2 ≤ k+1 := by omega
  refine ⟨anchoredOrder anchor path.order,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      have step : next (0 : Fin (k+1)) = (zero k room).succ := by
        change next (zero (k+1) short) = (zero k room).succ
        rw [TraversalNeighbors.next_zero short]
        rfl
      rw [step, anchoredOrder_zero, anchoredOrder_succ, path.first_vertex]
      exact pairValid.1
    | succ i =>
      by_cases inside : i.val+1<k
      · let j : Fin k := ⟨i.val+1,inside⟩
        have atNext : next i.succ = j.succ := by
          apply Fin.ext
          change (i.val+1+1)%(k+1)=i.val+1+1
          exact Nat.mod_eq_of_lt (by omega)
        rw [atNext, anchoredOrder_succ, anchoredOrder_succ]
        exact decide_eq_true ((exterior_mem anchor edges _ _).mp (path.consecutive i j rfl))
      · have idx := i.isLt
        have atLast : i = last k room := Fin.ext (by change i.val=k-1; omega)
        have wrap : next i.succ = 0 := by
          apply Fin.ext
          change (i.val+1+1)%(k+1) = 0
          rw [show i.val+1+1=k+1 by omega, Nat.mod_self]
        rw [wrap, anchoredOrder_zero, anchoredOrder_succ, atLast, path.last_vertex]
        exact pairValid.2.1
  · rfl
  · have firstIndex : first (k+1) short = (zero k room).succ := rfl
    have lastIndex : last (k+1) short = (last k room).succ := Fin.ext (by change k+1-1=(k-1)+1; omega)
    rw [firstIndex,lastIndex,anchoredOrder_succ,anchoredOrder_succ,path.first_vertex,path.last_vertex]
    exact pairValid.2.2

noncomputable def decodeCycle {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k)
    (large : 3 ≤ TargetOrder p k)
    (validPairs : ∀ i, ValidPair edges anchor (pairs i))
    (target : RootedTarget pairs (exteriorArcs anchor edges) large) : AnchoredCycle edges anchor room :=
  let path := decode pairs (exteriorArcs anchor edges) room large target
  restoreAnchor pairs anchor edges room path (validPairs path.chosen)

end NPFormal.SelectorSourceCycle
