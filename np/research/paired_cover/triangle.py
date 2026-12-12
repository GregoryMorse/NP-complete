"""Specialize the existing finite graph proof to a three-slot decision block.

Keep the numbering, adjacency, threshold and graph-counting arguments shared.
Only a selected *literal* must agree with the decoder. Selecting the private
vertex need not encode a truth value uniquely. Run this module to inspect the
exact Lean input. The focused checker compiles it and audits its axioms.
"""

from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCES = ('research/dominating_set/SatDomination.lean', 'research/dominating_set/SatDominationSizes.lean')


def between(src, first, stop):
    if src.count(first) != 1 or src.count(stop) != 1:
        raise ValueError(f'expected unique Lean declarations {first}, {stop}')
    return src[src.index(first):src.index(stop)]


def generate():
    model, sizes = ((HERE.parents[1] / path).read_text(encoding='utf-8') for path in SOURCES)
    head = between(model, 'abbrev Variable', 'def bits ')
    inside = between(model, 'def inside ', 'theorem bounded_block ')
    guards = between(model, 'theorem state_covers ', 'theorem rigid ')
    tight = between(model, '  have card := isValid.1', '    exact (blockFacts i).2 countAt.symm d')
    forward = between(model, 'theorem eval_iff ', 'theorem recovers ')
    backward = between(model, 'theorem recovers ', '    have chosenSlot :')
    accounting = between(sizes, 'theorem block_edges ', 'end NPFormal.SatDomination')
    # Only the slot type and its stride change. Both sizes use the same
    # adjacency test (at least one endpoint must have index 0 or 1).
    def three(code):
        return re.sub(r'\b4\b', '3', code)

    return (HEADER + three(head + inside) + LOCAL + three(guards) + RIGID + tight +
            REPAIR + three(forward + backward) + CORRECT +
            three(accounting).replace('5*p.n +', '3*p.n +') + MINIMUM)


HEADER = """import DominationCosts
import PackingExample
import RelabelBlocks
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace NPFormal.DecisionTriangle
open FiniteRegions DominatingCover

"""

LOCAL = """
theorem full_block (w : Fin 3 → Bool) (alone : inside w 2) :
    1 ≤ card (List.finRange 3) w ∧
    (card (List.finRange 3) w=1 → ∀ d, d.val<2 → w d=true → d=slot (w 1)) := by
  constructor
  · obtain ⟨j,h,_⟩ := alone
    exact List.length_pos_iff_exists_mem.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,h⟩⟩
  intro one d small chosen
  by_cases on : w 1=true
  · have eq : d=1 := by
      apply Classical.byContradiction
      intro diff
      have low : 2≤card (List.finRange 3) w := by
        apply (show [d,1].Nodup by simp [diff]).length_le_of_subset
        intro j hj
        refine List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
        simp at hj
        rcases hj with rfl | rfl <;> assumption
      omega
    simp [slot,on,eq]
  · have diff : d≠1 := fun eq => on (eq ▸ chosen)
    have zero : d=0 := by omega
    simp [slot,on,zero]

"""

RIGID = """
theorem rigid (p : CNF) (w : Fin (order p) → Bool) (isValid : valid (output p) w) :
    (∀ i (d : Fin 3), d.val<2 → localWord p w i d=true → d=slot (decode p w i)) ∧
      (∀ j, w ((codec p).encode (.inr j))=false) := by
  have blockFacts i := full_block (localWord p w i) (free_inside p w isValid.2 i 2 (by decide))
"""

REPAIR = """    exact (blockFacts i).2 countAt.symm d
  · intro j
    exact zero_at _ _ zero j (List.mem_finRange j)

"""

CORRECT = """    have small : d.val<2 := atSlot ▸ slot_small l.positive
    have chosenSlot := states i d small selected'
    exact (satisfied_iff p _ j).mpr ⟨l,member,(eval_iff _ l).mpr
      (atSlot.trans (by simpa only [atVariable] using chosenSlot))⟩

def reduction : DecisionReduction satProblem problem where
  map p := output (ClauseFrontier.output p)
  correct p := by
    let q := ClauseFrontier.output p
    constructor
    · rintro ⟨s⟩
      exact ⟨⟨lift q s.val,builds q s.val ((ClauseFrontier.agree p _).mp s.property)⟩⟩
    · rintro ⟨w⟩
      exact ⟨⟨decode q w.val,(ClauseFrontier.agree p _).mpr (recovers q w.val w.property)⟩⟩

def blockEdges : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,2)]

"""

MINIMUM = """
/-- The two states must dominate the isolated block and a private
vertex must be present. Extra singleton states are permitted. -/
structure Template (n : Nat) where
  privateExists : 3≤n
  adj : Fin n → Fin n → Bool
  sym : ∀ i j,adj i j=adj j i
  states : ∀ i j : Fin n,j.val<2 → closed adj i j=true

theorem block_minimum {n : Nat} (b : Template n) :
    3≤n ∧ 3≤(FiniteGraphCounts.edges b.adj).length := by
  let f := Fin.castLE b.privateExists
  have unique : blockEdges.Nodup := by decide
  let embed := fun p : Fin 3 × Fin 3 => (f p.1,f p.2)
  have low : (blockEdges.map embed).Nodup := by
    refine unique.map _ ?_
    intro a c ne eq
    exact ne (Prod.ext (Fin.ext (congrArg (fun z : Fin n × Fin n => z.1.val) eq))
      (Fin.ext (congrArg (fun z : Fin n × Fin n => z.2.val) eq)))
  refine ⟨b.privateExists,low.length_le_of_subset ?_⟩
  intro edge member
  obtain ⟨⟨i,j⟩,mem,rfl⟩ := List.mem_map.mp member
  have less : (f i).val<(f j).val := ((block_edges i j).mp mem).1
  have small : (f i).val<2 := by
    have h : i.val<j.val := less
    change i.val<2
    omega
  have ne : f j≠f i := fun same => (Nat.ne_of_lt less) (congrArg Fin.val same.symm)
  have link : b.adj (f j) (f i)=true := by simpa [closed,ne] using b.states (f j) (f i) small
  exact List.mem_filter.mpr ⟨(PermutationMatrix.mem_pairs _ _ _).mpr less,(b.sym _ _).trans link⟩

theorem normalized_edges (p : CNF) :
    (FiniteGraphCounts.edges (reduction.map p).graph.adjacent).length =
      3*p.n + ClauseFrontier.occurrences (ClauseFrontier.rows p) := by
  apply (edge_count (ClauseFrontier.output p)).trans
  let t := ClauseFrontier.rows p
  change 3*p.n+((List.finRange t.length).map (fun j => (t.get j).eraseDups.length)).sum=_
  have eq (j : Fin t.length) : (t.get j).eraseDups=t.get j :=
    LocalTupleClauses.stable_dedup _ (ClauseFrontier.clean p _ (List.get_mem _ _))
  simp only [eq]
  have read : (List.finRange t.length).map t.get=t := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  exact congrArg (3*p.n+·) (congrArg List.sum
    ((List.map_map ..).symm.trans (congrArg (List.map List.length) read)))

theorem minimum (p : CNF) (ys : ClauseFrontier.Tape p.n) (cost : ClauseFrontier.Smaller (ClauseFrontier.rows p) ys)
    (sizes : Fin p.n → Nat) (blocks : ∀ i,Template (sizes i)) :
    (reduction.map p).graph.n ≤ mass (List.finRange p.n) sizes + ys.length ∧
    (FiniteGraphCounts.edges (reduction.map p).graph.adjacent).length ≤ mass (List.finRange p.n)
      (fun i => (FiniteGraphCounts.edges (blocks i).adj).length) + ClauseFrontier.occurrences ys := by
  have lo := mass_le (List.finRange p.n) (fun _ => 3) sizes (fun i _ => (blocks i).privateExists)
  have ed := mass_le (List.finRange p.n) (fun _ => 3)
    (fun i => (FiniteGraphCounts.edges (blocks i).adj).length) (fun i _ => (block_minimum (blocks i)).2)
  simp only [mass_const,List.length_finRange] at lo ed
  rw [Nat.mul_comm] at lo
  exact ⟨Nat.add_le_add lo cost.count,
    Nat.le_trans (Nat.le_of_eq (normalized_edges p)) (Nat.add_le_add ed cost.mass)⟩

end NPFormal.DecisionTriangle
"""


if __name__ == '__main__':
    print(generate(), end='')
