import WalkWords
import NPFormal.FiniteResolution
import NPFormal.TypedCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkRejection
open WalkPadding WalkWords

def impossible : CNF := ⟨0,[[]]⟩

def reject (g : WalkWords.Instance) (cyclic : Bool) (no : Solutions (boundedProblem cyclic) g → False) :
    WitnessEquiv (Solutions (boundedProblem cyclic) g) (Solutions satProblem impossible) :=
  FiniteResolution.empty no (fun w => by
    have bad := (PalomarBridge.satisfied_iff_all impossible w.val).mp w.property
    cases bad)

theorem false_minimum (target : CNF) (empty : Solutions satProblem target → False) : 1≤target.clauses.length := by
  by_cases none : target.clauses=[]
  · have witness : Solutions satProblem target := ⟨fun _ => false,
      (PalomarBridge.satisfied_iff_all target _).mpr (by simp [none])⟩
    exact False.elim (empty witness)
  · exact List.length_pos_iff.mpr none

theorem over_order (g : WalkWords.Instance) (cyclic : Bool) (large : g.n<minimum g cyclic)
    (w : Solutions (boundedProblem cyclic) g) : False :=
  Nat.not_le_of_lt large (Nat.le_trans w.property.1.1 w.property.1.2)

def groupSize (n : Nat) (group : Fin n → Fin n) (r : Fin n) : Nat :=
  ((List.finRange n).filter (fun i => group i == r)).length

structure ComponentCertificate (g : WalkWords.Instance) (cyclic : Bool) where
  group : Fin g.n → Fin g.n
  closed : ∀ a b,g.adjacent a b=true → group a=group b
  small : ∀ label,groupSize g.n group label<minimum g cyclic

theorem same_group (g : WalkWords.Instance) (group : Fin g.n → Fin g.n)
    (closed : ∀ a b,g.adjacent a b=true → group a=group b) (w : Walk g.n)
    (linear : SpanningLongestPath.Consecutive g.adjacent w.2) (positive : 0<w.1) (i : Fin w.1) :
    group (w.2 i)=group (w.2 ⟨0,positive⟩) := by
  have every (v : Nat) : ∀ h : v<w.1, group (w.2 ⟨v,h⟩)=group (w.2 ⟨0,positive⟩) := by
    induction v with
    | zero => intro _; rfl
    | succ k ih =>
      intro before
      let a : Fin w.1 := ⟨k,by omega⟩
      let b : Fin w.1 := ⟨k+1,before⟩
      exact (closed (w.2 a) (w.2 b) (linear a b rfl)).symm.trans (ih a.isLt)
  exact every i.val i.isLt

theorem too_small (g : WalkWords.Instance) (cyclic : Bool) (c : ComponentCertificate g cyclic)
    (w : Solutions (boundedProblem cyclic) g) : False := by
  have positive : 0<w.val.1 := by
    have low := w.property.1.1
    cases cyclic <;> simp [minimum] at low <;> omega
  let r := c.group (w.val.2 ⟨0,positive⟩)
  have unique : ((List.finRange w.val.1).map w.val.2).Nodup :=
    (List.nodup_finRange _).map _ (fun i j ne eq => ne (w.property.2.simple _ _ eq))
  have count := unique.length_le_of_subset (l₂:=(List.finRange g.n).filter (fun i => c.group i==r)) (by
    intro x member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact List.mem_filter.mpr ⟨List.mem_finRange _,beq_iff_eq.mpr (same_group g c.group c.closed w.val
      w.property.2.steps positive i)⟩)
  have bound : w.val.1≤groupSize g.n c.group r := by simpa only [groupSize,List.length_map,List.length_finRange] using count
  exact Nat.not_le_of_lt (c.small r) (Nat.le_trans w.property.1.1 bound)

structure ForestCertificate (g : WalkWords.Instance) where
  parent : Fin g.n → Fin g.n
  depth : Fin g.n → Nat
  edge : ∀ a b,g.adjacent a b=true → (parent a=b ∧ depth b<depth a) ∨ (parent b=a ∧ depth a<depth b)

def predecessor {n : Nat} (i : Fin n) : Fin n :=
  if live : i.val=0 then ⟨n-1,by have := i.isLt; omega⟩ else ⟨i.val-1,by have := i.isLt; omega⟩

theorem predecessor_next {n : Nat} (i : Fin n) : HamiltonianMatrix.next (predecessor i)=i := by
  apply Fin.ext
  by_cases zero : i.val=0
  · have size : n-1+1=n := by have := i.isLt; omega
    simp [HamiltonianMatrix.next,predecessor,zero,size]
  · have same : i.val-1+1=i.val := by omega
    simp [HamiltonianMatrix.next,predecessor,zero,same,Nat.mod_eq_of_lt i.isLt]

theorem neighbors_distinct {n : Nat} (large : 3≤n) (i : Fin n) : predecessor i≠HamiltonianMatrix.next i := by
  intro eq
  have values := congrArg Fin.val eq
  by_cases zero : i.val=0
  · simp [predecessor,HamiltonianMatrix.next,zero,Nat.mod_eq_of_lt (by omega : 1<n)] at values <;> omega
  · by_cases before : i.val+1<n
    · simp [predecessor,HamiltonianMatrix.next,zero,Nat.mod_eq_of_lt before] at values <;> omega
    · have ends : i.val+1=n := by have := i.isLt; omega
      simp [predecessor,HamiltonianMatrix.next,zero,ends] at values <;> omega

theorem deepest (n : Nat) (positive : 0<n) (f : Fin n → Nat) : ∃ i : Fin n,∀ j,f j≤f i := by
  let values := (List.finRange n).map f
  have first : f ⟨0,positive⟩∈values := List.mem_map.mpr ⟨⟨0,positive⟩,List.mem_finRange _,rfl⟩
  obtain ⟨m,maximal⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem first)
  have good := List.max?_eq_some_iff.mp maximal
  obtain ⟨i,_,eq⟩ := List.mem_map.mp good.1
  exact ⟨i,fun j => eq.symm ▸ good.2 _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)⟩

theorem forest_cycle (g : WalkWords.Instance) (c : ForestCertificate g) (w : Solutions SpanningLongestCycle.problem g) : False := by
  obtain ⟨large,_,_,simple,around,_⟩ := w.property
  obtain ⟨i,maximal⟩ := deepest w.val.1 (by omega) (fun j => c.depth (w.val.2 j))
  let before := predecessor i
  let after := HamiltonianMatrix.next i
  have arrived := around before
  have into : HamiltonianMatrix.next before=i := predecessor_next i
  rw [into] at arrived
  have inward := c.edge (w.val.2 before) (w.val.2 i) arrived
  have outward := c.edge (w.val.2 i) (w.val.2 after) (around i)
  have old := maximal before
  have new := maximal after
  have p : c.parent (w.val.2 i)=w.val.2 before := inward.elim (fun h => False.elim (Nat.not_lt_of_ge old h.2)) And.left
  have q : c.parent (w.val.2 i)=w.val.2 after := outward.elim And.left (fun h => False.elim (Nat.not_lt_of_ge new h.2))
  exact neighbors_distinct large i (simple before after (p.symm.trans q))

theorem forest_reject (g : WalkWords.Instance) (c : ForestCertificate g) (w : Solutions (boundedProblem true) g) : False :=
  forest_cycle g c ((sourceCycle.witnesses g).decode w)

end NPFormal.WalkRejection
