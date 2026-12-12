import Plan
import DeletionCycleGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace DeletionChoices
open NPFormal.DeletionCycleSearch NPFormal.DeletionCycleGraph

def family : Kind → Family
  | .directedArc | .directedVertex => .directed
  | .forest => .forest
  | .odd => .odd

open NPFormal.DeletionBoundedSearch

/-- Defer sorting until after the search so small certificates can be
reduced by the kernel without evaluating a well-founded merge sort. -/
def unsorted {n m : Nat} (out : Neighbors n m) (k : Kind) (j : Task n m) :
    Step (Task n m) (List (Fin (slots n m k))) :=
  ⟨(expand out k j).children, (expand out k j).hit.map (fun _ => support j.1 j.2 k)⟩

def orderRow {s : Nat} (row : List (Fin s)) :=
  row.mergeSort (fun a b => decide (a ≤ b))

theorem eq_scan {n m : Nat} (out : Neighbors n m) (k : Kind) (fuel : Nat)
    (jobs : List (Task n m)) :
    scan (expand out k) fuel jobs =
      (scan (unsorted out k) fuel jobs).map (List.map orderRow) := by
  induction fuel generalizing jobs with
  | zero => cases jobs <;> rfl
  | succ f ih =>
    cases jobs with
    | nil => rfl
    | cons j rest =>
      rw [scan,scan,ih]
      rw [show (unsorted out k j).children = (expand out k j).children from rfl]
      cases scan (unsorted out k) f ((expand out k j).children ++ rest) with
      | none => rfl
      | some rs =>
        have same : ((expand out k j).hit.map (fun _ => support j.1 j.2 k)).toList.map orderRow =
            (expand out k j).hit.toList := by
          rcases j with ⟨p,h⟩
          unfold expand
          dsimp only
          split <;> split <;> rfl
        rw [show (unsorted out k j).hit = (expand out k j).hit.map (fun _ => support j.1 j.2 k) from rfl]
        simp only [Option.map_some,List.map_append,same]

def table {n : Nat} (k : Kind) (es : Edges n) :=
  scan (unsorted (adjacency k es) k) (limit n es.length) (seeds (adjacency k es))

def acceptsOne {n : Nat} (k : Kind) (es : Edges n) (r : Nat) : Bool :=
  match table k es with
  | none => false
  | some rows =>
      !rows.isEmpty && decide (r ≤ slots n es.length k) &&
        (List.finRange (slots n es.length k)).all fun i =>
          (rows.all fun row => row.contains i) == decide (i.val < r)

theorem one_spec {n : Nat} (k : Kind) (es : Edges n) (r : Nat) (ok : acceptsOne k es r) :
    (∃ row, Eligible (adjacency k es) k row) ∧ r ≤ slots n es.length k ∧
    ∀ i : Fin (slots n es.length k), (∀ row, Eligible (adjacency k es) k row → i ∈ row) ↔ i.val < r := by
  unfold acceptsOne at ok
  cases result : table k es with
  | none => simp [result] at ok
  | some rows =>
    have done : rawRows k es = some (rows.map orderRow) := by
      unfold rawRows enumerate
      rw [eq_scan]
      exact congrArg (Option.map (List.map orderRow)) result
    simp [result,List.all_eq_true] at ok
    obtain ⟨⟨nonempty,bound⟩,hits⟩ := ok
    refine ⟨?_,bound,?_⟩
    · cases rows with
      | nil => simp at nonempty
      | cons x _ => exact ⟨orderRow x,(raw_complete k es done _).mp List.mem_cons_self⟩
    · intro i
      simp only [← raw_complete k es done,List.forall_mem_map]
      have mem (row : List (Fin (slots n es.length k))) : i ∈ orderRow row ↔ i ∈ row :=
        (List.mergeSort_perm _ _).mem_iff
      simp only [mem]
      have h := congrArg (· = true) (hits i)
      simpa [List.all_eq_true] using h

structure Part where
  n : Nat
  es : Edges n

def cycle2 : Part := ⟨2,[(0,1),(1,0)]⟩
def diamond : Part := ⟨4,[(0,1),(0,2),(0,3),(1,2),(1,3)]⟩
def fork4 : Part := ⟨6,[(0,1),(0,4),(0,5),(1,2),(2,3),(3,4),(3,5)]⟩
def fork8 : Part := ⟨10,[(0,1),(0,8),(0,9),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(7,9)]⟩

def gadget (k : Kind) : Nat → Part
  | 2 => if directed k then cycle2 else diamond
  | 3 => if directed k then ⟨3,[(0,1),(1,2),(2,0)]⟩ else ⟨3,[(0,1),(0,2),(1,2)]⟩
  | 4 => if directed k then ⟨4,[(0,1),(1,2),(2,3),(3,0)]⟩
         else if k = .odd then fork4 else ⟨4,[(0,1),(0,3),(1,2),(2,3)]⟩
  | 8 => if directed k then ⟨8,[(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0)]⟩
         else if k = .odd then fork8 else ⟨8,[(0,1),(0,7),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7)]⟩
  | _ => ⟨0,[]⟩

theorem concrete (k : Kind) (r : Nat) (ok : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8) :
    acceptsOne k (gadget k r).es r = true ∧
    (gadget k r).n = due (family k) false r ∧
    (gadget k r).es.length = due (family k) true r := by
  rcases ok with rfl | rfl | rfl | rfl <;> cases k <;> decide +kernel

theorem realizes (k : Kind) (a : Nat) (s : Bool) (r : Nat) (mem : r ∈ plan (family k) a s) :
    let p := gadget k r
    p.n = due (family k) false r ∧ p.es.length = due (family k) true r ∧
    (∃ row, Eligible (adjacency k p.es) k row) ∧ r ≤ slots p.n p.es.length k ∧
    ∀ i : Fin (slots p.n p.es.length k),
      (∀ row, Eligible (adjacency k p.es) k row → i ∈ row) ↔ i.val < r := by
  obtain ⟨cert,v,m⟩ := concrete k r ((sharp (family k) false a s).2.2 r mem)
  exact ⟨v,m,one_spec k _ r cert⟩

end DeletionChoices
