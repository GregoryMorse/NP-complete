import DeletionWarshall
import DeletionClauseLogic
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionWarshallCircuit
open DeletionLogic DeletionWarshall GadgetSubstitution

abbrev Wires {m : Nat} (s : State m) (n : Nat) := Matrix n (Wire s.N)

def read {m n : Nat} (s : State m) (r : Wires s n) (w : Fin m → Bool) : Matrix n Bool :=
  fun i j => (r i j).eval (s.values w)

def carry {m n : Nat} {s t : State m} (h : Keeps s t) (r : Wires s n) : Wires t n :=
  fun i j => h.wire (r i j)

theorem carry_read {m n : Nat} {s t : State m} (h : Keeps s t) (r : Wires s n) (w : Fin m → Bool) :
    read t (carry h r) w=read s r w := by
  funext i j
  exact h.eval (r i j) w

def put {A : Type} {n : Nat} (r : Matrix n A) (ij : Fin n × Fin n) (value : A) : Matrix n A :=
  fun i j => if (i,j)=ij then value else r i j

theorem read_put {m n : Nat} (s : State m) (r : Wires s n) (ij : Fin n × Fin n) (l : Wire s.N)
    (w : Fin m → Bool) :
    read s (put r ij l) w=put (read s r w) ij (l.eval (s.values w)) := by
  funext i j
  by_cases same : (i,j)=ij <;> simp [put,read,same]

structure Compiled {m : Nat} (s : State m) (n : Nat) (spec : (Fin m → Bool) → Matrix n Bool) where
  state : State m
  keeps : Keeps s state
  matrix : Wires state n
  guard_eq : state.valid=s.valid
  values : ∀ w,read state matrix w=spec w

def cell {m n : Nat} (s : State m) (r : Wires s n) (k i j : Fin n) :
    Result s (fun w => step (read s r w) k i j) := by
  let meet := calculate s .conj (r i k) (r k j)
  let result := calculate meet.state .disj (meet.kept.wire (r i j)) meet.bit
  refine ⟨result.state,meet.kept.trans result.kept,result.bit,result.guard_eq.trans meet.guard_eq,?_⟩
  intro w
  rw [result.bit_correct,meet.kept.eval,meet.bit_correct]
  rfl

def fill {n : Nat} (next current : Matrix n Bool) : List (Fin n × Fin n) → Matrix n Bool
  | [] => current
  | ij::rest => fill next (put current ij (next ij.1 ij.2)) rest

theorem fill_entry {n : Nat} (next current : Matrix n Bool) (cs : List (Fin n × Fin n)) (i j : Fin n) :
    fill next current cs i j=if (i,j)∈cs then next i j else current i j := by
  induction cs generalizing current with
  | nil => simp [fill]
  | cons pair rest ih =>
    rw [fill,ih]
    by_cases later : (i,j)∈rest
    · simp [later]
    · by_cases now : (i,j)=pair
      · subst pair
        simp [put,later]
      · simp [put,now,later]

def cells (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))

theorem member_cells {n : Nat} (i j : Fin n) : (i,j)∈cells n :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩

def fillCircuit {m n : Nat} (s : State m) (old out : Wires s n) (k : Fin n) (cs : List (Fin n × Fin n)) :
    Compiled s n (fun w => fill (step (read s old w) k) (read s out w) cs) :=
  match cs with
  | [] => ⟨s,Keeps.same s,out,rfl,fun _ => rfl⟩
  | ij::rest => by
    let bit := cell s old k ij.1 ij.2
    let next := put (carry bit.kept out) ij bit.bit
    let done := fillCircuit bit.state (carry bit.kept old) next k rest
    refine ⟨done.state,bit.kept.trans done.keeps,done.matrix,done.guard_eq.trans bit.guard_eq,?_⟩
    intro w
    rw [done.values]
    change fill (step (read bit.state (carry bit.kept old) w) k)
      (read bit.state (put (carry bit.kept out) ij bit.bit) w) rest=_
    rw [read_put,carry_read,carry_read,bit.bit_correct]
    rfl
termination_by cs.length

def phase {m n : Nat} (s : State m) (old : Wires s n) (k : Fin n) :
    Compiled s n (fun w => step (read s old w) k) := by
  let r := fillCircuit s old old k (cells n)
  refine ⟨r.state,r.keeps,r.matrix,r.guard_eq,?_⟩
  intro w
  rw [r.values]
  funext i j
  rw [fill_entry,ite_eq_left (member_cells i j)]

def close {m n : Nat} (s : State m) (base : Wires s n) (ps : List (Fin n)) :
    Compiled s n (fun w => run (read s base w) ps) :=
  match ps with
  | [] => ⟨s,Keeps.same s,base,rfl,fun _ => rfl⟩
  | k::rest => by
    let p := phase s base k
    let tail := close p.state p.matrix rest
    refine ⟨tail.state,p.keeps.trans tail.keeps,tail.matrix,tail.guard_eq.trans p.guard_eq,?_⟩
    intro w
    rw [tail.values,p.values,run]

def diagonalRows {m n : Nat} (s : State m) (r : Wires s n) : Formula (Fin s.N) :=
  (List.finRange n).map (fun i => [(r i i).neg])

theorem diagonal_truth {m n : Nat} (s : State m) (r : Wires s n) (w : Fin m → Bool) :
    evaluate .cnf (diagonalRows s r) (s.values w)=true ↔ ∀ i,read s r w i i=false := by
  simp [diagonalRows,evaluate,rowTruth,List.all_eq_true,Function.comp_def,read]

def preventCycles {m n : Nat} (s : State m) (r : Wires s n) : State m :=
  constrain s (DeletionClauseLogic.normalize s.zero (diagonalRows s r))

theorem prevent_truth {m n : Nat} (s : State m) (r : Wires s n) (w : Fin m → Bool) :
    (preventCycles s r).valid w=true ↔ s.valid w=true ∧ (∀ i,read s r w i i=false) := by
  rw [preventCycles,constrain_truth,
    DeletionClauseLogic.normalized_truth _ _ _ (s.zero_eval w),Bool.and_eq_true,diagonal_truth]

end NPFormal.DeletionWarshallCircuit
