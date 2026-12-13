import TableWitness
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

def cost (d : Nat) := d*d+d*(d-1)/2

structure Size where
  vars : Nat
  domain : Nat
  constraints : Nat
  incidence : Nat
  tuples : Nat
  cells : Nat

def Size.le (a b : Size) := a.vars≤b.vars ∧ a.domain≤b.domain ∧ a.constraints≤b.constraints ∧
  a.incidence≤b.incidence ∧ a.tuples≤b.tuples ∧ a.cells≤b.cells

def measure (z : Instance) : Size :=
  ⟨z.n,((List.finRange z.n).map fun i => (z.domain i).length).sum,z.tables.length,
   (z.tables.map fun t => t.scope.length).sum,(z.tables.map fun t => t.tuples.length).sum,
   (z.tables.map fun t => t.scope.length*t.tuples.length).sum⟩

def sum {n : Nat} (f : Fin n → Nat) := ((List.finRange n).map f).sum

theorem distribute {A : Type} (xs : List A) (f : A → Nat) (k : Nat) :
    (xs.map (fun x => k*f x)).sum=k*(xs.map f).sum := by
  induction xs <;> simp_all [Nat.mul_add]

theorem flatten {A B : Type} (xs : List A) (f : A → List B) (g : B → Nat) :
    ((xs.flatMap f).map g).sum=(xs.map fun i => ((f i).map g).sum).sum := by
  induction xs <;> simp_all [List.sum_append_nat]

variable (p : CNF) (c : Nat)

def shape (b labels tuples : Nat) : Size :=
  let fixed := small p c
  let d := sum (width p c)
  ⟨p.n+b+(large p c).length,2*(p.n+b)+labels,
    fixed.length+d,(fixed.map List.length).sum+2*d,
    (fixed.map fun r => 2^r.length-1).sum+tuples,
    (fixed.map fun r => r.length*(2^r.length-1)).sum+2*tuples⟩

def model (b : Nat) (copies : Idx p c → Nat) :=
  shape p c b (sum fun i => width p c i*copies i) (sum fun i => copies i*cost (width p c i))

namespace Plan
variable {p : CNF} {c : Nat} (a : Plan p c)

theorem domains :
    ((List.finRange a.total).map fun i => (a.dom i).length).sum=2*a.base+sum a.size := by
  have split : List.finRange a.total =
      (List.finRange a.base).map (fun i => i.castAdd (large p c).length) ++
      (List.finRange (large p c).length).map a.center := by
    change List.ofFn (fun i : Fin (a.base+(large p c).length) => i)=_
    rw [List.ofFn_add]
    simp only [List.finRange,List.map_ofFn,Function.comp_def]
    rfl
  rw [split,List.map_append,List.sum_append_nat]
  simp [List.map_map,Function.comp_def,dom,center,sum,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem blockRows (i : Idx p c) :
    ((a.block i).map fun t => t.tuples.length).sum=a.copies i*cost (width p c i) := by
  simpa only [block,List.map_map,Function.comp_def,port,List.length_map,cost] using
    (tally (d:=width p c i) (a.pos i))

theorem blockCells (i : Idx p c) :
    ((a.block i).map fun t => t.scope.length*t.tuples.length).sum=2*(a.copies i*cost (width p c i)) := by
  rw [← blockRows,← distribute]
  simp only [block,List.map_map,Function.comp_def,port,List.length_cons,List.length_nil]

theorem measured : measure a.emit=model p c a.free a.copies := by
  have short (r : List (Literal p.n)) := (direct_shape a.orig r).1
  have rows (r : List (Literal p.n)) := (direct_shape a.orig r).2.1
  have ar (i : Idx p c) : ((a.block i).map fun t => t.scope.length).sum=2*width p c i := by
    simp [block,List.map_map,Function.comp_def,port,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  have count (i : Idx p c) : (a.block i).length=width p c i := by simp [block]
  unfold measure model shape
  simp only [emit,domains,List.map_append,List.sum_append_nat,List.length_append,
    List.length_map,List.length_flatMap,flatten,ar,blockRows,blockCells,count,
    List.map_map,Function.comp_def,short,rows,distribute,sum]
end Plan

end ClauseTables
