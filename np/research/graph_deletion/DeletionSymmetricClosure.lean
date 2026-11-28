import DeletionDirectedShape
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionSymmetricClosure
open DeletionLogic DeletionWarshall DeletionWarshallCircuit GadgetSubstitution

def reflect {n : Nat} {A : Type} (upper : Matrix n A) (onDiagonal : A) : Matrix n A :=
  fun a b => if a<b then upper a b else if b<a then upper b a else onDiagonal

structure Symmetric {n : Nat} (r : Matrix n Bool) : Prop where
  flip : ∀ a b,r a b=r b a
  diagonal : ∀ a,r a a=true

theorem reflect_truth {n m : Nat} (s : State m) (r : Wires s n) (w : Fin m → Bool) :
    read s (reflect r s.zero.neg) w=reflect (read s r w) true := by
  funext a b
  unfold reflect DeletionWarshallCircuit.read
  by_cases first : a<b <;> by_cases back : b<a <;> simp [first,back]

theorem reflect_complete {n : Nat} (r : Matrix n Bool) (h : Symmetric r) :
    reflect r true=r := by
  funext a b
  unfold reflect
  by_cases first : a<b
  · simp [first]
  · by_cases back : b<a
    · simp [first,back,h.flip b a]
    · have eq : a=b := Fin.ext (by
        change ¬a.val<b.val at first
        change ¬b.val<a.val at back
        omega)
      subst b
      simp [h.diagonal]

theorem step_symmetric {n : Nat} (r : Matrix n Bool) (h : Symmetric r) (p : Fin n) :
    Symmetric (step r p) := by
  constructor
  · intro a b
    unfold step
    rw [h.flip a b,h.flip a p,h.flip p b,Bool.and_comm]
  · intro a
    simp [step,h.diagonal]

def upperCells (n : Nat) : List (Fin n × Fin n) :=
  (cells n).filter (fun e => decide (e.1<e.2))

theorem upper_member {n : Nat} (i j : Fin n) : (i,j)∈upperCells n ↔ i<j := by
  simp [upperCells,member_cells]

theorem upper_succ (n : Nat) :
    upperCells (n+1)=(List.finRange n).map (fun j => (0,j.succ)) ++
      (upperCells n).map (fun e => (e.1.succ,e.2.succ)) := by
  let row {q : Nat} (i : Fin q) :=
    ((List.finRange q).map (fun j => (i,j))).filter (fun e => decide (e.1<e.2))
  have list (q : Nat) : upperCells q=(List.finRange q).flatMap row := by
    simp only [upperCells,cells,List.filter_flatMap,row]
  have keep (xs : List (Fin n)) : xs.filter (fun _ => true)=xs := by
    induction xs with
    | nil => rfl
    | cons x rest ih => simp [ih]
  have zero : row (0 : Fin (n+1))=(List.finRange n).map (fun j => (0,j.succ)) := by
    simp [row,List.finRange_succ,List.map_map,List.filter_map,Function.comp_def,Fin.lt_def,keep]
  have next (i : Fin n) : row i.succ=(row i).map (fun e => (e.1.succ,e.2.succ)) := by
    simp [row,List.finRange_succ,List.map_map,List.filter_map,Function.comp_def,Fin.lt_def]
  rw [list (n+1),List.finRange_succ,List.flatMap_cons,zero,list n,List.map_flatMap,List.flatMap_map]
  simp only [next]

theorem upper_count (n : Nat) : 2*(upperCells n).length=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [upper_succ,List.length_append,List.length_map,List.length_map,List.length_finRange,Nat.mul_add,ih]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem fill_reflect {n : Nat} (new old : Matrix n Bool) (h : Symmetric new) :
    reflect (fill new old (upperCells n)) true=new := by
  funext a b
  unfold reflect
  by_cases first : a<b
  · rw [ite_eq_left first,fill_entry,ite_eq_left ((upper_member a b).mpr first)]
  · by_cases back : b<a
    · rw [ite_eq_right first,ite_eq_left back,fill_entry,ite_eq_left ((upper_member b a).mpr back),h.flip b a]
    · have same : a=b := Fin.ext (by
        change ¬a.val<b.val at first
        change ¬b.val<a.val at back
        omega)
      subst b
      simp [h.diagonal]

def phase {n m : Nat} (s : State m) (r : Wires s n) (p : Fin n)
    (symm : ∀ w,Symmetric (read s r w)) : Compiled s n (fun w => step (read s r w) p) := by
  let changed := fillCircuit s r r p (upperCells n)
  refine ⟨changed.state,changed.keeps,reflect changed.matrix changed.state.zero.neg,changed.guard_eq,?_⟩
  intro w
  rw [reflect_truth,changed.values]
  exact fill_reflect _ _ (step_symmetric _ (symm w) p)

def close {n m : Nat} (s : State m) (r : Wires s n) (symm : ∀ w,Symmetric (read s r w))
    (pivots : List (Fin n)) : Compiled s n (fun w => run (read s r w) pivots) :=
  match pivots with
  | [] => ⟨s,Keeps.same s,r,rfl,fun _ => rfl⟩
  | p::rest => by
    let first := phase s r p symm
    have proof (w : Fin m → Bool) : Symmetric (read first.state first.matrix w) := by
      rw [first.values]
      exact step_symmetric _ (symm w) p
    let tail := close first.state first.matrix proof rest
    refine ⟨tail.state,first.keeps.trans tail.keeps,tail.matrix,tail.guard_eq.trans first.guard_eq,?_⟩
    intro w
    rw [tail.values,first.values,run]

theorem phase_growth {n m : Nat} (s : State m) (r : Wires s n) (p : Fin n)
    (symm : ∀ w,Symmetric (read s r w)) :
    DeletionGateGrowth.Growth s (phase s r p symm).state ∧
      (phase s r p symm).state.N≤s.N+2*(upperCells n).length :=
  DeletionDirectedShape.fill_growth s r r p (upperCells n)

theorem close_growth {n m : Nat} (s : State m) (r : Wires s n) (symm : ∀ w,Symmetric (read s r w))
    (ps : List (Fin n)) :
    DeletionGateGrowth.Growth s (close s r symm ps).state ∧
      (close s r symm ps).state.N≤s.N+ps.length*(2*(upperCells n).length) := by
  induction ps generalizing s with
  | nil => simpa [close] using (And.intro (DeletionGateGrowth.same s) (Nat.le_refl s.N))
  | cons p rest ih =>
    let first := phase s r p symm
    have proof (w : Fin m → Bool) : Symmetric (read first.state first.matrix w) := by
      rw [first.values]
      exact step_symmetric _ (symm w) p
    let tail := close first.state first.matrix proof rest
    let perPivot := 2*(upperCells n).length
    have x := phase_growth s r p symm
    have y := ih first.state first.matrix proof
    have left : first.state.N≤s.N+perPivot := x.2
    have right : tail.state.N≤first.state.N+rest.length*perPivot := y.2
    rw [close]
    change DeletionGateGrowth.Growth s tail.state ∧ tail.state.N≤s.N+(rest.length+1)*perPivot
    rw [Nat.succ_mul rest.length perPivot]
    exact ⟨DeletionGateGrowth.trans x.1 y.1,by omega⟩

end NPFormal.DeletionSymmetricClosure
