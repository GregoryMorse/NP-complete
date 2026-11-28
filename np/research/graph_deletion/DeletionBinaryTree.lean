import DeletionBinaryAdder
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionBinaryTree
open DeletionLogic DeletionUnaryBudget DeletionBinaryAdder TightCoverBudget
open WordCircuits (value)

structure Word {n : Nat} (s : State n) where
  mass : Nat
  bits : List (Wire s.N)
  width : bits.length=BinaryWidths.width mass
  capacity : ∀ w,value (readList s bits w)≤mass

def Word.value {n : Nat} {s : State n} (word : Word s) (w : Fin n → Bool) : Nat :=
  WordCircuits.value (readList s word.bits w)

def Word.lift {n : Nat} {s t : State n} (keep : Keeps s t) (word : Word s) : Word t where
  mass := word.mass
  bits := word.bits.map keep.wire
  width := (List.length_map _).trans word.width
  capacity w := by rw [readList_carry]; exact word.capacity w

theorem lift_value {n : Nat} {s t : State n} (keep : Keeps s t) (word : Word s) (w : Fin n → Bool) :
    (word.lift keep).value w=word.value w := by
  simp [Word.value,Word.lift,readList_carry]

def zeroWord {n : Nat} (s : State n) : Word s where
  mass := 0
  bits := [s.zero]
  width := BinaryWidths.zero.symm
  capacity w := by simp [readList,value]

def leaf {n : Nat} (s : State n) (i : Fin n) : Word s where
  mass := 1
  bits := [input s i]
  width := BinaryWidths.one.symm
  capacity w := by cases v : w i <;> simp [readList,value,input_values,v]

theorem leaf_value {n : Nat} (s : State n) (i : Fin n) (w : Fin n → Bool) :
    (leaf s i).value w=(w i).toNat := by
  simp [leaf,Word.value,readList,value,input_values]

theorem width_monotone {a b : Nat} (le : a≤b) : BinaryWidths.width a≤BinaryWidths.width b :=
  BinaryWidths.minimum a _ (BinaryWidths.positive b) (Nat.lt_of_le_of_lt le (BinaryWidths.fits b))

structure Combined {n : Nat} (s : State n) (a b : Word s) where
  state : State n
  keep : Keeps s state
  out : Word state
  guard_eq : state.valid=s.valid
  mass_eq : out.mass=a.mass+b.mass
  value_eq : ∀ w,out.value w=a.value w+b.value w

def merge {n : Nat} (s : State n) (a b : Word s) : Combined s a b := by
  let mass := a.mass+b.mass
  let width := BinaryWidths.width mass
  let r := ripple s a.bits b.bits s.zero width
  have total (w : Fin n → Bool) : value (readList r.state r.bits w)=a.value w+b.value w := by
    rw [r.reads,s.zero_eval]
    have left : (readList s a.bits w).length≤width := by
      simpa only [readList,List.length_map,a.width] using width_monotone (show a.mass≤mass by omega)
    have right : (readList s b.bits w).length≤width := by
      simpa only [readList,List.length_map,b.width] using width_monotone (show b.mass≤mass by omega)
    have facts : a.value w+b.value w≤mass := Nat.add_le_add (a.capacity w) (b.capacity w)
    have size : value (readList s a.bits w)+value (readList s b.bits w)+false.toNat<2^width :=
      Nat.lt_of_le_of_lt (by simpa [Word.value] using facts) (BinaryWidths.fits mass)
    simpa only [Bool.toNat_false,Nat.add_zero,Word.value] using
      pure_value (readList s a.bits w) (readList s b.bits w) false width left right size
  let out : Word r.state := ⟨mass,r.bits,ripple_width _ _ _ _ _,fun w => by
    rw [total]; exact Nat.add_le_add (a.capacity w) (b.capacity w)⟩
  exact ⟨r.state,r.keep,out,r.preflight,rfl,total⟩

def aggregate {n : Nat} {s : State n} (xs : List (Word s)) (w : Fin n → Bool) : Nat :=
  (xs.map (fun x => x.value w)).sum

def massSum {n : Nat} {s : State n} (xs : List (Word s)) : Nat := (xs.map Word.mass).sum

theorem lift_aggregate {n : Nat} {s t : State n} (h : Keeps s t) (xs : List (Word s)) (w : Fin n → Bool) :
    aggregate (xs.map (Word.lift h)) w=aggregate xs w := by
  simp [aggregate,List.map_map,Function.comp_def,lift_value]

theorem lift_mass {n : Nat} {s t : State n} (h : Keeps s t) (xs : List (Word s)) :
    massSum (xs.map (Word.lift h))=massSum xs := by
  simp [massSum,List.map_map,Function.comp_def,Word.lift]

structure Level {n : Nat} (s : State n) (xs : List (Word s)) where
  state : State n
  keep : Keeps s state
  outputs : List (Word state)
  guard_eq : state.valid=s.valid
  length_eq : outputs.length=(xs.length+1)/2
  mass_eq : massSum outputs=massSum xs
  value_eq : ∀ w,aggregate outputs w=aggregate xs w

/-- Merge adjacent pairs and carry an unpaired word through the same level. -/
def level {n : Nat} (s : State n) (xs : List (Word s)) : Level s xs :=
  match xs with
  | [] => ⟨s,Keeps.same s,[],rfl,by change 0=1/2; decide,rfl,fun _ => rfl⟩
  | [a] => ⟨s,Keeps.same s,[a],rfl,by change 1=2/2; decide,rfl,fun _ => rfl⟩
  | a::b::rest => by
    let head := merge s a b
    let tail := level head.state (rest.map (Word.lift head.keep))
    refine ⟨tail.state,head.keep.trans tail.keep,head.out.lift tail.keep::tail.outputs,
      tail.guard_eq.trans head.guard_eq,?_,?_,?_⟩
    · simp only [List.length_cons,tail.length_eq,List.length_map]
      omega
    · have h := tail.mass_eq
      simp only [lift_mass] at h
      change head.out.mass+massSum tail.outputs=a.mass+(b.mass+massSum rest)
      rw [h,head.mass_eq,Nat.add_assoc]
    · intro w
      change (head.out.lift tail.keep).value w+aggregate tail.outputs w=
        a.value w+(b.value w+aggregate rest w)
      rw [lift_value,head.value_eq,tail.value_eq,lift_aggregate,Nat.add_assoc]
termination_by xs.length
decreasing_by simp; omega

structure Counter {n : Nat} (s : State n) (xs : List (Word s)) where
  state : State n
  keep : Keeps s state
  out : Word state
  guard_eq : state.valid=s.valid
  mass_eq : out.mass=massSum xs
  value_eq : ∀ w,out.value w=aggregate xs w

def reduce {n : Nat} (s : State n) (xs : List (Word s)) : Counter s xs :=
  match xs with
  | [] => ⟨s,Keeps.same s,zeroWord s,rfl,rfl,fun w => by simp [zeroWord,Word.value,readList,value,aggregate]⟩
  | [a] => ⟨s,Keeps.same s,a,rfl,by simp [massSum],fun w => by simp [aggregate]⟩
  | a::b::rest =>
    let next := level s (a::b::rest)
    let done := reduce next.state next.outputs
    ⟨done.state,next.keep.trans done.keep,done.out,done.guard_eq.trans next.guard_eq,
      done.mass_eq.trans next.mass_eq,fun w => (done.value_eq w).trans (next.value_eq w)⟩
termination_by xs.length
decreasing_by
  have shape := (level s (a::b::rest)).length_eq
  simp only [List.length_cons] at shape ⊢
  omega

def seeds (n : Nat) : List (Word (init n)) := (List.finRange n).map (leaf (init n))

theorem seed_mass (n : Nat) : massSum (seeds n)=n := by
  simp [massSum,seeds,leaf,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat]

theorem leaf_aggregate {n : Nat} (s : State n) (xs : List (Fin n)) (w : Fin n → Bool) :
    aggregate (xs.map (leaf s)) w=(xs.filter w).length := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    change (leaf s i).value w+aggregate (rest.map (leaf s)) w=((i::rest).filter w).length
    rw [ih,leaf_value]
    cases h : w i <;> simp [List.filter_cons,h,Nat.add_comm]

def compile (n : Nat) : Counter (init n) (seeds n) := reduce (init n) (seeds n)

theorem mass (n : Nat) : (compile n).out.mass=n :=
  (compile n).mass_eq.trans (seed_mass n)

theorem sum (n : Nat) (w : Fin n → Bool) : (compile n).out.value w=selectedCount w :=
  ((compile n).value_eq w).trans (leaf_aggregate _ _ w)

end NPFormal.DeletionBinaryTree
