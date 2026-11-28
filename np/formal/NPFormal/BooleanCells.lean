import NPFormal.FunctionalBlocks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BooleanCells
open GadgetSubstitution FunctionalBlocks

def values (b : Bool) : Fin 1 → Bool := fun _ => b

theorem values_iff (y : Fin 1 → Bool) (b : Bool) : y=values b ↔ y 0=b := by
  constructor
  · intro equal;rw [equal];rfl
  · intro equal;funext i
    exact Fin.cases equal (fun j => Fin.elim0 j) i

def falseRows (n : Nat) : Formula (Fin (n+1)) := [[(helper n 1 0).neg]]

def andRows {n : Nat} (a b : Signed (Fin n)) : Formula (Fin (n+1)) :=
  let x := signedInput a
  let y := signedInput b
  let t := helper n 1 0
  [[x.neg,y.neg,t],[x,t.neg],[y,t.neg]]

def orRows {n : Nat} (a b : Signed (Fin n)) : Formula (Fin (n+1)) :=
  let x := signedInput a
  let y := signedInput b
  let t := helper n 1 0
  [[x,y,t.neg],[x.neg,t],[y.neg,t]]

def xorRows {n : Nat} (a b : Signed (Fin n)) : Formula (Fin (n+1)) :=
  let x := signedInput a
  let y := signedInput b
  let t := helper n 1 0
  [[x,y,t.neg],[x.neg,y.neg,t.neg],[x,y.neg,t],[x.neg,y,t]]

theorem false_semantics (n : Nat) (w : Fin n → Bool) (y : Fin 1 → Bool) :
    evaluate .cnf (falseRows n) ((PrivateLayout.join n 1 Bool).encode (w,y))=true ↔ y=values false := by
  rw [values_iff]
  cases h : y 0 <;> simp [falseRows,evaluate,rowTruth,h]

theorem and_semantics {n : Nat} (a b : Signed (Fin n)) (w : Fin n → Bool) (y : Fin 1 → Bool) :
    evaluate .cnf (andRows a b) ((PrivateLayout.join n 1 Bool).encode (w,y))=true ↔
      y=values (a.eval w && b.eval w) := by
  rw [values_iff]
  cases av : a.eval w <;> cases bv : b.eval w <;> cases t : y 0 <;>
    simp [andRows,evaluate,rowTruth,av,bv,t]

theorem or_semantics {n : Nat} (a b : Signed (Fin n)) (w : Fin n → Bool) (y : Fin 1 → Bool) :
    evaluate .cnf (orRows a b) ((PrivateLayout.join n 1 Bool).encode (w,y))=true ↔
      y=values (a.eval w || b.eval w) := by
  rw [values_iff]
  cases av : a.eval w <;> cases bv : b.eval w <;> cases t : y 0 <;>
    simp [orRows,evaluate,rowTruth,av,bv,t]

theorem xor_semantics {n : Nat} (a b : Signed (Fin n)) (w : Fin n → Bool) (y : Fin 1 → Bool) :
    evaluate .cnf (xorRows a b) ((PrivateLayout.join n 1 Bool).encode (w,y))=true ↔
      y=values (a.eval w != b.eval w) := by
  rw [values_iff]
  cases av : a.eval w <;> cases bv : b.eval w <;> cases t : y 0 <;>
    simp [xorRows,evaluate,rowTruth,av,bv,t]

def falseValue (n : Nat) : Block n 1 where
  rows := falseRows n
  values _ := values false
  correct := false_semantics n

def conj {n : Nat} (a b : Signed (Fin n)) : Block n 1 where
  rows := andRows a b
  values w := values (a.eval w && b.eval w)
  correct := and_semantics a b

def disj {n : Nat} (a b : Signed (Fin n)) : Block n 1 where
  rows := orRows a b
  values w := values (a.eval w || b.eval w)
  correct := or_semantics a b

def xor {n : Nat} (a b : Signed (Fin n)) : Block n 1 where
  rows := xorRows a b
  values w := values (a.eval w != b.eval w)
  correct := xor_semantics a b

theorem parameters {n : Nat} (a b : Signed (Fin n)) :
    (andRows a b).length=3 ∧ ((andRows a b).map List.length).sum=7 ∧
    (orRows a b).length=3 ∧ ((orRows a b).map List.length).sum=7 ∧
    (xorRows a b).length=4 ∧ ((xorRows a b).map List.length).sum=12 := by
  simp [andRows,orRows,xorRows]

theorem false_parameters (n : Nat) : (falseRows n).length=1 ∧
    ((falseRows n).map List.length).sum=1 := by simp [falseRows]

theorem width {n : Nat} (a b : Signed (Fin n)) :
    (∀ row ∈ andRows a b,row.length≤3) ∧ (∀ row ∈ orRows a b,row.length≤3) ∧
    (∀ row ∈ xorRows a b,row.length≤3) := by simp [andRows,orRows,xorRows]

theorem false_width (n : Nat) : ∀ row ∈ falseRows n,row.length≤3 := by simp [falseRows]

end NPFormal.BooleanCells
