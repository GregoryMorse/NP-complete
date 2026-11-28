import NPFormal.FunctionalBlocks
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.HalfAdderCell
open GadgetSubstitution FunctionalBlocks

def values (a b : Bool) : Fin 2 → Bool := fun i => if i.val=0 then a != b else a&&b

def rows {n : Nat} (a b : Signed (Fin n)) : Formula (Fin (n+2)) :=
  let x := signedInput a
  let y := signedInput b
  let s := helper n 2 0
  let t := helper n 2 1
  [[y,t.neg],[s.neg,t.neg],[x.neg,y,s],[x,y.neg,s],[x,y,s.neg],[x.neg,y.neg,t]]

theorem ext_two {A : Type} (f g : Fin 2 → A) (h0 : f 0=g 0) (h1 : f 1=g 1) : f=g := by
  funext i
  exact Fin.cases h0 (fun j => Fin.cases h1 (fun k => Fin.elim0 k) j) i

theorem values_iff (y : Fin 2 → Bool) (a b : Bool) : y=values a b ↔
    y 0=(a != b) ∧ y 1=(a&&b) := by
  constructor
  · intro equal;rw [equal];simp [values]
  · rintro ⟨h0,h1⟩
    apply ext_two
    · simpa [values] using h0
    · simpa [values] using h1

theorem semantics {n : Nat} (a b : Signed (Fin n)) (x : Fin n → Bool) (y : Fin 2 → Bool) :
    evaluate .cnf (rows a b) ((PrivateLayout.join n 2 Bool).encode (x,y)) = true ↔
      y=values (a.eval x) (b.eval x) := by
  rw [values_iff]
  cases av : a.eval x <;> cases bv : b.eval x <;> cases sv : y 0 <;> cases tv : y 1 <;>
    simp [rows,evaluate,rowTruth,av,bv,sv,tv]

def block {n : Nat} (a b : Signed (Fin n)) : Block n 2 where
  rows := rows a b
  values w := values (a.eval w) (b.eval w)
  correct := semantics a b

theorem parameters {n : Nat} (a b : Signed (Fin n)) :
    (rows a b).length=6 ∧ ((rows a b).map List.length).sum=16 ∧
      (∀ row ∈ rows a b, row.length ≤ 3) := by
  simp [rows]

theorem arithmetic (a b : Bool) : (values a b 0).toNat+2*(values a b 1).toNat =
    a.toNat+b.toNat := by cases a <;> cases b <;> decide

end NPFormal.HalfAdderCell
