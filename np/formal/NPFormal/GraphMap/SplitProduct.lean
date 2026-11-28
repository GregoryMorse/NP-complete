import NPFormal.Witness
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SplitProduct

def type {n m : Nat} (left : Fin n → Type) (right : Fin m → Type) : Fin (n+m) → Type :=
  Fin.addCases left right

theorem left_type {n m : Nat} (left : Fin n → Type) (right : Fin m → Type) (i : Fin n) :
    type left right (i.castAdd m)=left i :=
  Fin.addCases_left (motive:=fun _ => Type) i

theorem right_type {n m : Nat} (left : Fin n → Type) (right : Fin m → Type) (i : Fin m) :
    type left right (i.natAdd n)=right i :=
  Fin.addCases_right (motive:=fun _ => Type) i

def join {n m : Nat} (left : Fin n → Type) (right : Fin m → Type)
    (pair : ((i : Fin n) → left i) × ((j : Fin m) → right j)) :
    (v : Fin (n+m)) → type left right v :=
  Fin.addCases (motive:=type left right)
    (fun i => (left_type left right i).symm ▸ pair.1 i)
    (fun j => (right_type left right j).symm ▸ pair.2 j)

def separate {n m : Nat} (left : Fin n → Type) (right : Fin m → Type)
    (word : (v : Fin (n+m)) → type left right v) :
    ((i : Fin n) → left i) × ((j : Fin m) → right j) :=
  (fun i => left_type left right i ▸ word (i.castAdd m),
   fun j => right_type left right j ▸ word (j.natAdd n))

private theorem cancel_cast {A B : Type} (eq : A=B) (x : A) :
    (eq.symm ▸ (eq ▸ x))=x := by cases eq; rfl

def choices {n m : Nat} (left : Fin n → Type) (right : Fin m → Type) :
    WitnessEquiv (((i : Fin n) → left i) × ((j : Fin m) → right j))
      ((v : Fin (n+m)) → type left right v) where
  encode := join left right
  decode := separate left right
  decode_encode p := by
    apply Prod.ext <;> funext i
    · simp only [separate,join,Fin.addCases_left]
      exact cancel_cast (left_type left right i).symm _
    · simp only [separate,join,Fin.addCases_right]
      exact cancel_cast (right_type left right i).symm _
  encode_decode word := by
    funext x
    refine Fin.addCases (motive:=fun v => join left right (separate left right word) v=word v) ?_ ?_ x
    · intro i
      simp only [join,separate,Fin.addCases_left]
      exact cancel_cast (left_type left right i) _
    · intro i
      simp only [join,separate,Fin.addCases_right]
      exact cancel_cast (right_type left right i) _

end NPFormal.SplitProduct
