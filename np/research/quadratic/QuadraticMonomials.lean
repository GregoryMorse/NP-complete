import NPFormal.GadgetSubstitution
import NPFormal.IntegerSums
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.QuadraticMonomials
open GadgetSubstitution IntegerSums

structure Pair (n : Nat) where
  first : Fin n
  second : Fin n
  ordered : first.val<second.val
  deriving DecidableEq

inductive Key (n : Nat)
  | constant
  | linear (coordinate : Fin n)
  | quadratic (coordinates : Pair n)
  deriving DecidableEq

abbrev Polynomial (n : Nat) := List (Key n × Int)

def Key.active {n : Nat} (w : Fin n → Bool) : Key n → Bool
  | .constant => true
  | .linear i => w i
  | .quadratic p => w p.first && w p.second

@[simp] theorem active_constant {n : Nat} (w : Fin n → Bool) : (Key.constant : Key n).active w=true := rfl

@[simp] theorem active_linear {n : Nat} (i : Fin n) (w : Fin n → Bool) :
    (Key.linear i).active w=w i := rfl

@[simp] theorem active_quadratic {n : Nat} (p : Pair n) (w : Fin n → Bool) :
    (Key.quadratic p).active w=(w p.first && w p.second) := rfl

def eval {n : Nat} (p : Polynomial n) (w : Fin n → Bool) : Int :=
  total p (fun (key,c) => c*bit (key.active w))

theorem eval_append {n : Nat} (p q : Polynomial n) (w : Fin n → Bool) :
    eval (p++q) w=eval p w+eval q w := by simp [eval,total,List.sum_append]

def positivePair {n : Nat} (i j : Fin n) : Key n :=
  if equal : i=j then .linear i
  else if ordered : i.val<j.val then .quadratic ⟨i,j,ordered⟩
  else .quadratic ⟨j,i,by
    have neq : i.val≠j.val := fun h => equal (Fin.ext h)
    omega⟩

theorem pair_active {n : Nat} (i j : Fin n) (w : Fin n → Bool) :
    (positivePair i j).active w=(w i && w j) := by
  unfold positivePair
  split
  · rename_i h
    subst j
    simp [Key.active]
  · split <;> simp [Key.active,Bool.and_comm]

def Key.rename {n m : Nat} (f : Fin n → Fin m) : Key n → Key m
  | .constant => .constant
  | .linear i => .linear (f i)
  | .quadratic p => positivePair (f p.first) (f p.second)

def rename {n m : Nat} (f : Fin n → Fin m) (p : Polynomial n) : Polynomial m :=
  p.map fun (key,c) => (key.rename f,c)

theorem active_rename {n m : Nat} (f : Fin n → Fin m) (key : Key n) (w : Fin m → Bool) :
    (key.rename f).active w=key.active (w ∘ f) := by cases key <;> simp [Key.rename,pair_active]

theorem eval_rename {n m : Nat} (f : Fin n → Fin m) (p : Polynomial n) (w : Fin m → Bool) :
    eval (rename f p) w=eval p (w ∘ f) := by simp [eval,rename,total,List.map_map,Function.comp_def,active_rename]

def affine {n : Nat} (a : Signed (Fin n)) : List (Option (Fin n) × Int) :=
  if a.positive then [(some a.var,1)] else [(none,1),(some a.var,-1)]

def multiply {n : Nat} : Option (Fin n) → Option (Fin n) → Key n
  | none,none => .constant
  | none,some i | some i,none => .linear i
  | some i,some j => positivePair i j

def constant {n : Nat} (c : Int) : Polynomial n := [(.constant,c)]

def literal {n : Nat} (c : Int) (a : Signed (Fin n)) : Polynomial n :=
  (affine a).map fun (key,k) => (multiply key none,c*k)

def product {n : Nat} (c : Int) (a b : Signed (Fin n)) : Polynomial n :=
  (affine a).flatMap fun (i,x) => (affine b).map fun (j,y) => (multiply i j,c*x*y)

@[simp] theorem eval_constant {n : Nat} (c : Int) (w : Fin n → Bool) : eval (constant c) w=c := by
  simp [eval,total,constant,Key.active,bit]

@[simp] theorem eval_literal {n : Nat} (c : Int) (a : Signed (Fin n)) (w : Fin n → Bool) :
    eval (literal c a) w=c*bit (a.eval w) := by
  cases pol : a.positive <;> cases b : w a.var <;>
    simp [eval,total,literal,affine,multiply,bit,Signed.eval,pol,b] <;> omega

@[simp] theorem eval_product {n : Nat} (c : Int) (a b : Signed (Fin n)) (w : Fin n → Bool) :
    eval (product c a b) w=c*bit (a.eval w)*bit (b.eval w) := by
  cases ap : a.positive <;> cases bp : b.positive <;> cases av : w a.var <;> cases bv : w b.var <;>
    simp [eval,total,product,affine,multiply,bit,Signed.eval,pair_active,ap,bp,av,bv] <;> omega

end NPFormal.QuadraticMonomials
