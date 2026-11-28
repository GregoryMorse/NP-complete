import NPFormal.PrivateLayout
import NPFormal.FiniteCNF
import NPFormal.OrdinaryCNF
import NPFormal.CNFFreeBit
import Init.Data.BitVec.Bitblast
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.FullAdderCell
open GadgetSubstitution

def input {n : Nat} (l : Signed (Fin n)) : Signed (Fin (n+3)) :=
  ⟨Fin.castAdd 3 l.var,l.positive⟩
def helper (n : Nat) (i : Fin 3) : Signed (Fin (n+3)) := ⟨Fin.natAdd n i,true⟩

@[simp] theorem input_eval {n : Nat} (l : Signed (Fin n)) (w : Fin n → Bool) (h : Fin 3 → Bool) :
    (input l).eval ((PrivateLayout.join n 3 Bool).encode (w,h)) = l.eval w := by
  cases l with
  | mk v sign => cases sign <;> simp [input,Signed.eval,PrivateLayout.join]

@[simp] theorem helper_eval {n : Nat} (i : Fin 3) (w : Fin n → Bool) (h : Fin 3 → Bool) :
    (helper n i).eval ((PrivateLayout.join n 3 Bool).encode (w,h)) = h i := by
  simp [helper,Signed.eval,PrivateLayout.join]

/- Three fresh coordinates are parity(b,c), sum, carry, in that order.
   These are joint clauses, not three independently encoded gate packets. -/
def rows {n : Nat} (a b c : Signed (Fin n)) : Formula (Fin (n+3)) :=
  let x := input a
  let y := input b
  let z := input c
  let p := helper n 0
  let s := helper n 1
  let t := helper n 2
  [[x,s.neg,p],[x.neg,s,p],[y,z,p.neg],[y.neg,z.neg,p.neg],[y.neg,z,p],
    [z.neg,t,p],[y,t.neg,p],[x,s,p.neg],[x.neg,t,p.neg],[s.neg,t.neg,p.neg]]

def values (x y z : Bool) : Fin 3 → Bool := fun i =>
  if i.val=0 then y != z else if i.val=1 then x != (y != z) else (x&&y)||(x&&z)||(y&&z)

theorem ext_three {A : Type} (f g : Fin 3 → A) (h0 : f 0=g 0) (h1 : f 1=g 1) (h2 : f 2=g 2) :
    f=g := by
  funext i
  refine Fin.cases h0 (fun j => ?_) i
  refine Fin.cases h1 (fun k => ?_) j
  exact Fin.cases h2 (fun v => Fin.elim0 v) k

theorem values_iff (h : Fin 3 → Bool) (x y z : Bool) : h=values x y z ↔
    h 0=(y != z) ∧ h 1=(x != (y != z)) ∧ h 2=((x&&y)||(x&&z)||(y&&z)) := by
  constructor
  · intro equal
    rw [equal]
    simp [values]
  · rintro ⟨h0,h1,h2⟩
    apply ext_three
    · simpa [values] using h0
    · simpa [values] using h1
    · simpa [values] using h2

theorem semantics {n : Nat} (a b c : Signed (Fin n)) (w : Fin n → Bool) (h : Fin 3 → Bool) :
    evaluate .cnf (rows a b c) ((PrivateLayout.join n 3 Bool).encode (w,h)) = true ↔
      h = values (a.eval w) (b.eval w) (c.eval w) := by
  rw [values_iff]
  cases av : a.eval w <;> cases bv : b.eval w <;> cases cv : c.eval w <;>
    cases p : h 0 <;> cases s : h 1 <;> cases t : h 2 <;>
      simp [rows,evaluate,rowTruth,av,bv,cv,p,s,t]

def pairWitnesses {n : Nat} (a b c : Signed (Fin n)) :
    WitnessEquiv (Fin n → Bool)
      {pair : (Fin n → Bool) × (Fin 3 → Bool) //
        evaluate .cnf (rows a b c) ((PrivateLayout.join n 3 Bool).encode pair) = true} where
  encode w := ⟨(w,values (a.eval w) (b.eval w) (c.eval w)),(semantics a b c w _).mpr rfl⟩
  decode pair := pair.val.1
  decode_encode _ := rfl
  encode_decode pair := Subtype.ext (Prod.ext rfl ((semantics a b c pair.val.1 pair.val.2).mp pair.property).symm)

def witnesses {n : Nat} (a b c : Signed (Fin n)) :
    WitnessEquiv (Fin n → Bool) {w : Fin (n+3) → Bool // evaluate .cnf (rows a b c) w = true} :=
  (pairWitnesses a b c).trans ((PrivateLayout.join n 3 Bool).restrict _ _ (fun _ => Iff.rfl))

def output {n : Nat} (a b c : Signed (Fin n)) : CNF := FiniteCNF.formula (n+3) (rows a b c)

def ordinaryWitnesses {n : Nat} (a b c : Signed (Fin n)) :
    WitnessEquiv (Fin n → Bool) (Solutions satProblem (output a b c)) :=
  (witnesses a b c).trans (FiniteCNF.formulaWitnesses (n+3) (rows a b c))

theorem parameters {n : Nat} (a b c : Signed (Fin n)) :
    (output a b c).n = n+3 ∧ (output a b c).clauses.length = 10 ∧
      ((output a b c).clauses.map List.length).sum = 30 ∧
      (∀ row ∈ rows a b c, row.length=3) := by
  simp [output,FiniteCNF.formula,rows]

theorem count_eq {n : Nat} (a b c : Signed (Fin n)) :
    EncodingBounds.modelCount (output a b c).n (PalomarBridge.formula (output a b c)) = 2^n := by
  classical
  letI : BEq (Solutions satProblem (output a b c)) := ⟨fun x y => decide (x=y)⟩
  letI : LawfulBEq (Solutions satProblem (output a b c)) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have equal := witness_count_eq (ordinaryWitnesses a b c) (CanonicalColumns.columns n)
    (OrdinaryCNF.enumeration (output a b c))
  simpa only [CanonicalColumns.columns_length,OrdinaryCNF.enumeration_length] using equal.symm

theorem value_identity (x y z : Bool) :
    (values x y z 1).toNat + 2*(values x y z 2).toNat = x.toNat+y.toNat+z.toNat := by
  cases x <;> cases y <;> cases z <;> decide

theorem value_adcb (x y z : Bool) : (values x y z 2,values x y z 1) = BitVec.adcb x y z := by
  cases x <;> cases y <;> cases z <;> decide

def strictOutput {n : Nat} (a b c : Signed (Fin n)) : CNF :=
  FiniteCNF.formula (n+4) (CNFFreeBit.rows (rows a b c))

def strictWitnesses {n : Nat} (a b c : Signed (Fin n)) :
    WitnessEquiv ((Fin n → Bool) × Bool) (Solutions satProblem (strictOutput a b c)) :=
  ((witnesses a b c).product (WitnessEquiv.refl Bool)).trans
    ((CNFFreeBit.modelEquiv (rows a b c)).symm.trans
      (FiniteCNF.formulaWitnesses (n+4) (CNFFreeBit.rows (rows a b c))))

theorem strict_parameters {n : Nat} (a b c : Signed (Fin n)) :
    (strictOutput a b c).n = n+4 ∧ (strictOutput a b c).clauses.length = 10 ∧
      ((strictOutput a b c).clauses.map List.length).sum = 30 := by
  have mapped := FiniteCNF.formula_parameters (n+4) (CNFFreeBit.rows (rows a b c))
  have padding := CNFFreeBit.parameters (rows a b c)
  simp only [padding.1,padding.2] at mapped
  simpa [strictOutput,rows] using mapped

theorem strict_count_eq {n : Nat} (a b c : Signed (Fin n)) :
    EncodingBounds.modelCount (strictOutput a b c).n (PalomarBridge.formula (strictOutput a b c)) = 2^n*2 := by
  classical
  letI : BEq (Solutions satProblem (strictOutput a b c)) := ⟨fun x y => decide (x=y)⟩
  letI : LawfulBEq (Solutions satProblem (strictOutput a b c)) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have equal := witness_count_eq (strictWitnesses a b c)
    ((CanonicalColumns.columns n).product BooleanGadgets.boolEnumeration)
    (OrdinaryCNF.enumeration (strictOutput a b c))
  simpa only [Enumeration.product_length,CanonicalColumns.columns_length,OrdinaryCNF.enumeration_length,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil] using equal.symm

end NPFormal.FullAdderCell
