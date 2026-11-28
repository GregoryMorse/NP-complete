import NPFormal.Numeric.ArithmeticScale
import NPFormal.Numeric.Superincreasing
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ZeroLayout
open PartitionCore

/-- A positive entry is kept; a zero entry receives two positive tag slots. -/
inductive Pattern : Nat → Nat → Type where
  | empty : Pattern 0 0
  | keep {n m : Nat} (value : Nat) (positive : 0<value) (tail : Pattern n m) : Pattern (n+1) (m+1)
  | zero {n m : Nat} (tail : Pattern n m) : Pattern (n+1) (m+2)

def source : {n m : Nat} → Pattern n m → Fin n → Nat
  | _,_,.empty => Fin.elim0
  | _,_,.keep value _ tail => Fin.cases value (source tail)
  | _,_,.zero tail => Fin.cases 0 (source tail)

def expanded : {n m : Nat} → Pattern n m → Nat → Fin m → Nat
  | _,_,.empty,_ => Fin.elim0
  | _,_,.keep value _ tail,base => Fin.cases value (expanded tail base)
  | _,_,.zero tail,base => Fin.cases base (Fin.cases base (expanded tail (2*base)))

def zeros : {n m : Nat} → Pattern n m → Nat
  | _,_,.empty => 0
  | _,_,.keep _ _ tail => zeros tail
  | _,_,.zero tail => zeros tail+1

def tagMass : {n m : Nat} → Pattern n m → Nat → Nat
  | _,_,.empty,_ => 0
  | _,_,.keep _ _ tail,base => tagMass tail base
  | _,_,.zero tail,base => base+tagMass tail (2*base)

def encode : {n m : Nat} → (p : Pattern n m) → (Fin n → Bool) → Fin m → Bool
  | _,_,.empty,_ => Fin.elim0
  | _,_,.keep _ _ tail,w => Fin.cases (w 0) (encode tail (fun i => w i.succ))
  | _,_,.zero tail,w => Fin.cases (w 0) (Fin.cases (!(w 0)) (encode tail (fun i => w i.succ)))

def decode : {n m : Nat} → (p : Pattern n m) → (Fin m → Bool) → Fin n → Bool
  | _,_,.empty,_ => Fin.elim0
  | _,_,.keep _ _ tail,w => Fin.cases (w 0) (decode tail (fun i => w i.succ))
  | _,_,.zero tail,w => Fin.cases (w 0) (decode tail (fun i => w i.succ.succ))

def digit (first second : Bool) : Int := IntegerSums.bit first+IntegerSums.bit second-1

def terms : {n m : Nat} → (p : Pattern n m) → Nat → (Fin m → Bool) → List (Nat × Int)
  | _,_,.empty,_,_ => []
  | _,_,.keep _ _ tail,base,w => terms tail base (fun i => w i.succ)
  | _,_,.zero tail,base,w => (base,digit (w 0) (w (Fin.succ 0)))::terms tail (2*base) (fun i => w i.succ.succ)

theorem dimension {n m : Nat} (p : Pattern n m) : m=n+zeros p := by
  induction p with
  | empty => rfl
  | keep value positive tail ih => change _=_+zeros tail;omega
  | zero tail ih => change _=_+(zeros tail+1);omega

theorem positive_expanded {n m : Nat} (p : Pattern n m) (base : Nat) (positive : 0<base) :
    ∀ i,0<expanded p base i := by
  induction p generalizing base with
  | empty => intro i;exact Fin.elim0 i
  | keep value pos tail ih =>
    intro i
    exact Fin.cases pos (ih base positive) i
  | zero tail ih =>
    intro i
    refine Fin.cases positive (fun j => ?_) i
    exact Fin.cases positive (ih (2*base) (by omega)) j

theorem decode_encode {n m : Nat} (p : Pattern n m) (w : Fin n → Bool) : decode p (encode p w)=w := by
  induction p with
  | empty => funext i;exact Fin.elim0 i
  | keep value positive tail ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun i => w i.succ)) j
  | zero tail ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun i => w i.succ)) j

theorem digit_range (first second : Bool) : -1≤digit first second ∧ digit first second≤1 := by
  cases first <;> cases second <;> decide

theorem digit_zero (first second : Bool) : digit first second=0 ↔ second= !first := by
  simpa only [digit,IntegerSums.bit] using PartitionTags.boolean_pair first second

theorem terms_range {n m : Nat} (p : Pattern n m) (base : Nat) (w : Fin m → Bool) :
    ∀ term∈terms p base w,-1≤term.2 ∧ term.2≤1 := by
  induction p generalizing base with
  | empty => intro term member;simp [terms] at member
  | keep value positive tail ih => exact ih base (fun i => w i.succ)
  | zero tail ih =>
    intro term member
    rcases List.mem_cons.mp member with same | later
    · subst term
      exact digit_range _ _
    · exact ih (2*base) (fun i => w i.succ.succ) term later

theorem term_weights {n m : Nat} (p : Pattern n m) (base : Nat) (w : Fin m → Bool) :
    (terms p base w).map Prod.fst=PartitionTags.tagsFrom base (zeros p) := by
  induction p generalizing base with
  | empty => rfl
  | keep value positive tail ih => exact ih base (fun i => w i.succ)
  | zero tail ih =>
    change base::((terms tail (2*base) (fun i => w i.succ.succ)).map Prod.fst)=
      base::PartitionTags.tagsFrom (2*base) (zeros tail)
    rw [ih]

theorem tag_sum {n m : Nat} (p : Pattern n m) (base : Nat) :
    tagMass p base=(PartitionTags.tagsFrom base (zeros p)).sum := by
  induction p generalizing base with
  | empty => rfl
  | keep value positive tail ih => exact ih base
  | zero tail ih => change base+tagMass tail (2*base)=base+_;rw [ih];rfl

theorem geometric_balance {n m : Nat} (p : Pattern n m) (base : Nat) :
    tagMass p base+base=base*2^(zeros p) := by
  rw [tag_sum]
  exact PartitionTags.sum_balance base (zeros p)

theorem reconstruct {n m : Nat} (p : Pattern n m) (base : Nat) (w : Fin m → Bool)
    (zeroDigits : ∀ term∈terms p base w,term.2=0) : encode p (decode p w)=w := by
  induction p generalizing base with
  | empty => funext i;exact Fin.elim0 i
  | keep value positive tail ih =>
    have tailGood := ih base (fun i => w i.succ) zeroDigits
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun tailGood j
  | zero tail ih =>
    have head : digit (w 0) (w (Fin.succ 0))=0 :=
      zeroDigits (base,digit (w 0) (w (Fin.succ 0))) List.mem_cons_self
    have second := (digit_zero _ _).mp head
    have tailGood := ih (2*base) (fun i => w i.succ.succ)
      (fun term member => zeroDigits term (List.mem_cons_of_mem _ member))
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases second.symm (fun k => congrFun tailGood k) j

theorem expanded_mono {n m : Nat} (p : Pattern n m) (a b : Nat) (order : a≤b) :
    ∀ i,expanded p a i≤expanded p b i := by
  induction p generalizing a b with
  | empty => intro i;exact Fin.elim0 i
  | keep value positive tail ih =>
    intro i
    exact Fin.cases (Nat.le_refl value) (ih a b order) i
  | zero tail ih =>
    intro i
    refine Fin.cases order (fun j => ?_) i
    exact Fin.cases order (ih (2*a) (2*b) (by omega)) j

theorem tag_mass_mono {n m : Nat} (p : Pattern n m) (a b : Nat) (order : a≤b) : tagMass p a≤tagMass p b := by
  induction p generalizing a b with
  | empty => exact Nat.le_refl _
  | keep value positive tail ih => exact ih a b order
  | zero tail ih => exact Nat.add_le_add order (ih (2*a) (2*b) (by omega))

end NPFormal.ZeroLayout
