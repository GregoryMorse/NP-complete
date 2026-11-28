import NPFormal.IntegerSums
import NPFormal.SignedFields
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.BinaryILP

structure Row (n : Nat) where
  coefficient : Fin n → Int
  rhs : Int

def Row.lhs {n : Nat} (r : Row n) (w : Fin n → Bool) : Int :=
  IntegerSums.dot (List.finRange n) r.coefficient w

def coefficientData (n : Nat) (rows : List (Row n)) : List Int :=
  rows.flatMap (fun r => (List.finRange n).map r.coefficient)

def rhsData {n : Nat} (rows : List (Row n)) : List Int := rows.map Row.rhs

theorem coefficient_member {n : Nat} (rows : List (Row n)) (z : Int) :
    z∈coefficientData n rows ↔ ∃ r∈rows, ∃ i, r.coefficient i=z := by
  simp [coefficientData,List.mem_flatMap,List.mem_map]

theorem rhs_member {n : Nat} (rows : List (Row n)) (z : Int) :
    z∈rhsData rows ↔ ∃ r∈rows, r.rhs=z := by
  simp only [rhsData,List.mem_map]

structure Instance where
  n : Nat
  rows : List (Row n)
  coefficientBits : Nat
  rhsBits : Nat
  coefficientPositive : 0<coefficientBits
  rhsPositive : 0<rhsBits
  coefficientsFit : ∀ r∈rows, ∀ i, SignedWidths.fits (r.coefficient i) coefficientBits
  rhsFit : ∀ r∈rows, SignedWidths.fits r.rhs rhsBits

def pack (n : Nat) (rows : List (Row n)) : Instance where
  n := n
  rows := rows
  coefficientBits := SignedWidths.fieldWidth (coefficientData n rows)
  rhsBits := SignedWidths.fieldWidth (rhsData rows)
  coefficientPositive := SignedWidths.field_positive _
  rhsPositive := SignedWidths.field_positive _
  coefficientsFit r member i := SignedWidths.field_fits _ _
    (List.mem_flatMap.mpr ⟨r,member,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩)
  rhsFit r member := SignedWidths.field_fits _ _ (List.mem_map.mpr ⟨r,member,rfl⟩)

def accepts (p : Instance) (w : Fin p.n → Bool) : Prop :=
  p.rows.all (fun r => decide (r.lhs w≤r.rhs))=true

theorem accepts_iff (p : Instance) (w : Fin p.n → Bool) :
    accepts p w ↔ ∀ r∈p.rows, r.lhs w≤r.rhs := by
  simp only [accepts,List.all_eq_true,decide_eq_true_eq]

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.n → Bool
  valid := accepts

def rowNonzeros {n : Nat} (r : Row n) : Nat :=
  ((List.finRange n).filter (fun i => decide (r.coefficient i≠0))).length

def nonzeros (p : Instance) : Nat := (p.rows.map rowNonzeros).sum
def payload (p : Instance) : Nat := p.n*p.rows.length*p.coefficientBits+p.rows.length*p.rhsBits

def trueInstance : Instance := pack 0 []
def falseInstance : Instance := pack 0 [⟨Fin.elim0,-1⟩]
def emptyWord : Fin 0 → Bool := Fin.elim0

theorem emptyWord_unique (w : Fin 0 → Bool) : w=emptyWord := by
  funext i
  exact Fin.elim0 i

theorem true_accepts (w : Fin 0 → Bool) : accepts trueInstance w := rfl

theorem false_rejects (w : Fin 0 → Bool) : ¬accepts falseInstance w := by
  simp [accepts,falseInstance,pack,Row.lhs,IntegerSums.dot,IntegerSums.total]

theorem true_unique (w : Solutions problem trueInstance) : w=⟨emptyWord,true_accepts emptyWord⟩ :=
  Subtype.ext (emptyWord_unique w.val)

theorem false_empty (w : Solutions problem falseInstance) : False := false_rejects w.val w.property

theorem true_parameters : trueInstance.n=0 ∧ trueInstance.rows.length=0 ∧ nonzeros trueInstance=0 ∧
    trueInstance.coefficientBits=1 ∧ trueInstance.rhsBits=1 ∧ payload trueInstance=0 := by
  simp [trueInstance,pack,nonzeros,payload,coefficientData,rhsData,SignedWidths.fieldWidth]

theorem false_parameters : falseInstance.n=0 ∧ falseInstance.rows.length=1 ∧ nonzeros falseInstance=0 ∧
    falseInstance.coefficientBits=1 ∧ falseInstance.rhsBits=1 ∧ payload falseInstance=1 := by
  simp [falseInstance,pack,nonzeros,rowNonzeros,payload,coefficientData,rhsData,
    SignedWidths.fieldWidth,SignedWidths.width,SignedWidths.magnitude] <;> decide

theorem true_format_minimum (p : Instance) : trueInstance.n≤p.n ∧
    trueInstance.rows.length≤p.rows.length ∧ nonzeros trueInstance≤nonzeros p ∧
    trueInstance.coefficientBits≤p.coefficientBits ∧ trueInstance.rhsBits≤p.rhsBits ∧
    payload trueInstance≤payload p := by
  have a := p.coefficientPositive
  have b := p.rhsPositive
  have facts := true_parameters
  omega

theorem false_format_minimum (p : Instance) (empty : ∀ w, ¬accepts p w) : falseInstance.n≤p.n ∧
    falseInstance.rows.length≤p.rows.length ∧ nonzeros falseInstance≤nonzeros p ∧
    falseInstance.coefficientBits≤p.coefficientBits ∧ falseInstance.rhsBits≤p.rhsBits ∧
    payload falseInstance≤payload p := by
  have someRow : p.rows≠[] := by
    intro none
    have accepted : accepts p (fun _ => false) := by simp [accepts,none]
    exact empty _ accepted
  have rows : 0<p.rows.length := Nat.pos_of_ne_zero
    (fun h => someRow (List.length_eq_zero_iff.mp h))
  have a := p.coefficientPositive
  have b := p.rhsPositive
  have bit := Nat.mul_le_mul (show 1≤p.rows.length by omega) (show 1≤p.rhsBits by omega)
  have area : 1≤payload p := by unfold payload; omega
  have facts := false_parameters
  omega

end NPFormal.BinaryILP
