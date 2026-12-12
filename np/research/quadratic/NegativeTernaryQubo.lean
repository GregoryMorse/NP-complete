import QuadraticFieldWidths
import QuadraticNormalize
import QuadraticOrPenalty
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NegativeTernaryQubo
open QuadraticBridge QuadraticFieldWidths IntegerSums

structure Weights where
  first : Int
  second : Int
  gate : Int
  terminal : Int
  first_pos : 1≤first
  second_pos : 1≤second
  gate_pos : 1≤gate
  terminal_pos : 1≤terminal

def unit : Weights := ⟨1,1,1,1,by decide,by decide,by decide,by decide⟩

def Weights.base (u : Weights) : Int := u.first+u.second+u.gate

def polynomial (u : Weights) : QuadraticOrPenalty.Polynomial :=
  ⟨0,u.first,u.second,u.gate,u.gate,-u.first-u.gate,-u.second-u.gate⟩

theorem polynomial_correct (u : Weights) : QuadraticOrPenalty.Correct (polynomial u) :=
  QuadraticOrPenalty.form_suffices _ rfl rfl rfl rfl u.first_pos u.second_pos u.gate_pos

def phase (flip : Bool) (x : Bool) : Bool := if flip then !x else x

@[simp] theorem phase_involutive (flip x : Bool) : phase flip (phase flip x)=x := by
  cases flip <;> cases x <;> rfl

/- The helper is the final coordinate. Flipping it preserves raw counts and
   can change both the number of linear nonzeros and the constant field. -/
def termList (flip : Bool) (u : Weights) : List (Term 4) :=
  let a := u.first_pos
  let b := u.second_pos
  let g := u.gate_pos
  let t := u.terminal_pos
  [⟨0,1,u.gate,by decide,by omega⟩,
     ⟨0,3,if flip then -u.first-u.gate else u.first+u.gate,by decide,by cases flip <;> simp <;> omega⟩,
     ⟨1,3,if flip then -u.second-u.gate else u.second+u.gate,by decide,by cases flip <;> simp <;> omega⟩,
     ⟨2,3,if flip then u.terminal else -u.terminal,by decide,by cases flip <;> simp <;> omega⟩]

def linearFor (flip : Bool) (u : Weights) (i : Fin 4) : Int :=
  if flip then if i=3 then u.base else 0
  else if i=0 then -u.first-u.gate else if i=1 then -u.second-u.gate
    else if i=2 then u.terminal else -u.base

abbrev layout (flip : Bool) (u : Weights) : Instance :=
  ⟨4,linearFor flip u,termList flip u,if flip then 0 else u.base,0⟩

theorem layout_value (flip : Bool) (u : Weights) (w : Fin 4 → Bool) :
    value (layout flip u) w =
      (polynomial u).value (!w 0) (!w 1) (phase flip (w 3)) +
        u.terminal*QuadraticOrPenalty.terminal (phase flip (w 3)) (!w 2) := by
  have listed : List.finRange 4=[0,1,2,3] := by decide
  let terms := termList flip u
  let evalTerm := fun t : Term 4 => t.coefficient*bit (w t.first && w t.second)
  change (layout flip u).constant +
    dot (List.finRange 4) (linearFor flip u) w +
      total (List.finRange terms.length) (fun i => evalTerm (terms.get i)) = _
  rw [QuadraticNormalize.total_get]
  simp only [value,weights,products,dot,total,layout,termList,List.length_cons,List.length_nil,terms,evalTerm]
  change (if flip then 0 else u.base) +
    ((List.finRange 4).map _).sum + _ = _
  rw [listed]
  cases flip <;> cases a : w 0 <;> cases b : w 1 <;> cases c : w 2 <;> cases t : w 3 <;>
    simp [phase,Weights.base,polynomial,QuadraticOrPenalty.Polynomial.value,QuadraticOrPenalty.terminal,
      QuadraticOrPenalty.bit,bit,linearFor,a,b,c,t] <;> omega

theorem layout_accepts (flip : Bool) (u : Weights) (w : Fin 4 → Bool) :
    accepts (layout flip u) w ↔
      phase flip (w 3)=(!w 0 || !w 1) ∧ (phase flip (w 3) || !w 2)=true := by
  have gate := polynomial_correct u (!w 0) (!w 1) (phase flip (w 3))
  have last := QuadraticOrPenalty.terminal_correct (phase flip (w 3)) (!w 2)
  have wt : 0≤u.terminal := Int.le_trans (by decide) u.terminal_pos
  have mul := Int.mul_nonneg wt last.1
  unfold accepts
  change value (layout flip u) w≤0 ↔ _
  rw [layout_value]
  constructor
  · intro zero
    refine ⟨gate.2.mp (by omega),last.2.mp ?_⟩
    have factor : u.terminal*QuadraticOrPenalty.terminal (phase flip (w 3)) (!w 2)=0 := by omega
    have good := u.terminal_pos
    exact (Int.mul_eq_zero.mp factor).resolve_left (by omega)
  · intro h
    rw [gate.2.mpr h.1,last.2.mpr h.2,Int.mul_zero,Int.zero_add]
    exact Int.le_refl _

abbrev source : CNF := ⟨3,[[⟨0,false⟩,⟨1,false⟩,⟨2,false⟩]]⟩

def input (w : Fin 4 → Bool) : Fin 3 → Bool := fun i => w i.castSucc

def extend (flip : Bool) (w : Fin 3 → Bool) : Fin 4 → Bool :=
  Fin.addCases (motive:=fun _ => Bool) w (fun _ : Fin 1 => phase flip (!w 0 || !w 1))

theorem extend_input (flip : Bool) (w : Fin 3 → Bool) (i : Fin 3) : extend flip w i.castSucc=w i := by
  simp [extend,Fin.castSucc]

theorem extend_helper (flip : Bool) (w : Fin 3 → Bool) (i : Fin 1) :
    extend flip w (Fin.natAdd 3 i)=phase flip (!w 0 || !w 1) := by
  simp [extend]

theorem sat_truth (w : Fin 3 → Bool) : source.Satisfied w ↔ ((!w 0 || !w 1) || !w 2)=true := by
  simp [source,PalomarBridge.satisfied_iff_all,Literal.eval,Bool.or_assoc]

theorem extend_valid (flip : Bool) (u : Weights) (x : Fin 3 → Bool) (sat : source.Satisfied x) :
    accepts (layout flip u) (extend flip x) := by
  apply (layout_accepts flip u _).mpr
  change (phase flip (extend flip x (Fin.natAdd 3 (0 : Fin 1))) =
      (!extend flip x (0 : Fin 3).castSucc || !extend flip x (1 : Fin 3).castSucc)) ∧
    (phase flip (extend flip x (Fin.natAdd 3 (0 : Fin 1))) ||
      !extend flip x (2 : Fin 3).castSucc)=true
  rw [extend_helper,phase_involutive,extend_input,extend_input,extend_input]
  exact ⟨rfl,(sat_truth x).mp sat⟩

theorem extend_restores (flip : Bool) (u : Weights) (x : Fin 4 → Bool) (good : accepts (layout flip u) x) :
    extend flip (input x)=x := by
  funext j
  refine Fin.addCases (motive:=fun j => extend flip (input x) j=x j) (m:=3) (n:=1)
    (fun i => ?_) (fun i => ?_) j
  · erw [extend_input]
    rfl
  · have h := (layout_accepts flip u _).mp good
    have one : i=0 := Fin.ext (by have fit := i.isLt; simp only [Fin.val_zero]; omega)
    subst i
    rw [extend_helper]
    change phase flip (!x 0 || !x 1)=x 3
    rw [← h.1,phase_involutive]

def witnesses (flip : Bool) (u : Weights) :
    WitnessEquiv (Solutions satProblem source) (Solutions problem (layout flip u)) where
  encode w := ⟨extend flip w.val,extend_valid flip u w.val w.property⟩
  decode w := ⟨input w.val,(sat_truth _).mpr (by
    obtain ⟨gate,terminal⟩ := (layout_accepts flip u _).mp w.property
    rw [gate] at terminal
    exact terminal)⟩
  decode_encode w := Subtype.ext (funext fun i => extend_input flip w.val i)
  encode_decode w := Subtype.ext (extend_restores flip u w.val w.property)

theorem width_three_of_positive {x : Int} (large : 2≤x) :
    3≤SignedWidths.width x := by
  by_cases short : SignedWidths.width x≤2
  · have fit := SignedWidths.fits_mono x _ _ short (SignedWidths.fits_width x)
    have impossible := fit.2
    change x<2 at impossible
    omega
  · omega

theorem payload_lower (flip : Bool) (u : Weights) :
    (if flip then 26 else 28)≤integerPayload (layout flip u) (exactWidths (layout flip u)) := by
  have a := u.first_pos
  have b := u.second_pos
  have g := u.gate_pos
  have fit := exact_fits (layout flip u)
  change (if flip then 26 else 28)≤8*(exactWidths (layout flip u)).coefficient+
    (exactWidths (layout flip u)).constant+(exactWidths (layout flip u)).budget
  have bound : (exactWidths (layout flip u)).budget=1 := rfl
  cases flip
  · have member : u.first+u.gate∈coefficientStream (layout false u) := by
      simp [coefficientStream,layout,termList]
    have enough := SignedWidths.minimum _ _ fit.1 (fit.2.2.2.2.1 _ member)
    have c := width_three_of_positive (show 2≤u.first+u.gate by omega)
    have shift := width_three_of_positive (show 2≤u.base by unfold Weights.base; omega)
    change 3≤(exactWidths (layout false u)).constant at shift
    change 28≤_
    omega
  · have member : u.base∈coefficientStream (layout true u) := by
      apply List.mem_append_left
      apply List.mem_ofFn.mpr
      exact ⟨(3 : Fin 4),rfl⟩
    have enough := SignedWidths.minimum _ _ fit.1 (fit.2.2.2.2.1 _ member)
    have c := width_three_of_positive (show 2≤u.base by unfold Weights.base; omega)
    have shift := fit.2.1
    change 26≤_
    omega

theorem attained :
    integerPayload (layout false unit) (exactWidths (layout false unit))=28 ∧
      integerPayload (layout true unit) (exactWidths (layout true unit))=26 ∧
      coordinatePayload (layout false unit) (exactWidths (layout false unit))=16 ∧
      coordinatePayload (layout true unit) (exactWidths (layout true unit))=16 := by
  have digits : ORRecurrence.digits 3=[true] := by
    rw [ORRecurrence.digits]
    change true::ORRecurrence.digits 1=[true]
    rw [ORRecurrence.digits]
    rfl
  have coord : BinaryWidths.width 3=2 := by simp [BinaryWidths.width,digits]
  have positive1 : SignedWidths.width (1 : Int)=2 := by simp [SignedWidths.width,SignedWidths.magnitude,BinaryWidths.one]
  have positive2 : SignedWidths.width (2 : Int)=3 := by simp [SignedWidths.width,SignedWidths.magnitude,BinaryWidths.two]
  have positive3 : SignedWidths.width (3 : Int)=3 := by simp [SignedWidths.width,SignedWidths.magnitude,coord]
  have negative3 : SignedWidths.width (-3 : Int)=3 := by
    change BinaryWidths.width 2+1=3
    simp [BinaryWidths.two]
  have negative2 : SignedWidths.width (-2 : Int)=2 := by
    change BinaryWidths.width 1+1=2
    simp [BinaryWidths.one]
  have negative1 : SignedWidths.width (-1 : Int)=1 := rfl
  have zero : SignedWidths.width (0 : Int)=1 := rfl
  change ((8*SignedWidths.fieldWidth [-2,-2,1,-3,1,2,2,-1]+SignedWidths.width 3+1)=28 ∧
      (8*SignedWidths.fieldWidth [0,0,0,3,1,-2,-2,1]+1+1)=26 ∧
      8*BinaryWidths.width 3=16 ∧ 8*BinaryWidths.width 3=16)
  simp [SignedWidths.fieldWidth,positive1,positive2,positive3,negative3,negative2,negative1,zero,coord]

end NPFormal.NegativeTernaryQubo
