import RawColorGates
import ValuePrecedenceBits
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NormalizedWordGates
open GadgetSubstitution FunctionalBlocks
open WordCircuits (value)
open RawColorGates (Wire)

def bits {n : Nat} (xs : List (Wire n)) (w : Fin n → Bool) : List Bool := xs.map (fun x => x.eval w)

def number {n : Nat} (xs : List (Wire n)) (w : Fin n → Bool) : Nat := value (bits xs w)

theorem zero_value (xs : List Bool) : xs.any id=false ↔ value xs=0 := by
  induction xs with
  | nil => simp [value]
  | cons h tail ih =>
    cases h <;> simp [value,ih] <;> omega

def comparison {n : Nat} (narrow : Bool) (x y : List (Wire n)) : CircuitGateBlocks.Fragment n narrow :=
  let diff := RawColorGates.parities (x.zip y)
  let disj := CircuitGateBlocks.orGate narrow diff.outputs
  ⟨_,Program.concat diff.program disj.program,disj.output.neg,
    fun h => Program.concat_bounded _ _ 3 diff.narrow (disj.bounded h)⟩

theorem comparison_correct {n : Nat} (narrow : Bool) (x y : List (Wire n)) (width : x.length=y.length)
    (w : Fin n → Bool) :
    let b := comparison narrow x y
    b.output.eval (b.program.eval w)=decide (number x w=number y w) := by
  let diff := RawColorGates.parities (x.zip y)
  have pairVals : ((x.zip y).map (fun (l,r) => l.eval w != r.eval w)) =
      List.zipWith (fun a b => a != b) (bits x w) (bits y w) := by
    rw [bits,bits,List.zipWith_map,List.zip_eq_zipWith]
    simp only [List.map_zipWith]
  change (CircuitGateBlocks.orGate narrow diff.outputs).output.neg.eval
      ((diff.program.concat (CircuitGateBlocks.orGate narrow diff.outputs).program).eval w)=_
  rw [eval_neg,Program.concat_eval,CircuitGateBlocks.or_value]
  rw [show (diff.outputs.any (fun x => x.eval (diff.program.eval w)))=
      ((diff.outputs.map (fun x => x.eval (diff.program.eval w))).any id) from by simp [List.any_map,Function.comp_def]]
  rw [diff.truth,pairVals]
  have sameWidth : (bits x w).length=(bits y w).length := by simp [bits,width]
  have diffBits := ValuePrecedenceBits.different (bits x w) (bits y w) sameWidth
  have sameValue : number x w=number y w ↔ bits x w=bits y w :=
    ⟨ValuePrecedenceBits.value_injective _ _ sameWidth,congrArg value⟩
  by_cases same : number x w=number y w
  · have off : (List.zipWith (fun a b => a != b) (bits x w) (bits y w)).any id=false := by
      cases h : (List.zipWith (fun a b => a != b) (bits x w) (bits y w)).any id
      · rfl
      · exact False.elim (diffBits.mp h (sameValue.mp same))
    simp [same,off]
  · have on := diffBits.mpr (fun sameBits => same (sameValue.mpr sameBits))
    simp [same,on]

def incrementPairs {n : Nat} (word : List (Wire n)) (zero : Wire n) : WordCircuits.Inputs n :=
  (word++[zero]).zip (zero.neg::List.replicate word.length zero)

def increment {n : Nat} (word : List (Wire n)) (zero : Wire n) : WordCircuits.Result n :=
  WordCircuits.compile (incrementPairs word zero) zero

theorem increment_length {n : Nat} (word : List (Wire n)) (zero : Wire n) :
    (increment word zero).sums.length=word.length+1 := by
  have bounds := (WordCircuits.parameters (incrementPairs word zero) zero).2.1
  simpa [increment,incrementPairs,List.length_zip] using bounds

theorem increment_correct {n : Nat} (word : List (Wire n)) (zero : Wire n) (w : Fin n → Bool)
    (off : zero.eval w=false) :
    number (increment word zero).sums ((increment word zero).program.eval w)=number word w+1 := by
  let front := bits word w
  let pairs := incrementPairs word zero
  have values : WordCircuits.inputs pairs w=(front++[false]).zip (true::List.replicate word.length false) := by
    have same : (fun p : Wire n × Wire n => (p.1.eval w,p.2.eval w))=
        Prod.map (fun a : Wire n => a.eval w) (fun a : Wire n => a.eval w) := by
      funext p
      cases p <;> rfl
    simpa [pairs,incrementPairs,front,bits,WordCircuits.inputs,off,List.map_append,List.map_replicate,same]
      using (List.zip_map (f:=fun a : Wire n => a.eval w) (g:=fun a : Wire n => a.eval w)
        (l₁:=word++[zero]) (l₂:=zero.neg::List.replicate word.length zero)).symm
  have l : pairs.length=word.length+1 := by simp [pairs,incrementPairs,List.length_zip]
  have fit : (front++[false]).length=(true::List.replicate word.length false).length := by simp [front,bits]
  have first : value ((WordCircuits.inputs pairs w).map Prod.fst)=number word w := by
    rw [values,List.map_fst_zip (by omega),ValuePrecedenceBits.value_append_zero]
    rfl
  have second : value ((WordCircuits.inputs pairs w).map Prod.snd)=1 := by
    rw [values,List.map_snd_zip (by omega)]
    have allZero := ValuePrecedenceBits.value_append_zeros [] word.length
    simp only [List.nil_append] at allZero
    simp [value,allZero]
  have range := WordCircuits.value_bound front
  have bitLength : front.length=word.length := List.length_map _
  rw [bitLength] at range
  have fits : value ((WordCircuits.inputs pairs w).map Prod.fst)+
      value ((WordCircuits.inputs pairs w).map Prod.snd)+(zero.eval w).toNat < 2^pairs.length := by
    rw [first,second,off,l,Nat.pow_succ]
    change value front+1+0<2^word.length*2
    have positive := Nat.two_pow_pos word.length
    omega
  exact (WordCircuits.no_overflow pairs zero w fits).2.trans (by simp [first,second,off])

end NPFormal.NormalizedWordGates
