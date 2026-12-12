import NormalizedWordGates
import NPFormal.PrefixClauses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NormalizedGrowCheck
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open NormalizedWordGates
open RawColorGates (Wire)

def liftWord {n N : Nat} (p : Program n N) (word : List (Wire n)) : List (Wire N) := word.map p.liftLiteral

theorem lift_number {n N : Nat} (p : Program n N) (word : List (Wire n)) (w : Fin n → Bool) :
    number (liftWord p word) (p.eval w)=number word w := by
  simp [number,bits,liftWord,List.map_map,Function.comp_def]

structure Comparisons {n : Nat} (narrow : Bool) (x : List (Wire n)) (ys : List (List (Wire n))) where
  dim : Nat
  program : Program n dim
  bits : List (Wire dim)
  reads : ∀ w,NormalizedWordGates.bits bits (program.eval w)=ys.map (fun y => decide (number y w=number x w))
  bounded : narrow=true → Program.Bounded program 3

/-- Compare one word to the previous increments, in input order. -/
def comparisons {n : Nat} (narrow : Bool) (x : List (Wire n)) (ys : List (List (Wire n)))
    (width : ∀ y∈ys,y.length=x.length) : Comparisons narrow x ys := by
  cases ys with
  | nil => exact ⟨n,.nil n,[],fun _ => rfl,fun _ => trivial⟩
  | cons y rest =>
    let first := comparison narrow y x
    let word := liftWord first.program x
    let older := rest.map (liftWord first.program)
    let tail := comparisons narrow word older (by
      intro z existsZ
      obtain ⟨item,present,rfl⟩ := List.mem_map.mp existsZ
      simpa only [liftWord,word,List.length_map] using width item (List.mem_cons_of_mem _ present))
    refine ⟨tail.dim,first.program.concat tail.program,tail.program.liftLiteral first.output::tail.bits,?_,
      fun h => Program.concat_bounded _ _ 3 (first.bounded h) (tail.bounded h)⟩
    intro w
    simp only [NormalizedWordGates.bits,List.map_cons,Program.concat_eval,Program.liftLiteral_eval]
    change first.output.eval (first.program.eval w) :: NormalizedWordGates.bits tail.bits
      (tail.program.eval (first.program.eval w)) = _
    rw [comparison_correct narrow y x (width y List.mem_cons_self),tail.reads]
    simp [older,word,List.map_map,Function.comp_def,lift_number]
termination_by ys.length
decreasing_by simp_all [older]

structure Check {n : Nat} (narrow : Bool) (word : List (Wire n)) (zero : Wire n) (older : List (List (Wire n))) where
  dim : Nat
  script : Script n dim
  valid_eq : ∀ w,zero.eval w=false →
    valid script w=(decide (number word w=0) || older.any (fun y => decide (number y w=number word w)))
  bounded : narrow=true → Bounded script 3

def check {n : Nat} (narrow : Bool) (word : List (Wire n)) (zero : Wire n) (older : List (List (Wire n)))
    (width : ∀ y∈older,y.length=word.length+1) : Check narrow word zero older := by
  let first := CircuitGateBlocks.orGate narrow word
  let tail := comparisons narrow (liftWord first.program (word++[zero])) (older.map (liftWord first.program)) (by
    intro z existsZ
    obtain ⟨item,present,rfl⟩ := List.mem_map.mp existsZ
    simpa only [liftWord,List.length_map,List.length_append,List.length_cons,List.length_nil] using width item present)
  let gates := first.program.concat tail.program
  let row := (tail.program.liftLiteral first.output).neg::tail.bits
  let final := PrefixClauses.emit narrow row
  refine ⟨final.dimension,concat (.pure gates) final.script,?_,fun h => ?_⟩
  · intro w off
    rw [concat_valid,PrefixClauses.emit_valid]
    simp only [valid,guards,evaluate,List.all_nil,Bool.true_and]
    change (row.any (fun l => l.eval (gates.eval w)))=_
    have nums : NormalizedWordGates.bits tail.bits (gates.eval w)=
        older.map (fun y => decide (number y w=number word w)) := by
      have padded : number (word++[zero]) w=number word w := by
        simp [number,bits,off,ValuePrecedenceBits.value_append_zero]
      rw [show gates.eval w=tail.program.eval (first.program.eval w) from Program.concat_eval ..,tail.reads]
      simp [List.map_map,Function.comp_def,lift_number,padded]
    have zeroOut : (tail.program.liftLiteral first.output).neg.eval (gates.eval w)=decide (number word w=0) := by
      rw [eval_neg,show gates.eval w=tail.program.eval (first.program.eval w) from Program.concat_eval ..,
          Program.liftLiteral_eval,CircuitGateBlocks.or_value]
      apply Bool.eq_iff_iff.mpr
      have none : word.any (fun l => l.eval w)=false ↔ number word w=0 := by
        simpa [number,bits,List.any_map,Function.comp_def] using zero_value (NormalizedWordGates.bits word w)
      have neg : !(word.any (fun l => l.eval w))=true ↔ word.any (fun l => l.eval w)=false := by
        cases word.any (fun l => l.eval w) <;> decide
      exact (neg.trans none).trans ⟨decide_eq_true,of_decide_eq_true⟩
    change ((tail.program.liftLiteral first.output).neg.eval (gates.eval w) ||
      tail.bits.any (fun l => l.eval (gates.eval w)))=_
    rw [zeroOut,show tail.bits.any (fun l => l.eval (gates.eval w))=
      (NormalizedWordGates.bits tail.bits (gates.eval w)).any id from by simp [NormalizedWordGates.bits,List.any_map,Function.comp_def],nums]
    simp [List.any_map,Function.comp_def]
  · exact concat_bounded _ _ 3 (Program.concat_bounded _ _ 3 (first.bounded h) (tail.bounded h)) (by
      subst narrow
      exact PrefixClauses.bounded row)

end NPFormal.NormalizedGrowCheck
