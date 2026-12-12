import NPFormal.WeightedRows
import NPFormal.PrefixClauses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WordEquality
open GadgetSubstitution FunctionalBlocks GuardedPrograms

theorem complement (word : List Bool) :
    WordCircuits.value (word.map Bool.not)+WordCircuits.value word=2^word.length-1 := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    have positive := Nat.two_pow_pos rest.length
    cases b <;> simp only [List.map_cons,Bool.not_false,Bool.not_true,WordCircuits.value,
      Bool.toNat_false,Bool.toNat_true,Nat.zero_add,List.length_cons,Nat.pow_succ] <;> omega

def lowerWords {n m : Nat} (s : Script n m) (word : List (Signed (Fin n))) : List (Signed (Fin m)) :=
  word.map (fun x => liftLiteral s x.neg)

theorem lower_eval {n m : Nat} (s : Script n m) (word : List (Signed (Fin n))) (x : Fin n → Bool) :
    (lowerWords s word).map (fun l => l.eval (Program.eval (program s) x))=
      (word.map (fun l => l.eval x)).map Bool.not := by
  simp [lowerWords,List.map_map,Function.comp_def]

def compare {n : Nat} (word : List (Signed (Fin n))) (target : Nat) (rail : Signed (Fin n)) :
    PrefixClauses.Result n :=
  let upper := ConstantComparison.compileLSB word target rail
  let lower := ConstantComparison.compileLSB (lowerWords upper.script word) (2^word.length-1-target)
    (liftLiteral upper.script rail)
  ⟨lower.dimension,concat upper.script lower.script⟩

theorem compare_valid {n : Nat} (word : List (Signed (Fin n))) (target : Nat) (rail : Signed (Fin n))
    (x : Fin n → Bool) (atRail : rail.eval x=true) (fits : target<2^word.length) :
    valid (compare word target rail).script x=true ↔ WordCircuits.value (word.map (fun l => l.eval x))=target := by
  let upper := ConstantComparison.compileLSB word target rail
  let lower := ConstantComparison.compileLSB (lowerWords upper.script word) (2^word.length-1-target)
    (liftLiteral upper.script rail)
  have fitsLower : 2^word.length-1-target<2^(lowerWords upper.script word).length := by
    rw [lowerWords,List.length_map]
    omega
  change valid (concat upper.script lower.script) x=true ↔ _
  rw [concat_valid]
  change (valid (ConstantComparison.compileLSB word target rail).script x &&
    valid (ConstantComparison.compileLSB (lowerWords upper.script word) (2^word.length-1-target)
      (liftLiteral upper.script rail)).script (Program.eval (program upper.script) x))=true ↔ _
  rw [ConstantComparison.compileLSB_valid _ _ _ fits,
    ConstantComparison.compileLSB_valid _ _ _ fitsLower,lower_eval]
  simp only [liftLiteral_eval,atRail,Bool.not_true,Bool.false_or,Bool.and_eq_true]
  let code := word.map (fun l => l.eval x)
  have sum := complement code
  have width : code.length=word.length := List.length_map _
  rw [width] at sum
  change (decide (WordCircuits.value code≤target)=true ∧
    decide (WordCircuits.value (code.map Bool.not)≤2^word.length-1-target)=true) ↔ _
  constructor
  · intro h
    have up := of_decide_eq_true h.1
    have lo := of_decide_eq_true h.2
    change WordCircuits.value code=target
    omega
  · intro h
    change WordCircuits.value code=target at h
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩

theorem compare_bounded {n : Nat} (word : List (Signed (Fin n))) (target : Nat) (rail : Signed (Fin n)) :
    Bounded (compare word target rail).script 3 :=
  concat_bounded _ _ 3 (ConstantComparison.bounded _ _) (ConstantComparison.bounded _ _)

end NPFormal.WordEquality
