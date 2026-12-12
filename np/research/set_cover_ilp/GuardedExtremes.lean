import GuardedCoverage
import NPFormal.ILPCountBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GuardedExtremes
open BinaryILP

def rejectedCover : Problem where
  Instance := {p : SetInstance // GuardedCoverage.rejects p}
  Witness p := Fin p.val.rows → Bool
  valid p := Covers p.val

def emptyUniform (q : Nat) (positive : 0<q) : UniformReduction rejectedCover BinaryILP.problem where
  map _ := falseInstance
  factor _ := q
  positive _ := positive
  witnesses p :=
    let impossible := GuardedCoverage.rejects_empty p.val p.property
    { encode w := (false_empty w).elim
      decode w := (impossible w.1.val w.1.property).elim
      decode_encode w := (false_empty w).elim
      encode_decode w := (impossible w.1.val w.1.property).elim }

def singletonCover : Problem where
  Instance := {p : SetInstance // p.bound=0 ∧ p.elements=0}
  Witness p := Fin p.val.rows → Bool
  valid p := Covers p.val

def sole (p : singletonCover.Instance) : Solutions singletonCover p :=
  (GuardedCoverage.singletonWitnesses p.val p.property.1 p.property.2).decode
    ⟨emptyWord,true_accepts emptyWord⟩

theorem sole_unique (p : singletonCover.Instance) (word : Solutions singletonCover p) :
    word=sole p := Subtype.ext (GuardedCoverage.zero_only p.val p.property.1 word.val word.property)

def freeBit : BinaryILP.Instance := pack 1 []

private def asTag (word : Fin 1 → Bool) : Fin 2 := if word 0 then 1 else 0
private def asWord (tag : Fin 2) : Fin 1 → Bool := fun _ => decide (tag.val=1)

private theorem asWord_asTag (word : Fin 1 → Bool) : asWord (asTag word)=word := by
  funext i
  have zero : i=0 := by
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  subst i
  cases h : word 0 <;> simp [asWord,asTag,h]

private theorem asTag_asWord (tag : Fin 2) : asTag (asWord tag)=tag := by
  have bound := tag.isLt
  by_cases one : tag.val=1
  · have eq : tag=1 := Fin.ext one
    subst tag
    decide
  · have eq : tag=0 := Fin.ext (by omega)
    subst tag
    decide

/-- This codec works for any exact singleton source, including covered zero budgets. -/
def duplicate {A : Type} (only : A) (unique : ∀ a, a=only) :
    WitnessEquiv (Solutions BinaryILP.problem freeBit) (A × Fin 2) where
  encode w := (only,asTag w.val)
  decode pair := ⟨asWord pair.2,rfl⟩
  decode_encode w := Subtype.ext (asWord_asTag w.val)
  encode_decode pair := Prod.ext (unique pair.1).symm (asTag_asWord pair.2)

def singletonUniform : UniformReduction singletonCover BinaryILP.problem where
  map _ := freeBit
  factor _ := 2
  positive _ := by decide
  witnesses p := duplicate (sole p) (sole_unique p)

theorem free_count : ILPCountBounds.models freeBit=2 := by decide

theorem free_parameters : GuardedCoverage.dimensions freeBit=(1,0,0,1,1,0) := by decide

theorem singleton_minimum (target : BinaryILP.Instance) (q : Nat) (strict : 1<q)
    (scaled : ILPCountBounds.models target=q) : ILPCosts.Below freeBit target := by
  have capacity := CountCubes.count_le (ILPCountBounds.truth target)
  change ILPCountBounds.models target ≤ 2^target.n at capacity
  have some : 1≤target.n := by
    apply Nat.le_of_not_gt
    intro small
    have zero : target.n=0 := by omega
    rw [scaled,zero,Nat.pow_zero] at capacity
    omega
  exact ⟨some,Nat.zero_le _,Nat.zero_le _,target.coefficientPositive,target.rhsPositive,Nat.zero_le _⟩

theorem exact_dominates : ILPCosts.Below trueInstance freeBit :=
  ILPCosts.true_minimum freeBit

end NPFormal.GuardedExtremes
