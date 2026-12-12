import WalkWords
import OrdinalBits
import NPFormal.UnsignedBoundClauses
import NPFormal.TypedCNF
import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkSingletonCNF
open WalkWords WalkPadding

def singleton (g : WalkWords.Instance) (k : g.minimum≤1) (v : Fin g.n) : Solutions (boundedProblem false) g := by
  have size : 1≤g.n := by have := v.isLt; omega
  refine ⟨⟨1,fun _ => v⟩,⟨Nat.max_le.mpr ⟨Nat.le_refl _,k⟩,size⟩,?_⟩
  constructor
  · intro i j _
    apply Fin.ext
    have a : i.val<1 := i.isLt
    have b : j.val<1 := j.isLt
    omega
  · intro i j step
    have before : j.val<1 := j.isLt
    omega
  · intro _ _ _ _ impossible
    have falseBound : 2≤1 := impossible
    omega
  · intro impossible
    exact Bool.noConfusion impossible
  · intro impossible
    exact Bool.noConfusion impossible

theorem singleton_length (g : WalkWords.Instance) (empty : ∀ a b,g.adjacent a b=false)
    (w : Solutions (boundedProblem false) g) : w.val.1=1 := by
  have low : 1≤w.val.1 := Nat.le_trans (Nat.le_max_left _ _) w.property.1.1
  by_cases wide : 2≤w.val.1
  · have edge := w.property.2.steps ⟨0,by omega⟩ ⟨1,by omega⟩ rfl
    rw [empty] at edge
    contradiction
  · omega

def vertices (g : WalkWords.Instance) (k : g.minimum≤1) (empty : ∀ a b,g.adjacent a b=false) :
    WitnessEquiv (Solutions (boundedProblem false) g) (Fin g.n) where
  encode w := w.val.2 ⟨0,by have := singleton_length g empty w; omega⟩
  decode := singleton g k
  decode_encode w := by
    have fixed := singleton_length g empty w
    apply Subtype.ext
    apply Sigma.ext fixed.symm
    apply word_heq fixed.symm
    intro _ j _
    have z : (⟨0,by omega⟩ : Fin w.val.1)=j := Fin.ext (by have := j.isLt; omega)
    exact congrArg w.val.2 z
  encode_decode _ := rfl

def rankCNF (n : Nat) : CNF :=
  FiniteCNF.formula (OrdinalBits.width n) (UnsignedBoundClauses.bounded (OrdinalBits.width n) (n-1))

def narrow (n : Nat) : NumericRoutes.threeSatProblem.Instance := TypedCNF.exactPrefix.map (rankCNF n)

def rankCode (n : Nat) (positive : 0<n) : WitnessEquiv (Fin n) (Solutions satProblem (rankCNF n)) := by
  let w := OrdinalBits.width n
  have fits : n≤2^w := OrdinalBits.fits n
  let widen : WitnessEquiv (Fin n) {i : Fin (2^w) // i.val<n} :=
    ⟨fun i => ⟨⟨i.val,Nat.lt_of_lt_of_le i.isLt fits⟩,i.isLt⟩,fun i => ⟨i.val.val,i.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let back := BitCodes.equivalence w
  refine widen.trans (((back.symm).restrict _ _ ?_).trans (FiniteCNF.formulaWitnesses _ _))
  intro i
  change i.val<n ↔ GadgetSubstitution.evaluate .cnf (UnsignedBoundClauses.bounded w (n-1)) (back.decode i)=true
  have bound : n-1<2^w := by omega
  rw [UnsignedBoundClauses.bounded_valid _ _ bound]
  have round : BitCodes.encode w (back.decode i)=i.val := congrArg Fin.val (back.encode_decode i)
  rw [round]
  omega

theorem rank_bit (n : Nat) (positive : 0<n) (i : Fin n) (j : Fin (OrdinalBits.width n)) :
    ((rankCode n positive).encode i).val j=i.val.testBit j.val := rfl

def exact (g : WalkWords.Instance) (k : g.minimum≤1) (empty : ∀ a b,g.adjacent a b=false) (positive : 0<g.n) :
    WitnessEquiv (Solutions (boundedProblem false) g) (Solutions satProblem (rankCNF g.n)) :=
  (vertices g k empty).trans (rankCode g.n positive)

def exactThree (g : WalkWords.Instance) (k : g.minimum≤1) (empty : ∀ a b,g.adjacent a b=false) (positive : 0<g.n) :
    WitnessEquiv (Solutions (boundedProblem false) g) (Solutions NumericRoutes.threeSatProblem (narrow g.n)) :=
  (exact g k empty positive).trans (TypedCNF.exactPrefix.witnesses (rankCNF g.n))

theorem exact_minimum (g : WalkWords.Instance) (k : g.minimum≤1) (empty : ∀ a b,g.adjacent a b=false)
    (target : CNF) (codec : WitnessEquiv (Solutions (boundedProblem false) g) (Solutions satProblem target)) :
    (rankCNF g.n).n≤target.n := by
  let map := (vertices g k empty).symm.trans codec
  let codes := BitCodes.equivalence target.n
  apply (OrdinalBits.width_le_iff g.n target.n).mpr
  exact FiniteGraphCounts.retained_vertices (fun i => codes.encode (map.encode i).val) (fun _ _ same =>
    map.encode_injective (Subtype.ext (codes.encode_injective same)))

end NPFormal.WalkSingletonCNF
