import RankedFifteenFrontier
import RankedILPMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankedFifteenILP
open RankedFifteenBounds (amount)
open RankedFifteenFrontier (next_amount)
open RankedILPInterval
open BinaryILP (Instance problem nonzeros payload)

theorem split_twos (b : Nat) : CountRecoverySearch.splitTwos (amount b)=(b,15) := by
  induction b with
  | zero => decide +kernel
  | succ b ih =>
    change CountRecoverySearch.splitTwos (amount (b+1))=(b+1,15)
    rw [next_amount,CountRecoverySearch.splitTwos]
    have pos := RankedFifteenBounds.positive b
    rw [dite_eq_left (by omega : 0<amount b*2 ∧ amount b*2%2=0),
      show amount b*2/2=amount b by omega,ih]

theorem ilp_layout (b : Nat) : emit (amount b)=positiveLayout b 15 := by
  rw [emit,ite_eq_left (RankedFifteenBounds.positive b),split_twos]

def vector (p : Instance) : List Nat :=
  [p.n,p.rows.length,nonzeros p,p.coefficientBits,p.rhsBits,payload p]

theorem exact_vector (b : Nat) : vector (emit (amount b))=[b+4,1,4,1,1,b+5] := by
  have dims := RankedILPMinimum.positive_parameters b 15 (by decide)
  rw [ilp_layout]
  obtain ⟨n,m,nz,bA,bR,bits⟩ := dims
  simp only [vector,n,m,nz,bA,bR,bits]
  simp [show OrdinalBits.width 15=4 by decide +kernel,
    show RankedILPFields.coefficientWidth 15=1 by decide +kernel]

theorem strict_vector (b : Nat) : vector (emit (amount b*2))=[b+5,1,4,1,1,b+6] := by
  rw [← next_amount,exact_vector]

theorem exact_minimum (b : Nat) (p : Instance) (same : ILPCountBounds.models p=amount b) :
    ILPCosts.Below (emit (amount b)) p := by
  apply RankedILPMinimum.dense_minimum_with_one_bit _ p same
  have dim := congrArg (fun tape : List Nat => tape[3]!) (exact_vector b)
  exact dim

/-- Every strict divisor is included, with no row layout or coefficient restriction. -/
theorem strict_minimum (b f : Nat) (p : Instance) (strict : 1<f)
    (same : ILPCountBounds.models p=amount b*f) : ILPCosts.Below (emit (amount b*2)) p := by
  let t := emit (amount b*2)
  have dims := strict_vector b
  have nT : t.n=b+5 := congrArg (fun tape : List Nat => tape[0]!) dims
  have mT : t.rows.length=1 := congrArg (fun tape : List Nat => tape[1]!) dims
  have nzT : nonzeros t=4 := congrArg (fun tape : List Nat => tape[2]!) dims
  have bwT : t.coefficientBits=1 := congrArg (fun tape : List Nat => tape[3]!) dims
  have brT : t.rhsBits=1 := congrArg (fun tape : List Nat => tape[4]!) dims
  have nE : (emit (amount b)).n=b+4 :=
    congrArg (fun tape : List Nat => tape[0]!) (exact_vector b)
  have dimsP := strict_variable_minimum (amount b) f (RankedFifteenBounds.positive b) strict p same
  rw [nE] at dimsP
  have dn : t.n≤p.n := by rw [nT]; exact dimsP
  have divides : 15 ∣ ILPCountBounds.models p := by
    refine ⟨2^b*f,?_⟩
    simpa only [amount,Nat.mul_assoc] using same
  have dm : t.rows.length≤p.rows.length :=
    mT.symm ▸ RankedILPMinimum.row_needed p 15 (by decide) (by decide) divides
  have live : 0<ILPCountBounds.models p := by
    rw [same]
    exact Nat.mul_pos (RankedFifteenBounds.positive b) (by omega)
  have dz : nonzeros t≤nonzeros p :=
    nzT.symm ▸ RankedILPMinimum.nonzero_lower p 15 (by decide) live divides
  have da : t.coefficientBits≤p.coefficientBits := bwT.symm ▸ p.coefficientPositive
  have dr : t.rhsBits≤p.rhsBits := brT.symm ▸ p.rhsPositive
  exact ⟨dn,dm,dz,da,dr,Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul dn dm) da) (Nat.mul_le_mul dm dr)⟩

def exact {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    ParsimoniousReduction P problem :=
  ⟨fun p => emit (amount (b p)),fun p => (source p).trans (code (amount (b p)))⟩

def strict {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    UniformReduction P problem where
  map p := emit (amount (b p)*2)
  factor _ := 2
  positive _ := by decide
  witnesses p := (((source p).product (WitnessEquiv.refl (Fin 2))).trans
    (taggedCode (amount (b p)) 2 (by decide))).symm

def decision {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    DecisionReduction P problem where
  map _ := BinaryILP.trueInstance
  correct p := ⟨fun _ => ⟨⟨BinaryILP.emptyWord,BinaryILP.true_accepts _⟩⟩,fun _ =>
    ⟨(source p).decode ⟨0,RankedFifteenBounds.positive (b p)⟩⟩⟩

end NPFormal.RankedFifteenILP
