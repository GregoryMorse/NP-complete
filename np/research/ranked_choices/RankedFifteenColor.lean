import FiveCycleColorTape
import RankedFifteenFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankedFifteenColor
open ThreeColorWords ThreeColorExtension FiveCycleColorTape
open RankedFifteenBounds (amount positive)

def exactGraph (b : Nat) : Graph := tape (b-1)

def exactCode (b : Nat) (live : 0<b) :
    WitnessEquiv (Fin (amount b)) (Solutions RawColorWords.three (exactGraph b)) :=
  (WitnessEquiv.finCast (by
    unfold amount
    have eq : b-1+1=b := by omega
    calc
      15*2^b = 15*2^(b-1+1) := congrArg (fun d : Nat => 15*2^d) eq.symm
      _ = 30*2^(b-1) := by rw [Nat.pow_succ]; omega)).trans
    ((rawRank (b-1)).trans (labeled _).symm)

def strictGraph (b : Nat) : Graph := if b=0 then cycle else append (exactGraph b) none
def factor (b : Nat) : Nat := if b=0 then 2 else 3

theorem factor_strict (b : Nat) : 1<factor b := by unfold factor; split <;> decide

def strictCode (b : Nat) :
    WitnessEquiv (Fin (amount b) × Fin (factor b)) (Solutions RawColorWords.three (strictGraph b)) := by
  by_cases zero : b=0
  · subst b
    exact (WitnessEquiv.finProduct 15 2 (by decide)).trans
      ((rawRank 0).trans (labeled cycle).symm)
  · rw [strictGraph,ite_eq_right zero,factor,ite_eq_right zero]
    exact (((exactCode b (Nat.pos_of_ne_zero zero)).trans (labeled _)).product (WitnessEquiv.refl Color)).trans
      ((isolate _).symm.trans (labeled _).symm)

def normGraph (b : Nat) : Graph := append (tape b) none

theorem normRoom (b : Nat) : 2≤(normGraph b).n := by
  have := room b
  change 2≤(tape b).n+1
  omega

theorem normEdge (b : Nat) :
    (normGraph b).adjacent (first _ (normRoom b)) (second _ (normRoom b))=true :=
  (append_first (tape b) none (room b)).trans (first_edge b)

def normCode (b : Nat) : WitnessEquiv (Fin (amount b)) (Solutions normalizedProblem (normGraph b)) :=
  (WitnessEquiv.finCast (by unfold amount; omega)).trans
    ((addDigit (by decide : 0<3) (pinRank b) (pinnedIsolate (tape b) (room b))).trans
      (pinnedNormalized _ (normRoom b) (normEdge b)))

def normStrictCode (b : Nat) :
    WitnessEquiv (Fin (amount b) × Fin 3) (Solutions normalizedProblem (append (normGraph b) none)) :=
  (((normCode b).trans (pinnedNormalized _ (normRoom b) (normEdge b)).symm).product
    (WitnessEquiv.refl Color)).trans ((pinnedIsolate (normGraph b) (normRoom b)).symm.trans
      (pinnedNormalized _ (by have := normRoom b; change 2≤(normGraph b).n+1; omega)
        (by rw [append_first _ _ (normRoom b),normEdge])))

def lowerWords {P : Problem} (b : P.Instance → Nat) (live : ∀ p, 0<b p)
    (source : ∀ p : P.Instance, WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    ParsimoniousReduction P RawColorWords.three :=
  ⟨fun p => exactGraph (b p),fun p => (source p).trans (exactCode (b p) (live p))⟩

def taggedWords {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance, WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    UniformReduction P RawColorWords.three where
  map p := strictGraph (b p)
  factor p := factor (b p)
  positive p := by have := factor_strict (b p); omega
  witnesses p := (((source p).product (WitnessEquiv.refl _)).trans (strictCode (b p))).symm

def normalized {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance, WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    ParsimoniousReduction P normalizedProblem :=
  ⟨fun p => normGraph (b p),fun p => (source p).trans (normCode (b p))⟩

def normalizedTagged {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance, WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    UniformReduction P normalizedProblem where
  map p := append (normGraph (b p)) none
  factor _ := 3
  positive _ := by decide
  witnesses p := (((source p).product (WitnessEquiv.refl _)).trans (normStrictCode (b p))).symm

def emptyGraph : Graph := ⟨0,fun _ _ => false,fun _ _ => rfl⟩

def decision {P Q : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance, WitnessEquiv (Solutions P p) (Fin (amount (b p))))
    (target : Q.Instance) (w : Solutions Q target) : DecisionReduction P Q :=
  ⟨fun _ => target,fun p => ⟨fun _ => ⟨w⟩,fun _ => ⟨(source p).decode ⟨0,positive (b p)⟩⟩⟩⟩

def rawDecision {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance, WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    DecisionReduction P RawColorWords.three :=
  decision b source emptyGraph ⟨Fin.elim0,fun i => Fin.elim0 i,fun a => Fin.elim0 a⟩

def normDecision {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance, WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    DecisionReduction P normalizedProblem :=
  decision b source emptyGraph ⟨Fin.elim0,fun a => Fin.elim0 a,fun a => Fin.elim0 a⟩

def vector (g : Graph) := (g.n,(edges g).length)

theorem exact_vector (b : Nat) (live : 0<b) : vector (exactGraph b)=(b+4,b+4) := by
  simp only [vector,exactGraph,order,tape_edges]
  rw [show 5+(b-1)=b+4 by omega]

theorem strict_vector (b : Nat) : vector (strictGraph b)=
    if b=0 then (5,5) else (b+5,b+4) := by
  by_cases zero : b=0
  · subst b
    decide +kernel
  · rw [strictGraph,ite_eq_right zero,ite_eq_right zero]
    have h := exact_vector b (Nat.pos_of_ne_zero zero)
    have vertices := congrArg Prod.fst h
    have size := congrArg Prod.snd h
    unfold vector
    rw [edge_count]
    change ((exactGraph b).n+1,(edges (exactGraph b)).length+0)=(b+5,b+4)
    change (exactGraph b).n=b+4 at vertices
    change (edges (exactGraph b)).length=b+4 at size
    exact Prod.ext (by omega) (by omega)

theorem normalized_vector (b : Nat) : vector (normGraph b)=(b+6,b+5) := by
  unfold vector normGraph
  rw [edge_count,tape_edges]
  change ((tape b).n+1,5+b+0)=(b+6,b+5)
  rw [order,show 5+b+1=b+6 by omega,show 5+b+0=b+5 by omega]

theorem normalized_strict_vector (b : Nat) : vector (append (normGraph b) none)=(b+7,b+5) := by
  have h := normalized_vector b
  have vertices := congrArg Prod.fst h
  have size := congrArg Prod.snd h
  change (normGraph b).n=b+6 at vertices
  change (edges (normGraph b)).length=b+5 at size
  unfold vector
  rw [edge_count]
  change ((normGraph b).n+1,(edges (normGraph b)).length+0)=(b+7,b+5)
  exact Prod.ext (by omega) (by omega)

end NPFormal.RankedFifteenColor
