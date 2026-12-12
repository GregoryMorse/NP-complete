import RankedFifteenBounds
import RankedProductCNF
import NPFormal.Numeric.NumericRoutes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankedFifteenCNF
open GadgetSubstitution
open RankedFifteenBounds (amount)
open NumericRoutes (threeSatProblem)

def radices (b : Nat) : List Nat :=
  if 2≤b then [6,10,2^(b-2)] else [3,5,2^b]

theorem live (b : Nat) : ∀ d ∈ radices b, 0<d := by
  unfold radices
  split <;> simp [Nat.two_pow_pos]

theorem radices_count (b : Nat) : (radices b).prod=amount b := by
  by_cases large : 2≤b
  · have eq : 2^b=2^(b-2)*4 := by
      conv => lhs; rw [show b=b-2+2 by omega,Nat.pow_add]
    rw [radices,ite_eq_left large,amount,eq]
    simp [Nat.mul_assoc]
    omega
  · simp [radices,large,amount,Nat.mul_assoc]
    omega

theorem power_width (b : Nat) : OrdinalBits.width (2^b)=b := by
  apply Nat.le_antisymm ((OrdinalBits.width_le_iff _ _).mpr (Nat.le_refl _))
  apply Nat.le_of_not_gt
  intro small
  have impossible := (OrdinalBits.width_le_iff (2^b) (OrdinalBits.width (2^b))).mp (Nat.le_refl _)
  have strict := Nat.pow_lt_pow_right (by decide : 1<(2 : Nat)) small
  omega

theorem power_lengths (b : Nat) : RankedCNF.cutoffLengths b (2^b-1)=[] := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have pow := Nat.two_pow_pos b
    rw [Nat.pow_succ,RankedCNF.cutoffLengths,ite_eq_right (by omega),
      show 2^b*2-1-2^b=2^b-1 by omega,ih]
    rfl

theorem variables (b : Nat) : RankedProductCNF.width (radices b)=b+5 := by
  by_cases large : 2≤b
  · rw [radices,ite_eq_left large]
    change 3+(4+(OrdinalBits.width (2^(b-2))+0))=b+5
    rw [power_width]
    omega
  · rw [radices,ite_eq_right large]
    change 2+(3+(OrdinalBits.width (2^b)+0))=b+5
    rw [power_width]
    omega

private theorem lengths_power (b : Nat) :
    RankedProductCNF.lengths [2^b]=[] := by
  simp [RankedProductCNF.lengths,Nat.ne_of_gt (Nat.two_pow_pos b),power_width,power_lengths]

theorem lengths (b : Nat) : (RankedProductCNF.rows (radices b)).map List.length=[2,2,2] := by
  rw [RankedProductCNF.row_lengths]
  have append (a c b : Nat) : RankedProductCNF.lengths [a,c,2^b]=RankedProductCNF.lengths [a,c] := by
    change RankedProductCNF.lengths ([a,c]++[2^b])=_
    simp only [RankedProductCNF.lengths,List.flatMap_append,
      show ([2^b] : List Nat).flatMap _=[] from lengths_power b,List.append_nil]
  unfold radices
  split
  · exact (append 6 10 _).trans (by decide)
  · exact (append 3 5 _).trans (by decide)

def exactRows (b : Nat) := RankedProductCNF.rows (radices b)
def strictRows (b : Nat) := CNFFreeBit.rows (exactRows b)

theorem strict_lengths (b : Nat) : (strictRows b).map List.length=[2,2,2] := by
  unfold strictRows CNFFreeBit.rows
  rw [(substitution_sizes _ _).2]
  exact lengths b

def vector {n : Nat} (rows : Formula (Fin n)) : List Nat :=
  [n,rows.length,(rows.map List.length).sum,ClauseCosts.width rows]

theorem exact_vector (b : Nat) : vector (exactRows b)=[b+5,3,6,2] := by
  unfold vector
  have h := lengths b
  change (exactRows b).map List.length=[2,2,2] at h
  have rows := congrArg List.length h
  simp only [List.length_map] at rows
  simp only [ClauseCosts.width,h,rows,variables]
  rfl

theorem strict_vector (b : Nat) : vector (strictRows b)=[b+6,3,6,2] := by
  unfold vector
  have h := strict_lengths b
  have rows := congrArg List.length h
  simp only [List.length_map] at rows
  simp only [ClauseCosts.width,h,rows,variables]
  congr

def narrow {n : Nat} (rows : Formula (Fin n)) (bounded : ClauseCosts.width rows≤3) :
    threeSatProblem.Instance :=
  ⟨FiniteCNF.formula n rows,fun row member => by
    obtain ⟨original,present,rfl⟩ := List.mem_map.mp member
    change (original.map (fun l => (⟨l.var,l.positive⟩ : Literal n))).length≤3
    rw [List.length_map]
    exact (ClauseCosts.width_le rows 3).mp bounded original present⟩

theorem exact_width (b : Nat) : ClauseCosts.width (exactRows b)≤3 := by
  have w := congrArg (fun values : List Nat => values[3]!) (exact_vector b)
  change ClauseCosts.width (exactRows b)=2 at w
  omega

theorem strict_width (b : Nat) : ClauseCosts.width (strictRows b)≤3 := by
  have w := congrArg (fun values : List Nat => values[3]!) (strict_vector b)
  change ClauseCosts.width (strictRows b)=2 at w
  omega

def exactTarget (b : Nat) : threeSatProblem.Instance := narrow (exactRows b) (exact_width b)
def strictTarget (b : Nat) : threeSatProblem.Instance := narrow (strictRows b) (strict_width b)
def decisionTarget : threeSatProblem.Instance := narrow ([] : Formula (Fin 0)) (by decide)

def rank (b : Nat) : WitnessEquiv (Fin (amount b)) (DisjointCNF.Models (exactRows b)) :=
  (WitnessEquiv.finCast (radices_count b).symm).trans (RankedProductCNF.rawCode (radices b) (live b))

def exactCode (b : Nat) : WitnessEquiv (Fin (amount b)) (Solutions threeSatProblem (exactTarget b)) :=
  (rank b).trans (FiniteCNF.formulaWitnesses _ _)

def strictCode (b : Nat) :
    WitnessEquiv (Solutions threeSatProblem (strictTarget b)) (Fin (amount b) × Fin 2) :=
  (FiniteCNF.formulaWitnesses _ (strictRows b)).symm.trans
    ((CNFFreeBit.modelEquiv (exactRows b)).trans ((rank b).symm.product WitnessEquiv.boolFin))

theorem exact_count (b : Nat) : CountCubes.count (evaluate .cnf (exactRows b))=amount b :=
  (RankedProductCNF.emitted_count (radices b) (live b)).trans (radices_count b)

theorem strict_count (b : Nat) : CountCubes.count (evaluate .cnf (strictRows b))=amount b*2 :=
  (CNFFreeBit.count_factor (exactRows b)).trans (congrArg (·*2) (exact_count b))

def exact {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    ParsimoniousReduction P threeSatProblem :=
  ⟨fun p => exactTarget (b p),fun p => (source p).trans (exactCode (b p))⟩

def strict {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    UniformReduction P threeSatProblem where
  map p := strictTarget (b p)
  factor _ := 2
  positive _ := by decide
  witnesses p := (strictCode (b p)).trans ((source p).symm.product (WitnessEquiv.refl (Fin 2)))

def decision {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    DecisionReduction P threeSatProblem where
  map _ := decisionTarget
  correct p := ⟨fun _ => ⟨⟨Fin.elim0,fun j => Fin.elim0 j⟩⟩,fun _ =>
    ⟨(source p).decode ⟨0,RankedFifteenBounds.positive (b p)⟩⟩⟩

end NPFormal.RankedFifteenCNF
