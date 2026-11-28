import NPFormal.ProjectedILPFields
import NPFormal.ProjectedILPNarrow
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ProjectedILPFrontier
open BinaryILP ProjectedILP

/-- Arbitrary declared signed fields and arbitrary rows in this retained layout. -/
structure Candidate (h : Nat) where
  rows : List (Row (h+2))
  coefficientBits : Nat
  rhsBits : Nat
  coefficientPositive : 0<coefficientBits
  rhsPositive : 0<rhsBits
  coefficientsFit : ∀ r∈rows, ∀ i, SignedWidths.fits (r.coefficient i) coefficientBits
  rhsFit : ∀ r∈rows, SignedWidths.fits r.rhs rhsBits

def Candidate.instance {h : Nat} (p : Candidate h) : Instance where
  n := h+2
  rows := p.rows
  coefficientBits := p.coefficientBits
  rhsBits := p.rhsBits
  coefficientPositive := p.coefficientPositive
  rhsPositive := p.rhsPositive
  coefficientsFit := p.coefficientsFit
  rhsFit := p.rhsFit

def Correct {h : Nat} (p : Candidate h) : Prop :=
  ∀ x y, (∃ w : Fin h → Bool, accepts p.instance (Fin.lastCases y (Fin.lastCases x w))) ↔ x≠y

def Below (p q : Instance) : Prop :=
  p.n≤q.n ∧ p.rows.length≤q.rows.length ∧ BinaryILP.nonzeros p≤BinaryILP.nonzeros q ∧
    p.coefficientBits≤q.coefficientBits ∧ p.rhsBits≤q.rhsBits ∧ BinaryILP.payload p≤BinaryILP.payload q

theorem projected_correct {h : Nat} (p : Candidate h) (correct : Correct p) :
    ∀ x y, projectedAccepts (p.rows.map matrixRow) x y ↔ x≠y := by
  intro x y
  exact (matrix_projection p.rows x y).symm.trans (correct x y)

theorem first_fits {h : Nat} (p : Candidate h) :
    ∀ r∈p.rows.map matrixRow, SignedWidths.fits r.first p.coefficientBits := by
  intro r member
  obtain ⟨original,originalMember,equal⟩ := List.mem_map.mp member
  subst r
  exact p.coefficientsFit original originalMember (Fin.last h).castSucc

theorem rhs_fits {h : Nat} (p : Candidate h) :
    ∀ r∈p.rows.map matrixRow, SignedWidths.fits r.rhs p.rhsBits := by
  intro r member
  obtain ⟨original,originalMember,equal⟩ := List.mem_map.mp member
  subst r
  exact p.rhsFit original originalMember

theorem nonzeros_eq {h : Nat} (p : Candidate h) :
    BinaryILP.nonzeros p.instance=ProjectedILPFields.nonzeros (p.rows.map matrixRow) :=
  ProjectedILPFields.matrix_nonzeros p.rows

theorem payload_eq {h : Nat} (p : Candidate h) :
    BinaryILP.payload p.instance=p.rows.length*((h+2)*p.coefficientBits+p.rhsBits) := by
  change (h+2)*p.rows.length*p.coefficientBits+p.rows.length*p.rhsBits=
    p.rows.length*((h+2)*p.coefficientBits+p.rhsBits)
  rw [Nat.mul_add,Nat.mul_comm (h+2) p.rows.length,Nat.mul_assoc]

theorem last_value {n : Nat} {A : Type} (last : A) (prior : Fin n → A) (i : Fin (n+1)) :
    Fin.lastCases (motive:=fun _ => A) last prior i=
      if inside : i.val<n then prior ⟨i.val,inside⟩ else last := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [j.isLt]

theorem direct_exact_parameters :
    (realize (xorRows 0)).n=2 ∧ (realize (xorRows 0)).rows.length=2 ∧
    BinaryILP.nonzeros (realize (xorRows 0))=4 ∧ (realize (xorRows 0)).coefficientBits=2 ∧
    (realize (xorRows 0)).rhsBits=2 ∧ BinaryILP.payload (realize (xorRows 0))=12 := by
  simp [realize,pack,xorRows,ProjectedILPNarrow.rows,realizeRow,last_value,coefficientData,rhsData,
    BinaryILP.nonzeros,rowNonzeros,BinaryILP.payload,List.finRange_succ_last,List.map_map,Function.comp_def,
    SignedWidths.fieldWidth,SignedWidths.zero_width,SignedWidths.minus_one_width,SignedWidths.one_width,
    IntegerSums.delta,List.filter_cons,List.filter_nil]

theorem narrow_exact_parameters :
    (realize (ProjectedILPNarrow.rows 0)).n=3 ∧ (realize (ProjectedILPNarrow.rows 0)).rows.length=2 ∧
    BinaryILP.nonzeros (realize (ProjectedILPNarrow.rows 0))=5 ∧
    (realize (ProjectedILPNarrow.rows 0)).coefficientBits=2 ∧
    (realize (ProjectedILPNarrow.rows 0)).rhsBits=1 ∧
    BinaryILP.payload (realize (ProjectedILPNarrow.rows 0))=14 := by
  simp [realize,pack,xorRows,ProjectedILPNarrow.rows,realizeRow,last_value,coefficientData,rhsData,
    BinaryILP.nonzeros,rowNonzeros,BinaryILP.payload,List.finRange_succ_last,List.map_map,Function.comp_def,
    SignedWidths.fieldWidth,SignedWidths.zero_width,SignedWidths.minus_one_width,SignedWidths.one_width,
    IntegerSums.delta,List.filter_cons,List.filter_nil]

theorem direct_strict_parameters :
    (realize (xorRows 1)).n=3 ∧ (realize (xorRows 1)).rows.length=2 ∧
    BinaryILP.nonzeros (realize (xorRows 1))=4 ∧ (realize (xorRows 1)).coefficientBits=2 ∧
    (realize (xorRows 1)).rhsBits=2 ∧ BinaryILP.payload (realize (xorRows 1))=16 := by
  simp [realize,pack,xorRows,ProjectedILPNarrow.rows,realizeRow,last_value,coefficientData,rhsData,
    BinaryILP.nonzeros,rowNonzeros,BinaryILP.payload,List.finRange_succ_last,List.map_map,Function.comp_def,
    SignedWidths.fieldWidth,SignedWidths.zero_width,SignedWidths.minus_one_width,SignedWidths.one_width,
    IntegerSums.delta,List.filter_cons,List.filter_nil]

theorem narrow_strict_parameters :
    (realize (ProjectedILPNarrow.rows 1)).n=4 ∧ (realize (ProjectedILPNarrow.rows 1)).rows.length=2 ∧
    BinaryILP.nonzeros (realize (ProjectedILPNarrow.rows 1))=5 ∧
    (realize (ProjectedILPNarrow.rows 1)).coefficientBits=2 ∧
    (realize (ProjectedILPNarrow.rows 1)).rhsBits=1 ∧
    BinaryILP.payload (realize (ProjectedILPNarrow.rows 1))=18 := by
  have three : (3 : Fin 4).val=3 := rfl
  simp [realize,pack,xorRows,ProjectedILPNarrow.rows,realizeRow,last_value,coefficientData,rhsData,
    BinaryILP.nonzeros,rowNonzeros,BinaryILP.payload,List.finRange_succ_last,List.map_map,Function.comp_def,
    SignedWidths.fieldWidth,SignedWidths.zero_width,SignedWidths.minus_one_width,SignedWidths.one_width,
    IntegerSums.delta,List.filter_cons,List.filter_nil,three]

theorem below_of_parameters (p q : Instance) (n m z a b s : Nat)
    (parameters : p.n=n ∧ p.rows.length=m ∧ BinaryILP.nonzeros p=z ∧
      p.coefficientBits=a ∧ p.rhsBits=b ∧ BinaryILP.payload p=s)
    (bounds : n≤q.n ∧ m≤q.rows.length ∧ z≤BinaryILP.nonzeros q ∧
      a≤q.coefficientBits ∧ b≤q.rhsBits ∧ s≤BinaryILP.payload q) : Below p q := by
  rcases parameters with ⟨N,M,Z,A,B,S⟩
  simpa only [Below,N,M,Z,A,B,S] using bounds

/-- Every decision candidate is dominated by one of two exact constructions. -/
theorem decision_complete {h : Nat} (p : Candidate h) (correct : Correct p) :
    Below (realize (xorRows 0)) p.instance ∨
      Below (realize (ProjectedILPNarrow.rows 0)) p.instance := by
  have lower := ProjectedILPFields.decision_frontier_lower (p.rows.map matrixRow)
    p.coefficientBits p.rhsBits (projected_correct p correct)
    p.coefficientPositive p.rhsPositive (first_fits p) (rhs_fits p)
  by_cases unit : p.rhsBits=1
  · right
    apply below_of_parameters _ _ 3 2 5 2 1 14 narrow_exact_parameters
    rw [ite_eq_left unit] at lower
    simpa only [Candidate.instance,List.length_map,← nonzeros_eq,← payload_eq] using lower
  · left
    apply below_of_parameters _ _ 2 2 4 2 2 12 direct_exact_parameters
    rw [ite_eq_right unit] at lower
    simpa only [Candidate.instance,List.length_map,← nonzeros_eq,← payload_eq] using lower

/-- The same two points bound exact and arbitrary positive-uniform fibers. -/
theorem counted_complete {h : Nat} (p : Candidate h) (q : Nat) (positive : 0<q)
    (counts : ∀ x y, fiberCount (p.rows.map matrixRow) x y=if x≠y then q else 0) :
    Below (realize (xorRows 0)) p.instance ∨
      Below (realize (ProjectedILPNarrow.rows 0)) p.instance := by
  apply decision_complete p
  intro x y
  exact (matrix_projection p.rows x y).trans
    (ProjectedILPFields.counted_correct (p.rows.map matrixRow) q positive counts x y)

/-- Strict division has its own two attained coordinate minima. -/
theorem strict_complete {h : Nat} (p : Candidate h) (q : Nat) (strict : 1<q)
    (counts : ∀ x y, fiberCount (p.rows.map matrixRow) x y=if x≠y then q else 0) :
    Below (realize (xorRows 1)) p.instance ∨
      Below (realize (ProjectedILPNarrow.rows 1)) p.instance := by
  have lower := ProjectedILPFields.strict_frontier_lower (p.rows.map matrixRow)
    p.coefficientBits p.rhsBits q strict counts p.coefficientPositive p.rhsPositive (first_fits p) (rhs_fits p)
  by_cases unit : p.rhsBits=1
  · right
    apply below_of_parameters _ _ 4 2 5 2 1 18 narrow_strict_parameters
    rw [ite_eq_left unit] at lower
    simpa only [Candidate.instance,List.length_map,← nonzeros_eq,← payload_eq] using lower
  · left
    apply below_of_parameters _ _ 3 2 4 2 2 16 direct_strict_parameters
    rw [ite_eq_right unit] at lower
    simpa only [Candidate.instance,List.length_map,← nonzeros_eq,← payload_eq] using lower

def ofProjected {h : Nat} (rs : List (ProjectedRow h)) : Candidate h where
  rows := (realize rs).rows
  coefficientBits := (realize rs).coefficientBits
  rhsBits := (realize rs).rhsBits
  coefficientPositive := (realize rs).coefficientPositive
  rhsPositive := (realize rs).rhsPositive
  coefficientsFit := (realize rs).coefficientsFit
  rhsFit := (realize rs).rhsFit

theorem ofProjected_rows {h : Nat} (rs : List (ProjectedRow h)) :
    (ofProjected rs).rows.map matrixRow=rs := by
  simp [ofProjected,realize,pack,List.map_map,Function.comp_def,matrixRow_realize]

theorem direct_exact_attained : ∀ x y,
    fiberCount ((ofProjected (xorRows 0)).rows.map matrixRow) x y=if x≠y then 1 else 0 := by
  intro x y
  rw [ofProjected_rows]
  exact xor_fibers 0 x y

theorem narrow_exact_attained : ∀ x y,
    fiberCount ((ofProjected (ProjectedILPNarrow.rows 0)).rows.map matrixRow) x y=if x≠y then 1 else 0 := by
  intro x y
  rw [ofProjected_rows]
  exact ProjectedILPNarrow.per_fiber_count 0 x y

theorem direct_strict_attained : ∀ x y,
    fiberCount ((ofProjected (xorRows 1)).rows.map matrixRow) x y=if x≠y then 2 else 0 := by
  intro x y
  rw [ofProjected_rows]
  exact xor_fibers 1 x y

theorem narrow_strict_attained : ∀ x y,
    fiberCount ((ofProjected (ProjectedILPNarrow.rows 1)).rows.map matrixRow) x y=if x≠y then 2 else 0 := by
  intro x y
  rw [ofProjected_rows]
  exact ProjectedILPNarrow.per_fiber_count 1 x y

theorem below_trans (a b c : Instance) (left : Below a b) (right : Below b c) : Below a c :=
  ⟨Nat.le_trans left.1 right.1,Nat.le_trans left.2.1 right.2.1,
   Nat.le_trans left.2.2.1 right.2.2.1,Nat.le_trans left.2.2.2.1 right.2.2.2.1,
   Nat.le_trans left.2.2.2.2.1 right.2.2.2.2.1,Nat.le_trans left.2.2.2.2.2 right.2.2.2.2.2⟩

theorem exact_incomparable :
    ¬Below (realize (xorRows 0)) (realize (ProjectedILPNarrow.rows 0)) ∧
      ¬Below (realize (ProjectedILPNarrow.rows 0)) (realize (xorRows 0)) := by
  constructor
  · intro ordered
    have rhs := ordered.2.2.2.2.1
    rw [direct_exact_parameters.2.2.2.2.1,narrow_exact_parameters.2.2.2.2.1] at rhs
    omega
  · intro ordered
    have vertices := ordered.1
    rw [narrow_exact_parameters.1,direct_exact_parameters.1] at vertices
    omega

theorem strict_incomparable :
    ¬Below (realize (xorRows 1)) (realize (ProjectedILPNarrow.rows 1)) ∧
      ¬Below (realize (ProjectedILPNarrow.rows 1)) (realize (xorRows 1)) := by
  constructor
  · intro ordered
    have rhs := ordered.2.2.2.2.1
    rw [direct_strict_parameters.2.2.2.2.1,narrow_strict_parameters.2.2.2.2.1] at rhs
    omega
  · intro ordered
    have vertices := ordered.1
    rw [narrow_strict_parameters.1,direct_strict_parameters.1] at vertices
    omega

theorem direct_decision_pareto {h : Nat} (p : Candidate h) (correct : Correct p)
    (below : Below p.instance (realize (xorRows 0))) : Below (realize (xorRows 0)) p.instance := by
  rcases decision_complete p correct with direct | narrow
  · exact direct
  · exact False.elim (exact_incomparable.2 (below_trans _ _ _ narrow below))

theorem narrow_decision_pareto {h : Nat} (p : Candidate h) (correct : Correct p)
    (below : Below p.instance (realize (ProjectedILPNarrow.rows 0))) :
      Below (realize (ProjectedILPNarrow.rows 0)) p.instance := by
  rcases decision_complete p correct with direct | narrow
  · exact False.elim (exact_incomparable.1 (below_trans _ _ _ direct below))
  · exact narrow

theorem direct_strict_pareto {h : Nat} (p : Candidate h) (q : Nat) (strict : 1<q)
    (counts : ∀ x y, fiberCount (p.rows.map matrixRow) x y=if x≠y then q else 0)
    (below : Below p.instance (realize (xorRows 1))) : Below (realize (xorRows 1)) p.instance := by
  rcases strict_complete p q strict counts with direct | narrow
  · exact direct
  · exact False.elim (strict_incomparable.2 (below_trans _ _ _ narrow below))

theorem narrow_strict_pareto {h : Nat} (p : Candidate h) (q : Nat) (strict : 1<q)
    (counts : ∀ x y, fiberCount (p.rows.map matrixRow) x y=if x≠y then q else 0)
    (below : Below p.instance (realize (ProjectedILPNarrow.rows 1))) :
      Below (realize (ProjectedILPNarrow.rows 1)) p.instance := by
  rcases strict_complete p q strict counts with direct | narrow
  · exact False.elim (strict_incomparable.1 (below_trans _ _ _ direct below))
  · exact narrow

end NPFormal.ProjectedILPFrontier
