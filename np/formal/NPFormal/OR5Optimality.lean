import NPFormal.ClauseSignatures
import NPFormal.OR5ClauseBound
import NPFormal.IsolatedOR5
import NPFormal.UnitElimination
import NPFormal.CNFFreeBit
import NPFormal.FourBinaryClauses
namespace NPFormal.OR5Optimality
open GadgetSubstitution CountCubes CNFCubes ClauseCompatibility

/-- The checked arithmetic exclusion applies to every actual full-support
    triple of coherent signed clauses, including repeated literals. -/
theorem full_support_impossible (n q : Nat) (positive : 0<q)
    (a b c : List (Signed (Fin n))) (wa : a.length≤3) (wb : b.length≤3) (wc : c.length≤3)
    (ha : Coherent a) (hb : Coherent b) (hc : Coherent c)
    (covers : ∀ i, (ClauseSignatures.occurs a i || ClauseSignatures.occurs b i || ClauseSignatures.occurs c i)=true)
    (models : count (evaluate .cnf [a,b,c])=31*q) : False := by
  let s := ClauseSignatures.signature a b c
  have sizes := ClauseSignatures.sizes a b c
  change s.a=support a ∧ s.b=support b ∧ s.c=support c at sizes
  have sa := support_le a
  have sb := support_le b
  have sc := support_le c
  have bounds := FiniteRegions.venn_bounds (List.finRange n)
    (ClauseSignatures.occurs a) (ClauseSignatures.occurs b) (ClauseSignatures.occurs c)
  change s.ab≤s.a ∧ s.ab≤s.b ∧ s.ac≤s.a ∧ s.ac≤s.c ∧ s.bc≤s.b ∧ s.bc≤s.c ∧
    s.t≤s.ab ∧ s.t≤s.ac ∧ s.t≤s.bc ∧ s.ab+s.ac≤s.a+s.t ∧ s.ab+s.bc≤s.b+s.t ∧ s.ac+s.bc≤s.c+s.t at bounds
  have ab : s.ab=0 → falsifiable (a++b)=true := by
    intro zero
    apply ClauseSignatures.disjoint_compatible a b ha hb
    exact zero
  have ac : s.ac=0 → falsifiable (a++c)=true := by
    intro zero
    apply ClauseSignatures.disjoint_compatible a c ha hc
    exact zero
  have bc : s.bc=0 → falsifiable (b++c)=true := by
    intro zero
    apply ClauseSignatures.disjoint_compatible b c hb hc
    exact zero
  have excluded := ThreeClauseSpectrum.excludes_positive_multiple_31
    ⟨s.a,by omega⟩ ⟨s.b,by omega⟩ ⟨s.c,by omega⟩ ⟨s.ab,by omega⟩
    ⟨s.ac,by omega⟩ ⟨s.bc,by omega⟩ ⟨s.t,by omega⟩
    (falsifiable (a++b)) (falsifiable (a++c)) (falsifiable (b++c))
    (ClauseSignatures.feasible a b c) ab ac bc
  have countEq := ClauseSignatures.count_signature a b c ha hb hc covers
  change (count (evaluate .cnf [a,b,c]) : Int) =
    ThreeClauseSpectrum.value s.a s.b s.c s.ab s.ac s.bc s.t
      (falsifiable (a++b)) (falsifiable (a++c)) (falsifiable (b++c)) at countEq
  rw [← countEq] at excluded
  omega

/-- Arbitrary declared unused variables are handled by the proved support
    compression, its full-domain coverage, and exact power-of-two count law. -/
theorem triple_impossible (n q : Nat) (positive : 0<q)
    (a b c : List (Signed (Fin n))) (wa : a.length≤3) (wb : b.length≤3) (wc : c.length≤3)
    (ha : Coherent a) (hb : Coherent b) (hc : Coherent c)
    (models : count (evaluate .cnf [a,b,c])=31*q) : False := by
  let rows := [a,b,c]
  have width : ∀ row ∈ rows, row.length≤3 := by simp [rows]; exact ⟨wa,wb,wc⟩
  have bound := SupportCompression.mersenne_support 5 n q (by decide) positive rows width models
  have ne : 0<SupportCompression.size (SupportCompression.occurs rows) := by omega
  let rename := SupportCompression.rename (SupportCompression.occurs rows) ne
  let ta := a.map (substLiteral rename)
  let tb := b.map (substLiteral rename)
  let tc := c.map (substLiteral rename)
  have factor := SupportCompression.count_factor (SupportCompression.occurs rows) ne rows (SupportCompression.all_used rows)
  change count (evaluate .cnf [a,b,c]) = count (evaluate .cnf [ta,tb,tc]) *
    2^(SupportCompression.size (fun i => !SupportCompression.occurs rows i)) at factor
  have divisible : 31 ∣ count (evaluate .cnf [ta,tb,tc]) := by
    have d : 31 ∣ count (evaluate .cnf [a,b,c]) := ⟨q,models⟩
    exact (SupportCompression.mersenne_coprime 5
      (SupportCompression.size (fun i => !SupportCompression.occurs rows i)) (by decide)).dvd_of_dvd_mul_right (factor ▸ d)
  obtain ⟨r,hr⟩ := divisible
  have rp : 0<r := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at hr
    rw [hr,Nat.zero_mul,models] at factor
    omega
  have ca := compressed_coherent (SupportCompression.occurs rows) ne a
    (fun l hl => SupportCompression.all_used rows a (by simp [rows]) l hl) ha
  have cb := compressed_coherent (SupportCompression.occurs rows) ne b
    (fun l hl => SupportCompression.all_used rows b (by simp [rows]) l hl) hb
  have cc := compressed_coherent (SupportCompression.occurs rows) ne c
    (fun l hl => SupportCompression.all_used rows c (by simp [rows]) l hl) hc
  have covers : ∀ i, (ClauseSignatures.occurs ta i || ClauseSignatures.occurs tb i || ClauseSignatures.occurs tc i)=true := by
    intro i
    have h := SupportCompression.compressed_covers rows ne i
    change SupportCompression.occurs [ta,tb,tc] i=true at h
    rwa [ClauseSignatures.formula_occurs] at h
  exact full_support_impossible _ r rp ta tb tc (by simpa [ta] using wa)
    (by simpa [tb] using wb) (by simpa [tc] using wc) ca cb cc covers hr

theorem few_coherent_rows_impossible (n q : Nat) (positive : 0<q)
    (rows : Formula (Fin n)) (few : rows.length≤3)
    (width : ∀ row ∈ rows, row.length≤3) (coherent : ∀ row ∈ rows, Coherent row)
    (models : count (evaluate .cnf rows)=31*q) : False := by
  cases rows with
  | nil =>
    have bound := SupportCompression.mersenne_sizes 5 n q (by decide) positive [] width models
    simp at bound
  | cons a tail =>
    have wa := width a (by simp)
    have ha := coherent a (by simp)
    cases tail with
    | nil =>
      have ev : evaluate .cnf [a,a,a]=evaluate .cnf [a] := by funext x; simp [evaluate]
      exact triple_impossible n q positive a a a wa wa wa ha ha ha (by rw [ev]; exact models)
    | cons b tail =>
      have wb := width b (by simp)
      have hb := coherent b (by simp)
      cases tail with
      | nil =>
        have ev : evaluate .cnf [a,b,b]=evaluate .cnf [a,b] := by funext x; simp [evaluate]
        exact triple_impossible n q positive a b b wa wb wb ha hb hb (by rw [ev]; exact models)
      | cons c tail =>
        cases tail with
        | nil =>
          exact triple_impossible n q positive a b c wa wb (width c (by simp)) ha hb (coherent c (by simp)) models
        | cons d tail => simp at few

/-- Complete arbitrary-domain clause lower bound, including raw repeated
    literals, tautologies, empty clauses and every positive integer divisor. -/
theorem clause_minimum (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length≤3)
    (models : count (evaluate .cnf rows)=31*q) : 4≤rows.length := by
  apply Nat.le_of_not_gt
  intro small
  have ev : evaluate .cnf (essential rows)=evaluate .cnf rows := funext (essential_semantics rows)
  have fewer := List.length_filter_le falsifiable rows
  exact few_coherent_rows_impossible n q positive (essential rows) (by change (essential rows).length≤rows.length at fewer; omega)
    (fun row hr => width row (List.mem_filter.mp hr).1) (essential_coherent rows)
    (by rw [ev]; exact models)

/-- A reusable intermediate bound; occurrence_minimum below strengthens it
    using the symbolic four-binary exclusion. -/
theorem occurrence_lower (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length≤3) (models : count (evaluate .cnf rows)=31*q) :
    8≤(rows.map List.length).sum :=
  UnitElimination.occurrences_from_clauses 31 4 3 (by decide) clause_minimum n q positive rows width models

theorem unit_occurrence_lower (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length≤3) (models : count (evaluate .cnf rows)=31*q)
    (lit : Signed (Fin n)) (unit : [lit] ∈ rows) : 9≤(rows.map List.length).sum := by
  have factor := UnitElimination.count_factor lit rows unit
  rw [models,Nat.mul_assoc] at factor
  have lower := occurrence_lower n (q*2) (Nat.mul_pos positive (by decide))
    (UnitElimination.residual lit.var lit.positive rows)
    (UnitElimination.width lit.var lit.positive rows width) factor
  have decrease := UnitElimination.literals_decrease lit rows unit
  omega

/-- Earlier coordinate bounds retained for callers; size_optimum below gives
    the complete simultaneous minimum. -/
theorem size_bounds (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length≤3) (models : count (evaluate .cnf rows)=31*q) :
    6≤n ∧ 4≤rows.length ∧ 8≤(rows.map List.length).sum :=
  ⟨CNFDensity.positive_mersenne_variables 5 n q (by decide) positive rows width models,
    clause_minimum n q positive rows width models,occurrence_lower n q positive rows width models⟩

def actualEquivalence : WitnessEquiv {a // IsolatedOR5.sourceVector a=true}
    {a // evaluate .cnf IsolatedOR5.rows a=true} :=
  IsolatedOR5.vectorEquivalence.trans ((WitnessEquiv.refl (Fin 6 → Bool)).restrict _ _
    (fun a => by
      change IsolatedOR5.targetVector a=true ↔ evaluate .cnf IsolatedOR5.rows a=true
      rw [IsolatedOR5.target_vector_semantics,IsolatedOR5.rows_semantics]))

def actualStrictEquivalence : WitnessEquiv {a // evaluate .cnf IsolatedOR5.strictRows a=true}
    ({a // IsolatedOR5.sourceVector a=true} × Fin 2) :=
  (CNFFreeBit.modelEquiv IsolatedOR5.rows).trans (actualEquivalence.symm.product WitnessEquiv.boolFin)

theorem clause_optimum : IsolatedOR5.rows.length=4 ∧
    count (evaluate .cnf IsolatedOR5.rows)=31 ∧
    (∀ row ∈ IsolatedOR5.rows, row.length≤3) ∧
    ∀ n q, 0<q → ∀ other : Formula (Fin n), (∀ row ∈ other, row.length≤3) →
      count (evaluate .cnf other)=31*q → 4≤other.length :=
  ⟨IsolatedOR5.parameters.1,IsolatedOR5.actual_count,IsolatedOR5.parameters.2.2,clause_minimum⟩

theorem four_binary_exclusion (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (four : rows.length=4) (binary : ∀ row ∈ rows, row.length=2)
    (models : count (evaluate .cnf rows)=31*q) : False :=
  FourBinaryClauses.impossible_list clause_minimum n q positive rows four binary models

theorem occurrence_minimum (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length≤3) (models : count (evaluate .cnf rows)=31*q) :
    9≤(rows.map List.length).sum :=
  UnitElimination.occurrences_strict_from_binary 31 4 3 (by decide) clause_minimum four_binary_exclusion
    n q positive rows width models

/-- Complete simultaneous size minima for every positive count factor. -/
theorem size_optimum (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length≤3) (models : count (evaluate .cnf rows)=31*q) :
    6≤n ∧ 4≤rows.length ∧ 9≤(rows.map List.length).sum :=
  ⟨CNFDensity.positive_mersenne_variables 5 n q (by decide) positive rows width models,
    clause_minimum n q positive rows width models,occurrence_minimum n q positive rows width models⟩

theorem strict_size_optimum (n q : Nat) (strict : 1<q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length≤3) (models : count (evaluate .cnf rows)=31*q) :
    7≤n ∧ 4≤rows.length ∧ 9≤(rows.map List.length).sum := by
  have bounds := size_optimum n q (by omega) rows width models
  exact ⟨CNFDensity.strict_mersenne_variables 5 n q (by decide) strict rows width models,bounds.2⟩

def decisionRows : Formula (Fin 0) := []

theorem decision_correct : Nonempty {u : Fin 32 // IsolatedOR5.source u=true} ↔
    Nonempty {a : Fin 0 → Bool // evaluate .cnf decisionRows a=true} := by
  constructor
  · intro _; exact ⟨⟨Fin.elim0,rfl⟩⟩
  · intro _; exact ⟨⟨1,rfl⟩⟩

theorem decision_parameters : decisionRows.length=0 ∧ (decisionRows.map List.length).sum=0 ∧
    count (evaluate .cnf decisionRows)=1 := by decide

end NPFormal.OR5Optimality
