import NPFormal.CNFCubes
import NPFormal.IsolatedOR4
import NPFormal.UnitElimination
import NPFormal.CNFFreeBit
set_option Elab.async false
namespace NPFormal.OR4Optimality
open GadgetSubstitution CountCubes CNFCubes

def pairValue (n a b u : Nat) (p q r : Bool) : Nat :=
  2^n + (if r then 2^(n-u) else 0) -
    ((if p then 2^(n-a) else 0) + (if q then 2^(n-b) else 0))

/-- A finite arithmetic superset of all pairs of width-three clauses.
    The flags also allow tautologies; overlap signs need not be enumerated. -/
theorem pair_arithmetic : ∀ (n : Fin 7) (a b : Fin 4) (u : Fin 7) (p q r : Bool),
    a.val ≤ u.val → b.val ≤ u.val → u.val ≤ a.val+b.val → u.val ≤ n.val →
    (r=true → p=true ∧ q=true) →
    pairValue n.val a.val b.val u.val p q r = 0 ∨
      pairValue n.val a.val b.val u.val p q r % 15 ≠ 0 := by decide +kernel

theorem rejected_flag {n : Nat} (row : List (Signed (Fin n))) :
    ∃ p : Bool, count (fun a => !clause row a) = if p then 2^(n-support row) else 0 := by
  rcases rejected_count row with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- The arithmetic exclusion now applies to actual signed clauses, including
    repeated literals, tautologies, empty clauses and unused variables. -/
theorem small_pair_exclusion (n : Nat) (small : n ≤ 6)
    (left right : List (Signed (Fin n))) (wl : left.length ≤ 3) (wr : right.length ≤ 3) :
    count (evaluate .cnf [left,right]) = 0 ∨ count (evaluate .cnf [left,right]) % 15 ≠ 0 := by
  obtain ⟨p,hp⟩ := rejected_flag left
  obtain ⟨q,hq⟩ := rejected_flag right
  obtain ⟨r,hr⟩ := rejected_flag (left++right)
  have la := support_le left
  have lb := support_le right
  have union := support_append left right
  have domain := support_le_domain (left++right)
  have flags : r=true → p=true ∧ q=true := by
    intro h
    have pos : 0 < count (fun a => !clause (left++right) a) := by
      rw [hr,h]
      exact Nat.two_pow_pos _
    have ml := count_mono (fun a => !clause (left++right) a) (fun a => !clause left a)
      (fun a ha => by
        simp only [clause_append,Bool.not_or,Bool.and_eq_true] at ha
        exact ha.1)
    have mr := count_mono (fun a => !clause (left++right) a) (fun a => !clause right a)
      (fun a ha => by
        simp only [clause_append,Bool.not_or,Bool.and_eq_true] at ha
        exact ha.2)
    cases p <;> cases q <;> simp_all
  have arithmetic := pair_arithmetic ⟨n,by omega⟩ ⟨support left,by omega⟩
    ⟨support right,by omega⟩ ⟨support (left++right),by omega⟩ p q r
    union.1 union.2.1 union.2.2 domain flags
  have balance := pair_count left right
  rw [hp,hq,hr] at balance
  have value : count (evaluate .cnf [left,right]) = pairValue n (support left) (support right)
      (support (left++right)) p q r := by
    unfold pairValue
    omega
  rwa [← value] at arithmetic

/-- No pair of width-three clauses has a positive multiple of fifteen models,
    even on an arbitrarily large declared variable domain. -/
theorem pair_impossible (n q : Nat) (positive : 0<q)
    (left right : List (Signed (Fin n))) (wl : left.length ≤ 3) (wr : right.length ≤ 3)
    (models : count (evaluate .cnf [left,right])=15*q) : False := by
  let rows := [left,right]
  have width : ∀ row ∈ rows, row.length ≤ 3 := by simp [rows]; exact ⟨wl,wr⟩
  have supportBound := SupportCompression.mersenne_support 4 n q (by decide) positive rows width models
  have ne : 0 < SupportCompression.size (SupportCompression.occurs rows) := by omega
  have bound := SupportCompression.size_le_literals rows
  have small : SupportCompression.size (SupportCompression.occurs rows) ≤ 6 := by
    change SupportCompression.size (SupportCompression.occurs rows) ≤ left.length+(right.length+0) at bound
    omega
  have factor := SupportCompression.count_factor (SupportCompression.occurs rows) ne rows
    (SupportCompression.all_used rows)
  have divisible : 15 ∣ count (evaluate .cnf (SupportCompression.compress (SupportCompression.occurs rows) ne rows)) := by
    have h : 15 ∣ count (evaluate .cnf rows) := ⟨q,models⟩
    have cop := SupportCompression.mersenne_coprime 4
      (SupportCompression.size (fun i => !SupportCompression.occurs rows i)) (by decide)
    exact cop.dvd_of_dvd_mul_right (factor ▸ h)
  have nonzero : count (evaluate .cnf (SupportCompression.compress (SupportCompression.occurs rows) ne rows)) ≠ 0 := by
    intro h
    rw [h,Nat.zero_mul] at factor
    change count (evaluate .cnf [left,right])=0 at factor
    rw [models] at factor
    omega
  let rename := SupportCompression.rename (SupportCompression.occurs rows) ne
  have exclusion := small_pair_exclusion (SupportCompression.size (SupportCompression.occurs rows)) small
    (left.map (substLiteral rename)) (right.map (substLiteral rename)) (by simpa using wl) (by simpa using wr)
  change count (evaluate .cnf (SupportCompression.compress (SupportCompression.occurs rows) ne rows)) = 0 ∨
    count (evaluate .cnf (SupportCompression.compress (SupportCompression.occurs rows) ne rows)) % 15 ≠ 0 at exclusion
  exact exclusion.elim nonzero (fun h => h (Nat.mod_eq_zero_of_dvd divisible))

theorem clause_minimum (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length ≤ 3)
    (models : count (evaluate .cnf rows)=15*q) : 3 ≤ rows.length := by
  cases rows with
  | nil =>
    have used := SupportCompression.mersenne_sizes 4 n q (by decide) positive [] width models
    simp at used
  | cons a tail =>
    cases tail with
    | nil =>
      have eq : evaluate .cnf [a,a] = evaluate .cnf [a] := by
        funext x; simp [evaluate]
      have h := pair_impossible n q positive a a (width a (by simp)) (width a (by simp)) (by rw [eq]; exact models)
      exact h.elim
    | cons b tail =>
      cases tail with
      | nil => exact (pair_impossible n q positive a b (width a (by simp)) (width b (by simp)) models).elim
      | cons c tail => simp

theorem occurrence_minimum (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length ≤ 3)
    (models : count (evaluate .cnf rows)=15*q) : 6 ≤ (rows.map List.length).sum := by
  classical
  by_cases unit : ∃ l, [l] ∈ rows
  · obtain ⟨lit,h⟩ := unit
    exact UnitElimination.mersenne_unit_literals 4 n q (by decide) positive rows width models lit h
  · have nonempty := no_empty_clause rows (by rw [models]; omega)
    have each : ∀ row ∈ rows, 2 ≤ row.length := by
      intro row hr
      cases row with
      | nil => exact (nonempty hr).elim
      | cons l tail =>
        cases tail with
        | nil => exact (unit ⟨l,hr⟩).elim
        | cons r rest => simp
    have lower := literals_lower rows each
    have clauses := clause_minimum n q positive rows width models
    omega

def literal (i : Fin 5) : Signed (Fin 5) := ⟨i,true⟩

def rows : Formula (Fin 5) := [[literal 0,literal 1],[literal 1,literal 2],[literal 3,literal 4]]

def strictRows : Formula (Fin 6) := substitute (fun i => ⟨i.castSucc,true⟩) rows

def decisionRows : Formula (Fin 0) := []

/-- Decision-only elimination is valid for this known-satisfiable component. -/
theorem decision_correct :
    Nonempty {u : Fin 16 // IsolatedOR4.source u=true} ↔
      Nonempty {a : Fin 0 → Bool // evaluate .cnf decisionRows a=true} := by
  constructor
  · intro _; exact ⟨⟨Fin.elim0,rfl⟩⟩
  · intro _; exact ⟨⟨1,rfl⟩⟩

theorem decision_parameters : decisionRows.length=0 ∧ (decisionRows.map List.length).sum=0 ∧
    count (evaluate .cnf decisionRows)=1 := by decide

theorem parameters : rows.length=3 ∧ (rows.map List.length).sum=6 ∧
    (∀ row ∈ rows, row.length≤3) := by decide

theorem strict_parameters : strictRows.length=3 ∧ (strictRows.map List.length).sum=6 ∧
    (∀ row ∈ strictRows, row.length≤3) := by decide

theorem actual_count : count (evaluate .cnf rows)=15 := by decide +kernel

theorem actual_strict_count : count (evaluate .cnf strictRows)=30 := by decide +kernel

/-- Connect the already checked vector codec to the actual typed target clauses. -/
theorem codec_semantics (a : Fin 5 → Bool) :
    IsolatedOR4.targetVector a = evaluate .cnf rows a := by
  rw [IsolatedOR4.target_vector_semantics]
  simp [IsolatedOR4.targetTruth,evaluate,rows,literal,rowTruth,Signed.eval,Bool.and_assoc]

def actualEquivalence : WitnessEquiv {a // IsolatedOR4.sourceVector a=true}
    {a // evaluate .cnf rows a=true} :=
  IsolatedOR4.vectorEquivalence.trans ((WitnessEquiv.refl (Fin 5 → Bool)).restrict _ _
    (fun a => by change IsolatedOR4.targetVector a=true ↔ evaluate .cnf rows a=true; rw [codec_semantics]))

theorem strict_semantics (a : Fin 5 → Bool) (b : Bool) :
    evaluate .cnf strictRows (Fin.lastCases b a) = evaluate .cnf rows a := CNFFreeBit.semantics rows a b

def strictSplit : WitnessEquiv {a // evaluate .cnf strictRows a=true}
    ({a // evaluate .cnf rows a=true} × Bool) := CNFFreeBit.modelEquiv rows

/-- Both inverse maps now connect the ordinary typed six-bit target to the
    source's four-bit witnesses and its explicit division tag. -/
def actualStrictEquivalence : WitnessEquiv {a // evaluate .cnf strictRows a=true}
    ({a // IsolatedOR4.sourceVector a=true} × Fin 2) :=
  strictSplit.trans (actualEquivalence.symm.product WitnessEquiv.boolFin)

/-- All three coordinates are attained simultaneously at (5,3,6).
    The clause/occurrence bounds cover every positive count multiplier. -/
theorem size_optimum (n q : Nat) (positive : 0<q) (other : Formula (Fin n))
    (width : ∀ row ∈ other, row.length≤3)
    (models : count (evaluate .cnf other)=15*q) :
    5≤n ∧ 3≤other.length ∧ 6≤(other.map List.length).sum := by
  exact ⟨CNFDensity.positive_mersenne_variables 4 n q (by decide) positive other width models,
    clause_minimum n q positive other width models,occurrence_minimum n q positive other width models⟩

/-- Uniform division with q>1 attains (6,3,6), at q=2. -/
theorem strict_size_optimum (n q : Nat) (strict : 1<q) (other : Formula (Fin n))
    (width : ∀ row ∈ other, row.length≤3)
    (models : count (evaluate .cnf other)=15*q) :
    6≤n ∧ 3≤other.length ∧ 6≤(other.map List.length).sum := by
  have bounds := size_optimum n q (by omega) other width models
  exact ⟨CNFDensity.strict_mersenne_variables 4 n q (by decide) strict other width models,bounds.2⟩

end NPFormal.OR4Optimality
