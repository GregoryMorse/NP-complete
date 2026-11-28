import NPFormal.CNFCubes
set_option linter.unusedSimpArgs false
namespace NPFormal.UnitElimination
open GadgetSubstitution CountCubes CNFCubes

def overwrite {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) : V → Bool :=
  fun i => if i=v then b else a i

@[simp] theorem overwrite_at {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) :
    overwrite a v b v = b := by simp [overwrite]

@[simp] theorem overwrite_twice {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b c : Bool) :
    overwrite (overwrite a v b) v c = overwrite a v c := by
  funext i; by_cases h : i=v <;> simp [overwrite,h]

@[simp] theorem overwrite_self {V : Type} [DecidableEq V] (a : V → Bool) (v : V) :
    overwrite a v (a v) = a := by
  funext i; by_cases h : i=v <;> simp [overwrite,h]

/-- Freeing a coordinate forced by any predicate produces one explicit bit
    tag. CNF units and other finite-domain encodings share this bijection. -/
def forcedEquiv {V : Type} [DecidableEq V] (p : (V → Bool) → Prop) (v : V) (b : Bool)
    (forced : ∀ a, p a → a v=b) :
    WitnessEquiv {a // p (overwrite a v b)} ({a // p a} × Bool) where
  encode a := (⟨overwrite a.val v b,a.property⟩,a.val v)
  decode pair := ⟨overwrite pair.1.val v pair.2,by
    rw [overwrite_twice,←forced pair.1.val pair.1.property,overwrite_self]
    exact pair.1.property⟩
  decode_encode a := by
    apply Subtype.ext
    simp
  encode_decode pair := by
    apply Prod.ext
    · apply Subtype.ext
      change overwrite (overwrite pair.1.val v pair.2) v b=pair.1.val
      rw [overwrite_twice,←forced pair.1.val pair.1.property,overwrite_self]
    · simp

def satisfied {V : Type} [BEq V] (v : V) (b : Bool) (row : List (Signed V)) : Bool :=
  row.any (fun l => (l.var == v) && (l.positive == b))

def trim {V : Type} [BEq V] (v : V) (row : List (Signed V)) :=
  row.filter (fun l => l.var != v)

def reduceRow {V : Type} [BEq V] (v : V) (b : Bool) (row : List (Signed V)) :=
  if satisfied v b row then none else some (trim v row)

/-- Unit elimination retains the declared domain; its eliminated bit becomes
    free. Accordingly the result has twice as many models, not equal counts. -/
def residual {V : Type} [BEq V] (v : V) (b : Bool) (rows : Formula V) :=
  rows.filterMap (reduceRow v b)

def discardedClauses {V : Type} [BEq V] (v : V) (b : Bool) (rows : Formula V) : Nat :=
  (rows.filter (satisfied v b)).length

def discardedOccurrences {V : Type} [BEq V] (v : V) (b : Bool) (rows : Formula V) : Nat :=
  (rows.map (fun row => if satisfied v b row then row.length else
    (row.filter (fun lit => lit.var == v)).length)).sum

theorem clause_partition {V : Type} [BEq V] (v : V) (b : Bool) (rows : Formula V) :
    (residual v b rows).length+discardedClauses v b rows=rows.length := by
  induction rows with
  | nil => simp [residual,discardedClauses]
  | cons row rows ih =>
    cases hs : satisfied v b row <;> simp [residual,reduceRow,discardedClauses,hs] at * <;> omega

theorem occurrence_partition {V : Type} [BEq V] (v : V) (b : Bool) (rows : Formula V) :
    ((residual v b rows).map List.length).sum+discardedOccurrences v b rows=(rows.map List.length).sum := by
  induction rows with
  | nil => simp [residual,discardedOccurrences]
  | cons row rows ih =>
    have split := CountCubes.filter_complement row (fun lit => lit.var == v)
    change (row.filter (fun lit => lit.var == v)).length+(trim v row).length=row.length at split
    cases hs : satisfied v b row <;>
      simp [residual,reduceRow,discardedOccurrences,hs] at * <;> omega

theorem exact_width {V : Type} [BEq V] (v : V) (b : Bool) (rows : Formula V) :
    ((residual v b rows).map List.length).foldr Nat.max 0=
      (rows.map (fun row => if satisfied v b row then 0 else (trim v row).length)).foldr Nat.max 0 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [residual] at ih
    cases hs : satisfied v b row <;> simp [residual,reduceRow,hs,ih]

theorem clause_overwrite {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V] (v : V) (b : Bool) (row : List (Signed V))
    (a : V → Bool) :
    clause row (overwrite a v b) = (satisfied v b row || clause (trim v row) a) := by
  have atom (l : Signed V) : l.eval (overwrite a v b) =
      ((l.var == v) && (l.positive == b) || ((l.var != v) && l.eval a)) := by
    cases l with
    | mk i sign =>
      by_cases hi : i=v
      · subst i; cases sign <;> cases b <;> simp [Signed.eval,overwrite]
      · have hb : (i == v)=false := beq_eq_false_iff_ne.mpr hi
        cases sign <;> cases b <;> simp [Signed.eval,overwrite,hi,hb]
  have dist (p q : Signed V → Bool) (xs : List (Signed V)) :
      xs.any (fun l => p l || q l) = (xs.any p || xs.any q) := by
    induction xs with
    | nil => rfl
    | cons l xs ih => simp [ih,Bool.or_assoc,Bool.or_left_comm]
  simp only [clause,rowTruth,List.any_map,atom,trim,List.any_filter,satisfied]
  exact dist _ _ row

theorem semantics {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V] (v : V) (b : Bool) (rows : Formula V) (a : V → Bool) :
    evaluate .cnf (residual v b rows) a = evaluate .cnf rows (overwrite a v b) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have h := clause_overwrite v b row a
    cases hs : satisfied v b row with
    | false =>
      simp only [residual,List.filterMap_cons,reduceRow,hs,Bool.false_eq_true,ite_false]
      change (clause (trim v row) a && evaluate .cnf (residual v b rows) a) =
        (clause row (overwrite a v b) && evaluate .cnf rows (overwrite a v b))
      rw [ih,h,hs]; rfl
    | true =>
      simp only [residual,List.filterMap_cons,reduceRow,hs,ite_true]
      change evaluate .cnf (residual v b rows) a =
        (clause row (overwrite a v b) && evaluate .cnf rows (overwrite a v b))
      rw [ih,h,hs]; rfl

theorem forces {V : Type} (lit : Signed V) (rows : Formula V)
    (unit : [lit] ∈ rows) (a : V → Bool) (valid : evaluate .cnf rows a=true) :
    a lit.var = lit.positive := by
  have h := List.all_eq_true.mp valid [lit] unit
  cases lit with
  | mk v sign => cases sign <;> simpa [rowTruth,Signed.eval] using h

def modelEquiv {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V] (lit : Signed V) (rows : Formula V) (unit : [lit] ∈ rows) :
    WitnessEquiv {a // evaluate .cnf (residual lit.var lit.positive rows) a=true}
      ({a // evaluate .cnf rows a=true} × Bool) :=
  ((WitnessEquiv.refl (V → Bool)).restrict _ _ (fun a => by
    change evaluate .cnf (residual lit.var lit.positive rows) a=true ↔
      evaluate .cnf rows (overwrite a lit.var lit.positive)=true
    rw [semantics])).trans (forcedEquiv (fun a => evaluate .cnf rows a=true)
      lit.var lit.positive (fun a valid => forces lit rows unit a valid))

theorem count_factor {n : Nat} (lit : Signed (Fin n)) (rows : Formula (Fin n)) (unit : [lit] ∈ rows) :
    count (evaluate .cnf (residual lit.var lit.positive rows)) = count (evaluate .cnf rows)*2 := by
  classical
  let Q := {a : Fin n → Bool // evaluate .cnf rows a=true} × Bool
  letI : BEq Q := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq Q := {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have h := witness_count_eq (modelEquiv lit rows unit)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (evaluate .cnf (residual lit.var lit.positive rows)))
    ((FiniteModels.filterEnumeration (CanonicalColumns.columns n) (evaluate .cnf rows)).product BooleanGadgets.boolEnumeration)
  simpa only [Enumeration.product_length,FiniteModels.filterEnumeration_length,BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil,count] using h

theorem width {V : Type} [BEq V] {k : Nat} (v : V) (b : Bool) (rows : Formula V)
    (h : ∀ row ∈ rows, row.length ≤ k) :
    ∀ row ∈ residual v b rows, row.length ≤ k := by
  intro row hr
  obtain ⟨old,ho,he⟩ := List.mem_filterMap.mp hr
  unfold reduceRow at he
  split at he
  · simp at he
  · cases he
    exact Nat.le_trans (List.length_filter_le _ _) (h old ho)

theorem literals_nonincrease {V : Type} [BEq V] (v : V) (b : Bool) (rows : Formula V) :
    ((residual v b rows).map List.length).sum ≤ (rows.map List.length).sum := by
  induction rows with
  | nil => simp [residual]
  | cons row rows ih =>
    have bound := List.length_filter_le (fun l : Signed V => l.var != v) row
    cases hs : satisfied v b row <;>
      simp [residual,reduceRow,hs,trim] at * <;> omega

/-- A present unit removes at least one literal occurrence. -/
theorem literals_decrease {V : Type} [BEq V] [LawfulBEq V] (lit : Signed V) (rows : Formula V) (unit : [lit] ∈ rows) :
    ((residual lit.var lit.positive rows).map List.length).sum + 1 ≤ (rows.map List.length).sum := by
  induction rows with
  | nil => simp at unit
  | cons row rows ih =>
    rcases List.mem_cons.mp unit with head | tail
    · subst row
      have bound := literals_nonincrease lit.var lit.positive rows
      simpa [residual,reduceRow,satisfied,Nat.add_comm] using Nat.add_le_add_right bound 1
    · have bound := List.length_filter_le (fun l : Signed V => l.var != lit.var) row
      have strict := ih tail
      cases hs : satisfied lit.var lit.positive row <;>
        simp [residual,reduceRow,hs,trim] at * <;> omega

/-- Reusable for every isolated OR arity and every positive integer count factor. -/
theorem mersenne_unit_literals (k n q : Nat) (large : 4≤k) (positive : 0<q)
    (rows : Formula (Fin n)) (w : ∀ row ∈ rows, row.length ≤ 3)
    (models : count (evaluate .cnf rows)=(2^k-1)*q)
    (lit : Signed (Fin n)) (unit : [lit] ∈ rows) : k+2 ≤ (rows.map List.length).sum := by
  have factor := count_factor lit rows unit
  rw [models,Nat.mul_assoc] at factor
  have sizes := SupportCompression.mersenne_sizes k n (q*2) large (Nat.mul_pos positive (by decide))
    (residual lit.var lit.positive rows) (width lit.var lit.positive rows w) factor
  have decrease := literals_decrease lit rows unit
  omega

/-- A clause bound valid for every positive multiplier gives twice that
    occurrence bound. Repeated unit elimination is counted, not assumed exact
    while its freed coordinates remain in the declared witness domain. -/
theorem occurrences_from_clauses (d clauses maxWidth : Nat) (dpos : 0<d)
    (lower : ∀ (n q : Nat), 0<q → ∀ rows : Formula (Fin n),
      (∀ row ∈ rows, row.length≤maxWidth) → count (evaluate .cnf rows)=d*q → clauses≤rows.length)
    (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (w : ∀ row ∈ rows, row.length≤maxWidth) (models : count (evaluate .cnf rows)=d*q) :
    2*clauses ≤ (rows.map List.length).sum := by
  have aux : ∀ cost : Nat, ∀ (n q : Nat), 0<q → ∀ rows : Formula (Fin n),
      (∀ row ∈ rows, row.length≤maxWidth) → count (evaluate .cnf rows)=d*q →
      (rows.map List.length).sum=cost → 2*clauses≤cost := by
    intro cost
    induction cost using Nat.strongRecOn with
    | ind cost ih =>
      intro n q qp rows w models size
      classical
      by_cases unit : ∃ lit, [lit] ∈ rows
      · obtain ⟨lit,member⟩ := unit
        have factor := count_factor lit rows member
        rw [models,Nat.mul_assoc] at factor
        have decrease := literals_decrease lit rows member
        have smaller : ((residual lit.var lit.positive rows).map List.length).sum < cost := by omega
        have bound := ih _ smaller n (q*2) (Nat.mul_pos qp (by decide))
          (residual lit.var lit.positive rows) (width lit.var lit.positive rows w) factor rfl
        omega
      · have noEmpty := no_empty_clause rows (by rw [models]; exact Nat.mul_pos dpos qp)
        have each : ∀ row ∈ rows, 2≤row.length := by
          intro row hr
          cases row with
          | nil => exact (noEmpty hr).elim
          | cons lit tail =>
            cases tail with
            | nil => exact (unit ⟨lit,hr⟩).elim
            | cons other tail => simp
        have occurrences := literals_lower rows each
        have count := lower n q qp rows w models
        omega
  exact aux _ n q positive rows w models rfl

/-- To improve twice a clause minimum by one occurrence, only its tight
    all-binary case remains. Units are removed with their explicit count tag. -/
theorem occurrences_strict_from_binary (d clauses maxWidth : Nat) (dpos : 0<d)
    (lower : ∀ (n q : Nat), 0<q → ∀ rows : Formula (Fin n),
      (∀ row ∈ rows, row.length≤maxWidth) → count (evaluate .cnf rows)=d*q → clauses≤rows.length)
    (binary : ∀ (n q : Nat), 0<q → ∀ rows : Formula (Fin n), rows.length=clauses →
      (∀ row ∈ rows, row.length=2) → count (evaluate .cnf rows)=d*q → False)
    (n q : Nat) (positive : 0<q) (rows : Formula (Fin n))
    (w : ∀ row ∈ rows, row.length≤maxWidth) (models : count (evaluate .cnf rows)=d*q) :
    2*clauses+1≤(rows.map List.length).sum := by
  apply Nat.le_of_not_gt
  intro small
  have bound := occurrences_from_clauses d clauses maxWidth dpos lower n q positive rows w models
  have tight : (rows.map List.length).sum=2*clauses := by omega
  classical
  by_cases unit : ∃ lit, [lit] ∈ rows
  · obtain ⟨lit,member⟩ := unit
    have factor := count_factor lit rows member
    rw [models,Nat.mul_assoc] at factor
    have decrease := literals_decrease lit rows member
    have residualBound := occurrences_from_clauses d clauses maxWidth dpos lower n (q*2)
      (Nat.mul_pos positive (by decide)) (residual lit.var lit.positive rows)
      (width lit.var lit.positive rows w) factor
    omega
  · have noEmpty := no_empty_clause rows (by rw [models]; exact Nat.mul_pos dpos positive)
    have each : ∀ row ∈ rows, 2≤row.length := by
      intro row hr
      cases row with
      | nil => exact (noEmpty hr).elim
      | cons lit tail =>
        cases tail with
        | nil => exact (unit ⟨lit,hr⟩).elim
        | cons other tail => simp
    have occurrences := literals_lower rows each
    have minimum := lower n q positive rows w models
    have number : rows.length=clauses := by omega
    have allBinary := literals_tight rows each (by rw [tight,number])
    exact binary n q positive rows number allBinary models

end NPFormal.UnitElimination
