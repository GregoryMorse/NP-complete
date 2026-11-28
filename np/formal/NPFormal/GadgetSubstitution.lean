import NPFormal.BooleanGadgets
set_option linter.unusedSimpArgs false

namespace NPFormal.GadgetSubstitution

structure Signed (V : Type) where
  var : V
  positive : Bool

def Signed.eval {V : Type} (l : Signed V) (a : V → Bool) : Bool :=
  if l.positive then a l.var else !(a l.var)

def Signed.neg {V : Type} (l : Signed V) : Signed V := ⟨l.var,!l.positive⟩

@[simp] theorem eval_neg {V : Type} (l : Signed V) (a : V → Bool) :
    l.neg.eval a = !(l.eval a) := by cases l with | mk v sign => cases sign <;> simp [Signed.neg,Signed.eval]

inductive Kind where | cnf | exactOne | nae
  deriving DecidableEq,Repr

def rowTruth : Kind → List Bool → Bool
  | .cnf,values => values.any id
  | .exactOne,values => decide (values.count true = 1)
  | .nae,values => values.any id && values.any (fun b => !b)

abbrev Formula (V : Type) := List (List (Signed V))

def evaluate {V : Type} (kind : Kind) (rows : Formula V) (a : V → Bool) : Bool :=
  rows.all (fun row => rowTruth kind (row.map (fun l => l.eval a)))

def pullback {V W : Type} (rename : V → Signed W) (a : W → Bool) : V → Bool :=
  fun v => (rename v).eval a

def substLiteral {V W : Type} (rename : V → Signed W) (l : Signed V) : Signed W :=
  if l.positive then rename l.var else (rename l.var).neg

def substitute {V W : Type} (rename : V → Signed W) (rows : Formula V) : Formula W :=
  rows.map (List.map (substLiteral rename))

theorem eval_substLiteral {V W : Type} (rename : V → Signed W) (l : Signed V) (a : W → Bool) :
    (substLiteral rename l).eval a = l.eval (pullback rename a) := by
  cases l with
  | mk v sign =>
    cases sign
    · change (rename v).neg.eval a = !((rename v).eval a)
      exact eval_neg (rename v) a
    · rfl

/-- Signed identification preserves every model's evaluation under expansion. -/
theorem evaluate_substitute {V W : Type} (kind : Kind) (rename : V → Signed W)
    (rows : Formula V) (a : W → Bool) :
    evaluate kind (substitute rename rows) a = evaluate kind rows (pullback rename a) := by
  simp [evaluate,substitute,List.all_map,List.map_map,Function.comp_def,eval_substLiteral]

theorem substitution_sizes {V W : Type} (rename : V → Signed W) (rows : Formula V) :
    (substitute rename rows).length = rows.length ∧
    (substitute rename rows).map List.length = rows.map List.length := by
  simp [substitute,List.map_map,Function.comp_def]

theorem substitution_width {V W : Type} (rename : V → Signed W) (rows : Formula V) (k : Nat)
    (h : ∀ row ∈ rows, row.length ≤ k) :
    ∀ row ∈ substitute rename rows, row.length ≤ k := by
  intro row hr
  obtain ⟨old,hm,rfl⟩ := List.mem_map.mp hr
  simpa using h old hm

theorem nae_negated_values (values : List Bool) :
    rowTruth .nae (values.map Bool.not) = rowTruth .nae values := by
  simp [rowTruth,List.any_map,Function.comp_def,Bool.and_comm]
  rfl

theorem literal_phase {n : Nat} (l : Signed (Fin n)) (a : Fin n → Bool) (reference : Bool) :
    l.eval (BooleanGadgets.phase a reference) = Bool.xor (l.eval a) reference := by
  cases l with
  | mk v sign =>
    unfold Signed.eval BooleanGadgets.phase
    cases sign <;> cases reference <;> cases a v <;> rfl

/-- Every signed NAE formula is invariant under a simultaneous phase flip. -/
theorem nae_phase {n : Nat} (rows : Formula (Fin n)) (a : Fin n → Bool) (reference : Bool) :
    evaluate .nae rows (BooleanGadgets.phase a reference) = evaluate .nae rows a := by
  unfold evaluate
  apply congrArg (fun f => rows.all f)
  funext row
  have hm : row.map (fun l => l.eval (BooleanGadgets.phase a reference)) =
      (row.map (fun l => l.eval a)).map (fun b => Bool.xor b reference) := by
    simp [List.map_map,Function.comp_def,literal_phase]
  rw [hm]
  cases reference
  · simp only [Bool.xor_false,List.map_map,Function.comp_def] <;> rfl
  · simpa using nae_negated_values (row.map (fun l => l.eval a))

def joined {n : Nat} (reference : Bool) (a : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cases reference a

theorem joined_phase {n : Nat} (reference : Bool) (a : Fin n → Bool) :
    BooleanGadgets.phase (joined reference a) reference =
      joined false (BooleanGadgets.phase a reference) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · cases reference <;> rfl
  · rfl

theorem nae_normalization {n : Nat} (rows : Formula (Fin (n+1)))
    (reference : Bool) (a : Fin n → Bool) :
    evaluate .nae rows (joined reference a) = true ↔
      evaluate .nae rows (joined false (BooleanGadgets.phase a reference)) = true := by
  rw [← joined_phase,nae_phase]

/-- The previously explicit normalization obligation is discharged for every
signed NAE formula, including repetitions, unused variables and empty formulas. -/
def nae_phaseEquiv {n : Nat} (rows : Formula (Fin (n+1))) :
    WitnessEquiv {w : Bool × (Fin n → Bool) // evaluate .nae rows (joined w.1 w.2) = true}
      ({a : Fin n → Bool // evaluate .nae rows (joined false a) = true} × Bool) :=
  BooleanGadgets.phaseEquiv (fun w => evaluate .nae rows (joined w.1 w.2) = true)
    (nae_normalization rows)

/-- Matrix identification is decision-correct for every helper count. The
boundary projection is preserved for all assignments; selected positive rows
must all lift. No counting preservation of identification is claimed. -/
theorem matrix_identification {V W B I : Type} (kind : Kind) (rows : Formula V)
    (rename : V → Signed W) (project : (V → Bool) → B) (targetProject : (W → Bool) → B)
    (relation : B → Prop) (boundary : I → B) (old : I → V → Bool) (new : I → W → Bool)
    (sound : ∀ a, evaluate kind rows a = true → relation (project a))
    (completeRows : ∀ x, relation x → ∃ r, boundary r = x)
    (validRows : ∀ r, evaluate kind rows (old r) = true)
    (matrixMatches : ∀ r v, (rename v).eval (new r) = old r v)
    (boundaryRows : ∀ r, targetProject (new r) = boundary r)
    (fixedPorts : ∀ a, project (pullback rename a) = targetProject a) :
    ∀ x, relation x ↔ ∃ a, targetProject a = x ∧ evaluate kind (substitute rename rows) a = true := by
  intro x
  constructor
  · intro hx
    obtain ⟨r,hr⟩ := completeRows x hx
    refine ⟨new r,(boundaryRows r).trans hr,?_⟩
    rw [evaluate_substitute]
    have hm : pullback rename (new r) = old r := funext (matrixMatches r)
    rw [hm]
    exact validRows r
  · rintro ⟨a,ha,hf⟩
    rw [evaluate_substitute] at hf
    have hs := sound (pullback rename a) hf
    rwa [fixedPorts,ha] at hs

theorem matrix_identification_on {V W B I : Type} (kind : Kind) (rows : Formula V)
    (rename : V → Signed W) (project : (V → Bool) → B) (targetProject : (W → Bool) → B)
    (relation domain : B → Prop) (boundary : I → B) (old : I → V → Bool) (new : I → W → Bool)
    (sound : ∀ a, domain (project a) → evaluate kind rows a = true → relation (project a))
    (completeRows : ∀ x, domain x → relation x → ∃ r, boundary r = x)
    (validRows : ∀ r, evaluate kind rows (old r) = true)
    (matrixMatches : ∀ r v, (rename v).eval (new r) = old r v)
    (boundaryRows : ∀ r, targetProject (new r) = boundary r)
    (fixedPorts : ∀ a, project (pullback rename a) = targetProject a) :
    ∀ x, domain x → (relation x ↔ ∃ a, targetProject a = x ∧ evaluate kind (substitute rename rows) a = true) := by
  intro x hd
  constructor
  · intro hx
    obtain ⟨r,hr⟩ := completeRows x hd hx
    refine ⟨new r,(boundaryRows r).trans hr,?_⟩
    rw [evaluate_substitute]
    have hm : pullback rename (new r) = old r := funext (matrixMatches r)
    rw [hm]
    exact validRows r
  · rintro ⟨a,ha,hf⟩
    rw [evaluate_substitute] at hf
    have hd' : domain (project (pullback rename a)) := by rwa [fixedPorts,ha]
    have hs := sound (pullback rename a) hd' hf
    rwa [fixedPorts,ha] at hs

end NPFormal.GadgetSubstitution
