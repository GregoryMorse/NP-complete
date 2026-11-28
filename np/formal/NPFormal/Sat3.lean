import NPFormal.Witness
import NPFormal.Prefix

namespace NPFormal

/-- A literal has an explicit declared variable, even when that variable
occurs in no other clause. Repetitions and tautologies are retained. -/
structure Literal (n : Nat) where
  index : Fin n
  positive : Bool
  deriving DecidableEq

def Literal.eval {n : Nat} (l : Literal n) (a : Fin n → Bool) : Bool :=
  if l.positive then a l.index else !(a l.index)

structure CNF where
  n : Nat
  clauses : List (List (Literal n))

def clauseValues (f : CNF) (a : Fin f.n → Bool) (j : Fin f.clauses.length) : List Bool :=
  (f.clauses.get j).map (fun l => l.eval a)

def CNF.Satisfied (f : CNF) (a : Fin f.n → Bool) : Prop :=
  ∀ j, (clauseValues f a j).any id = true

/-- The clausewise variable layout of the R02P target: original values,
then an exactly sized auxiliary list for each indexed source clause.
`splitHolds` interprets the actual iff-gate clauses and final short clause.
No unrelated auxiliary positions are silently allowed. -/
def SplitSatisfied (f : CNF) (w : (Fin f.n → Bool) × (Fin f.clauses.length → List Bool)) : Prop :=
  ∀ j, splitHolds (clauseValues f w.1 j) (w.2 j)

def satProblem : Problem where
  Instance := CNF
  Witness f := Fin f.n → Bool
  valid := CNF.Satisfied

/-- Instances retain their source description as a layout for the emitted
bounded-width clauses. This is a schematic clause encoding; a flattened
integer-ID compiler bridge is a separate obligation. -/
def splitProblem : Problem where
  Instance := CNF
  Witness f := (Fin f.n → Bool) × (Fin f.clauses.length → List Bool)
  valid := SplitSatisfied

def satToSplit : ParsimoniousReduction satProblem splitProblem where
  map := id
  witnesses f := {
    encode := fun a => ⟨(a.val, fun j => prefixValues (clauseValues f a.val j)),
      fun j => (splitHolds_iff _ _).mpr ⟨rfl, a.property j⟩⟩
    decode := fun b => ⟨b.val.1, fun j => ((splitHolds_iff _ _).mp (b.property j)).2⟩
    decode_encode := fun _ => rfl
    encode_decode := fun b => by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · funext j
        exact ((splitHolds_iff _ _).mp (b.property j)).1.symm
  }

/-- Every target witness has precisely w-3 auxiliaries at a width-w clause.
This covers empty, unit, binary, ternary, repeated and tautological clauses. -/
theorem split_auxiliary_length (f : CNF) (w : Solutions splitProblem f)
    (j : Fin f.clauses.length) :
    (w.val.2 j).length = (f.clauses.get j).length - 3 := by
  have h := ((splitHolds_iff _ _).mp (w.property j)).1
  rw [h, prefixValues_length]
  simp only [clauseValues, List.length_map]

theorem satToSplit_unique_extension (f : CNF) (a : Solutions satProblem f) :
    ∃ b, (satToSplit.witnesses f).decode b = a ∧
      ∀ c, (satToSplit.witnesses f).decode c = a → c = b :=
  (satToSplit.witnesses f).unique_fiber a

end NPFormal
