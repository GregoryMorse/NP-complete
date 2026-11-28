import NPFormal.IsolatedOR4
import NPFormal.CNFDensity
set_option Elab.async false
namespace NPFormal.IsolatedOR5

def forward (u : Fin 32) : Nat := match u.val with
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 4
  | 5 => 6
  | 6 => 8
  | 7 => 10
  | 8 => 12
  | 9 => 14
  | 10 => 16
  | 11 => 17
  | 12 => 18
  | 13 => 20
  | 14 => 22
  | 15 => 24
  | 16 => 26
  | 17 => 28
  | 18 => 30
  | 19 => 32
  | 20 => 33
  | 21 => 34
  | 22 => 36
  | 23 => 38
  | 24 => 40
  | 25 => 42
  | 26 => 44
  | 27 => 46
  | 28 => 50
  | 29 => 54
  | 30 => 58
  | 31 => 62
  | _ => 0

def backward (v : Fin 64) : Nat := match v.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 4 => 4
  | 6 => 5
  | 8 => 6
  | 10 => 7
  | 12 => 8
  | 14 => 9
  | 16 => 10
  | 17 => 11
  | 18 => 12
  | 20 => 13
  | 22 => 14
  | 24 => 15
  | 26 => 16
  | 28 => 17
  | 30 => 18
  | 32 => 19
  | 33 => 20
  | 34 => 21
  | 36 => 22
  | 38 => 23
  | 40 => 24
  | 42 => 25
  | 44 => 26
  | 46 => 27
  | 50 => 28
  | 54 => 29
  | 58 => 30
  | 62 => 31
  | _ => 0

theorem forward_bound : ∀ u, forward u < 64 := by decide +kernel
theorem backward_bound : ∀ v, backward v < 32 := by decide +kernel

def encodeCode (u : Fin 32) : Fin 64 := ⟨forward u,forward_bound u⟩
def decodeCode (v : Fin 64) : Fin 32 := ⟨backward v,backward_bound v⟩

def source (u : Fin 32) : Bool := u.val != 0

def targetTruth (a : Fin 6 → Bool) : Bool :=
  ((!a 0) || (!a 1)) && ((!a 0) || (!a 2)) && ((!a 0) || (!a 3)) &&
  ((a 1) || (!a 4) || (!a 5))

def target (v : Fin 64) : Bool := targetTruth (TemplateBridge.world 6 v.val)

theorem encode_valid : ∀ u, source u = true → target (encodeCode u) = true := by decide +kernel
theorem decode_valid : ∀ v, target v = true → source (decodeCode v) = true := by decide +kernel
theorem left_inverse : ∀ u, source u = true → decodeCode (encodeCode u) = u := by decide +kernel
theorem right_inverse : ∀ v, target v = true → encodeCode (decodeCode v) = v := by decide +kernel

def codeEquivalence : WitnessEquiv {u // source u = true} {v // target v = true} where
  encode u := ⟨encodeCode u.val,encode_valid u.val u.property⟩
  decode v := ⟨decodeCode v.val,decode_valid v.val v.property⟩
  decode_encode u := Subtype.ext (left_inverse u.val u.property)
  encode_decode v := Subtype.ext (right_inverse v.val v.property)

def sourceVector (a : Fin 5 → Bool) : Bool := source ((BitCodes.equivalence 5).encode a)
def targetVector (a : Fin 6 → Bool) : Bool := target ((BitCodes.equivalence 6).encode a)

def vectorEquivalence : WitnessEquiv {a // sourceVector a = true} {b // targetVector b = true} :=
  (WitnessEquiv.restrict (BitCodes.equivalence 5) (fun a => sourceVector a = true)
    (fun u => source u = true) (fun _ => Iff.rfl)).trans
    (codeEquivalence.trans (WitnessEquiv.restrict (BitCodes.equivalence 6) (fun a => targetVector a = true)
      (fun v => target v = true) (fun _ => Iff.rfl)).symm)

theorem source_count : ((List.finRange 32).filter source).length = 31 := by decide
theorem target_count : ((List.finRange 64).filter target).length = 31 := by decide

theorem source_truth_codes : ∀ u : Fin 32,
    source u = (List.finRange 5).any (TemplateBridge.world 5 u.val) := by decide +kernel

theorem source_vector_semantics (a : Fin 5 → Bool) :
    sourceVector a = (List.finRange 5).any a := by
  have h := source_truth_codes ((BitCodes.equivalence 5).encode a)
  change sourceVector a = (List.finRange 5).any (TemplateBridge.world 5 (BitCodes.encode 5 a)) at h
  rw [BitCodes.decode_encode] at h
  exact h

theorem target_vector_semantics (a : Fin 6 → Bool) : targetVector a = targetTruth a := by
  exact congrArg targetTruth (BitCodes.decode_encode 6 a)

def strictCodeEquivalence : WitnessEquiv ({v // target v = true} × Bool)
    ({u // source u = true} × Fin 2) := codeEquivalence.symm.product WitnessEquiv.boolFin


def literal (i : Fin 6) (sign : Bool) : GadgetSubstitution.Signed (Fin 6) := ⟨i,sign⟩

def rows : GadgetSubstitution.Formula (Fin 6) := [
  [literal 0 false,literal 1 false], [literal 0 false,literal 2 false],
  [literal 0 false,literal 3 false], [literal 1 true,literal 4 false,literal 5 false]]

theorem rows_semantics (a : Fin 6 → Bool) : GadgetSubstitution.evaluate .cnf rows a = targetTruth a := by
  simp [rows,literal,GadgetSubstitution.evaluate,GadgetSubstitution.rowTruth,
    GadgetSubstitution.Signed.eval,targetTruth,Bool.and_assoc,Bool.or_assoc]

theorem parameters : rows.length=4 ∧ (rows.map List.length).sum=9 ∧
    (∀ row ∈ rows, row.length ≤ 3) := by decide

theorem actual_count : CountCubes.count (GadgetSubstitution.evaluate .cnf rows) = 31 := by decide +kernel

def strictRows : GadgetSubstitution.Formula (Fin 7) :=
  GadgetSubstitution.substitute (fun i => ⟨i.castSucc,true⟩) rows

theorem strict_parameters : strictRows.length=4 ∧ (strictRows.map List.length).sum=9 ∧
    (∀ row ∈ strictRows, row.length ≤ 3) := by decide

theorem actual_strict_count : CountCubes.count (GadgetSubstitution.evaluate .cnf strictRows) = 62 := by decide +kernel

/-- A matching construction and an arbitrary-CNF lower bound for the variable coordinate. -/
theorem variable_optimum : CountCubes.count (GadgetSubstitution.evaluate .cnf rows) = 31 ∧
    (∀ row ∈ rows, row.length ≤ 3) ∧
    ∀ n (other : GadgetSubstitution.Formula (Fin n)),
      (∀ row ∈ other, row.length ≤ 3) →
      CountCubes.count (GadgetSubstitution.evaluate .cnf other)=31 → 6 ≤ n :=
  ⟨actual_count,parameters.2.2,CNFDensity.or5_variables⟩

theorem strict_variable_optimum : CountCubes.count (GadgetSubstitution.evaluate .cnf strictRows) = 31*2 ∧
    (∀ row ∈ strictRows, row.length ≤ 3) ∧
    ∀ n q, 1<q → ∀ (other : GadgetSubstitution.Formula (Fin n)),
      (∀ row ∈ other, row.length ≤ 3) →
      CountCubes.count (GadgetSubstitution.evaluate .cnf other)=31*q → 7 ≤ n :=
  ⟨actual_strict_count,strict_parameters.2.2,CNFDensity.or5_strict_variables⟩

end NPFormal.IsolatedOR5
