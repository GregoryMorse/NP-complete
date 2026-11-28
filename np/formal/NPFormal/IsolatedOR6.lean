import NPFormal.ORFamily
import NPFormal.SupportCompression
namespace NPFormal.IsolatedOR6

def forward (u : Fin 64) : Nat :=
  ((u.val-1)%7+1)+8*(((u.val-1)/7)%3+1)+32*((u.val-1)/21+1)
def backward (v : Fin 128) : Nat := (v.val%8-1)+7*(v.val/8%4-1)+21*(v.val/32-1)+1

theorem forward_bound : ∀ u, forward u<128 := by decide +kernel
theorem backward_bound : ∀ v, backward v<64 := by decide +kernel

def encodeCode (u : Fin 64) : Fin 128 := ⟨forward u,forward_bound u⟩
def decodeCode (v : Fin 128) : Fin 64 := ⟨backward v,backward_bound v⟩

def source (u : Fin 64) : Bool := u.val != 0
def target (v : Fin 128) : Bool := (v.val%8 != 0) && (v.val/8%4 != 0) && (v.val/32 != 0)

theorem encode_valid : ∀ u, source u=true → target (encodeCode u)=true := by decide +kernel
theorem decode_valid : ∀ v, target v=true → source (decodeCode v)=true := by decide +kernel
theorem left_inverse : ∀ u, source u=true → decodeCode (encodeCode u)=u := by decide +kernel
theorem right_inverse : ∀ v, target v=true → encodeCode (decodeCode v)=v := by decide +kernel

def codeEquivalence : WitnessEquiv {u // source u=true} {v // target v=true} where
  encode u := ⟨encodeCode u.val,encode_valid u.val u.property⟩
  decode v := ⟨decodeCode v.val,decode_valid v.val v.property⟩
  decode_encode u := Subtype.ext (left_inverse u.val u.property)
  encode_decode v := Subtype.ext (right_inverse v.val v.property)

def literal (i : Fin 7) : GadgetSubstitution.Signed (Fin 7) := ⟨i,true⟩
def rows : GadgetSubstitution.Formula (Fin 7) := [[literal 0,literal 1,literal 2],[literal 3,literal 4],[literal 5,literal 6]]

theorem parameters : rows.length=3 ∧ (rows.map List.length).sum=7 ∧
    (∀ row ∈ rows, row.length≤ 3) := by decide

theorem actual_count : CountCubes.count (GadgetSubstitution.evaluate .cnf rows)=63 := by decide +kernel

def strictRows : GadgetSubstitution.Formula (Fin 8) :=
  GadgetSubstitution.substitute (fun i => ⟨i.castSucc,true⟩) rows

theorem actual_strict_count : CountCubes.count (GadgetSubstitution.evaluate .cnf strictRows)=126 := by decide +kernel

theorem variable_optimum (n : Nat) (other : GadgetSubstitution.Formula (Fin n))
    (width : ∀ row ∈ other, row.length≤ 3)
    (models : CountCubes.count (GadgetSubstitution.evaluate .cnf other)=63) : 7≤ n :=
  CNFDensity.mersenne_variables 6 n (by decide) other width models

theorem strict_variable_optimum (n q : Nat) (strict : 1<q) (other : GadgetSubstitution.Formula (Fin n))
    (width : ∀ row ∈ other, row.length≤ 3)
    (models : CountCubes.count (GadgetSubstitution.evaluate .cnf other)=63*q) : 8≤ n :=
  CNFDensity.strict_mersenne_variables 6 n q (by decide) strict other width models

theorem code_rows_semantics : ∀ v : Fin 128, target v =
    GadgetSubstitution.evaluate .cnf rows (TemplateBridge.world 7 v.val) := by decide +kernel

def sourceVector (a : Fin 6 → Bool) : Bool := source ((BitCodes.equivalence 6).encode a)
def targetVector (a : Fin 7 → Bool) : Bool := target ((BitCodes.equivalence 7).encode a)

def vectorEquivalence : WitnessEquiv {a // sourceVector a=true} {a // targetVector a=true} :=
  (WitnessEquiv.restrict (BitCodes.equivalence 6) (fun a => sourceVector a=true)
    (fun u => source u=true) (fun _ => Iff.rfl)).trans
    (codeEquivalence.trans (WitnessEquiv.restrict (BitCodes.equivalence 7) (fun a => targetVector a=true)
      (fun v => target v=true) (fun _ => Iff.rfl)).symm)

theorem source_vector_semantics (a : Fin 6 → Bool) : sourceVector a = ORFamily.source 6 a := by
  apply Bool.eq_iff_iff.mpr
  have h:=ORFamily.source_positive 6 a
  simpa [sourceVector,source,BitCodes.equivalence,Nat.pos_iff_ne_zero] using h.symm

theorem target_vector_semantics (a : Fin 7 → Bool) : targetVector a = GadgetSubstitution.evaluate .cnf rows a := by
  have h:=code_rows_semantics ((BitCodes.equivalence 7).encode a)
  change targetVector a=GadgetSubstitution.evaluate .cnf rows (TemplateBridge.world 7 (BitCodes.encode 7 a)) at h
  rw [BitCodes.decode_encode] at h
  exact h

def strictCodeEquivalence : WitnessEquiv ({v // target v=true} × Bool) ({u // source u=true} × Fin 2) :=
  codeEquivalence.symm.product WitnessEquiv.boolFin

/-- Complete simultaneous size minima, including every positive count multiplier. -/
theorem size_optimum (n q : Nat) (positive : 0<q) (other : GadgetSubstitution.Formula (Fin n))
    (width : ∀ row ∈ other, row.length≤ 3)
    (models : CountCubes.count (GadgetSubstitution.evaluate .cnf other)=63*q) :
    7≤ n ∧ 3≤ other.length ∧ 7≤ (other.map List.length).sum := by
  have variables:=CNFDensity.positive_mersenne_variables 6 n q (by decide) positive other width models
  have sizes:=SupportCompression.mersenne_sizes 6 n q (by decide) positive other width models
  omega

theorem strict_size_optimum (n q : Nat) (strict : 1<q) (other : GadgetSubstitution.Formula (Fin n))
    (width : ∀ row ∈ other, row.length≤ 3)
    (models : CountCubes.count (GadgetSubstitution.evaluate .cnf other)=63*q) :
    8≤ n ∧ 3≤ other.length ∧ 7≤ (other.map List.length).sum := by
  have variables:=strict_variable_optimum n q strict other width models
  have sizes:=size_optimum n q (by omega) other width models
  omega

end NPFormal.IsolatedOR6
