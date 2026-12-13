import AliasCompiler
import BankTags

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeAliases
open TripleBridge PositiveNaeAnchor PositiveNaeRows PositiveNaeDense PositiveNaeWitnesses
open ExactOnePositiveWires (Slots)

open PositiveBank (pad weaken weakenLit push drop split_word join_word)

abbrev Positive := sourceProblem .positiveNae
abbrev Signed := sourceProblem .nae

theorem positive_pad (p : Input) : Kind.wellFormed .positiveNae (pad p) =
    Kind.wellFormed .positiveNae p := by
  have inj {n : Nat} (i j : Fin n) : i.castSucc = j.castSucc ↔ i = j :=
    ⟨fun h => Fin.ext (congrArg (Fin.val (n:=n+1)) h),fun h => congrArg Fin.castSucc h⟩
  simp [inj,Kind.wellFormed,Kind.positive,Kind.exact,pad,weaken,weakenLit,Triple.literals,
    Function.comp_def]


theorem padded_accepts (p : Input) (w : Fin (p.n+1) → Bool) :
    accepts .positiveNae (pad p) w = accepts .positiveNae p (drop w) := by
  simp [accepts,pad,Function.comp_def,Kind.normalized,pin,satisfied]
  rfl

def tag : UniformReduction Positive Positive where
  map s := ⟨pad s.val,(positive_pad _).trans s.property⟩
  factor _ := 2
  positive _ := by decide
  witnesses s := {
    encode w := (⟨drop w.val,(padded_accepts s.val _).symm.trans w.property⟩,
      WitnessEquiv.boolFin.encode (w.val (Fin.last s.val.n)))
    decode v := ⟨push v.1.val (WitnessEquiv.boolFin.decode v.2),
      (padded_accepts s.val _).trans ((congrArg (accepts .positiveNae s.val)
        (join_word _ _).1).trans v.1.property)⟩
    decode_encode w := Subtype.ext (by
      change push (drop w.val) (WitnessEquiv.boolFin.decode (WitnessEquiv.boolFin.encode _)) = _
      rw [WitnessEquiv.boolFin.decode_encode]
      exact split_word w.val)
    encode_decode v := Prod.ext (Subtype.ext (join_word _ _).1)
      ((congrArg WitnessEquiv.boolFin.encode (join_word v.1.val _).2).trans
        (WitnessEquiv.boolFin.encode_decode _))
  }

def divided := (reduction false).toUniform.trans tag


theorem tag_size (s : Signed.Instance) :
    let q := ((reduction false).map s).val
    ((divided.map s).val.n,(divided.map s).val.tape.length) = (q.n+1,q.tape.length) := by
  change (((reduction false).map s).val.n+1,(((reduction false).map s).val.tape.map weaken).length) = _
  rw [List.length_map]

variable {S : Problem} (before : ParsimoniousReduction S Signed)

def route := before.trans (reduction false)
def taggedRoute := before.toUniform.trans divided

theorem decision (s : S.Instance) : Nonempty (Solutions S s) ↔
    Nonempty (Solutions Positive ((route before).map s)) :=
  (route before).preserves_decision s

section
variable (s : S.Instance) [BEq (Solutions S s)] [LawfulBEq (Solutions S s)]
  (src : Enumeration (Solutions S s))
include src

theorem exact_count (dst : Enumeration (Solutions Positive ((route before).map s))) :
    dst.values.length = src.values.length :=
  witness_count_eq ((route before).witnesses s).symm dst src

theorem divided_count (dst : Enumeration (Solutions Positive ((taggedRoute before).map s))) :
    dst.values.length = src.values.length*2 ∧ dst.values.length/2 = src.values.length :=
  let e := (taggedRoute before).witnesses s
  ⟨uniform_count_eq e src dst,uniform_count_recover e
    ((taggedRoute before).positive s) src dst⟩


end

/-- An incoming uniform factor survives the positive suffix unchanged. -/
theorem transport (f : UniformReduction S Signed) (i : S.Instance) :
    (f.trans (reduction false).toUniform).factor i = f.factor i := by
  change f.factor i * 1 = _
  exact Nat.mul_one _

end NPFormal.NaeAliases
