import BankPhase

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000

namespace PositiveBank
open NPFormal NPFormal.TripleBridge
variable {n : Nat}

def weakenLit (l : Literal n) : Literal (n+1) := ⟨l.index.castSucc,l.positive⟩
def weaken (t : Triple n) : Triple (n+1) :=
  ⟨weakenLit t.first,weakenLit t.second,weakenLit t.third⟩
def pad (p : Input) : Input := ⟨p.n+1,p.tape.map weaken⟩

theorem positive_pad (p : Input) : Kind.wellFormed .positiveExactOne (pad p) =
    Kind.wellFormed .positiveExactOne p := by
  simp [Kind.wellFormed,Kind.positive,Kind.exact,pad,weaken,weakenLit,Triple.literals,
    Function.comp_def]

def drop (w : Fin (n+1) → Bool) := fun i : Fin n => w i.castSucc
def push (w : Fin n → Bool) (b : Bool) : Fin (n+1) → Bool := Fin.lastCases b w

theorem split_word (w : Fin (n+1) → Bool) : push (drop w) (w (Fin.last n)) = w := by
  funext i
  induction i using Fin.lastCases <;> simp [push,drop]

theorem join_word (w : Fin n → Bool) (b : Bool) :
    drop (push w b) = w ∧ push w b (Fin.last n) = b := by
  constructor
  · funext i
    simp [drop,push]
  · simp [push]

theorem padded_accepts (p : Input) (w : Fin (p.n+1) → Bool) :
    accepts .positiveExactOne (pad p) w = accepts .positiveExactOne p (drop w) := by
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
      (padded_accepts s.val _).trans ((congrArg (accepts .positiveExactOne s.val)
        (join_word _ _).1).trans v.1.property)⟩
    decode_encode w := Subtype.ext (by
      change push (drop w.val) (WitnessEquiv.boolFin.decode (WitnessEquiv.boolFin.encode _)) = _
      rw [WitnessEquiv.boolFin.decode_encode]
      exact split_word w.val)
    encode_decode v := Prod.ext (Subtype.ext (join_word _ _).1)
      ((congrArg WitnessEquiv.boolFin.encode (join_word v.1.val _).2).trans
        (WitnessEquiv.boolFin.encode_decode _))
  }

def divided := compact.toUniform.trans tag

theorem tagged_size (s : Signed.Instance) :
    let r := (mixed s.val).length
    ((divided.map s).val.n,(divided.map s).val.tape.length) =
      (s.val.n+r+helpers r+1,s.val.tape.length+guards r) := by
  change ((compact.map s).val.n+1,((compact.map s).val.tape.map weaken).length) = _
  rw [List.length_map]
  exact congrArg (fun p : Nat × Nat => (p.1+1,p.2)) (size s)

variable {S : Problem} (before : ParsimoniousReduction S Signed)

def route := before.trans compact
def taggedRoute := before.toUniform.trans divided

theorem decision (s : S.Instance) : Nonempty (Solutions S s) ↔
    Nonempty (Solutions Positive ((route before).map s)) :=
  (route before).preserves_decision s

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

end PositiveBank
