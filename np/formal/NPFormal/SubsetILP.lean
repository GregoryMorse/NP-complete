import NPFormal.SubsetKernels
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetILP
open SubsetDuality SubsetRows SubsetKernels

def output (kind : Kind) (p : Instance) (compact : Bool) : BinaryILP.Instance :=
  if compact then
    if impossible kind p then BinaryILP.falseInstance else
    if extreme kind p then
      if (conflicts kind p).length=0 then BinaryILP.trueInstance else BinaryILP.falseInstance
    else rowOutput kind p (keepCard kind p)
  else rowOutput kind p true

def regularWitnesses (kind : Kind) (p : Instance) :
    WitnessEquiv (Solutions (problem kind) p)
      (Solutions BinaryILP.problem (rowOutput kind p (keepCard kind p))) where
  encode w := ⟨w.val,(regular_semantics kind p w.val).mp w.property⟩
  decode w := ⟨w.val,(regular_semantics kind p w.val).mpr w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def rawWitnesses (kind : Kind) (p : Instance) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions BinaryILP.problem (rowOutput kind p true)) where
  encode w := ⟨w.val,(raw_semantics kind p w.val).mp w.property⟩
  decode w := ⟨w.val,(raw_semantics kind p w.val).mpr w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def uniqueWitnesses (kind : Kind) (p : Instance) (boundary : extreme kind p=true)
    (zero : (conflicts kind p).length=0) :
    WitnessEquiv (Solutions (problem kind) p) (Solutions BinaryILP.problem BinaryILP.trueInstance) :=
  FiniteResolution.singleton ⟨canonical kind p,(canonical_source kind p boundary).mpr zero⟩
    (fun w => Subtype.ext (extreme_word kind p boundary w.val w.property))
    ⟨BinaryILP.emptyWord,BinaryILP.true_accepts _⟩ BinaryILP.true_unique

def reduction (kind : Kind) (compact : Bool) : ParsimoniousReduction (problem kind) BinaryILP.problem where
  map p := output kind p compact
  witnesses p := by
    change WitnessEquiv (Solutions (problem kind) p) (Solutions BinaryILP.problem (output kind p compact))
    unfold output
    split
    · split
      · next bad =>
        exact FiniteResolution.empty (fun w => impossible_empty kind p bad w.val w.property) BinaryILP.false_empty
      · split
        · next boundary =>
          split
          · next zero => exact uniqueWitnesses kind p boundary zero
          · next nonzero =>
            exact FiniteResolution.empty (fun w => extreme_empty kind p boundary nonzero w.val w.property)
              BinaryILP.false_empty
        · exact regularWitnesses kind p
    · exact rawWitnesses kind p

theorem count_eq (kind : Kind) (p : Instance) (compact : Bool)
    [BEq (Solutions BinaryILP.problem (output kind p compact))]
    [LawfulBEq (Solutions BinaryILP.problem (output kind p compact))]
    (original : Enumeration (Solutions (problem kind) p))
    (transformed : Enumeration (Solutions BinaryILP.problem (output kind p compact))) :
    original.values.length=transformed.values.length := by
  let e : WitnessEquiv (Solutions (problem kind) p) (Solutions BinaryILP.problem (output kind p compact)) :=
    (reduction kind compact).witnesses p
  exact witness_count_eq e original transformed

end NPFormal.SubsetILP
