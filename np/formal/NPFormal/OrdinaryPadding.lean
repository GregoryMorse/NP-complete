import NPFormal.FunctionalBlocks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OrdinaryPadding
open GadgetSubstitution

def rows (f : CNF) : Formula (Fin f.n) :=
  f.clauses.map (List.map (fun l => ⟨l.index,l.positive⟩))

theorem semantics (f : CNF) (w : Fin f.n → Bool) : evaluate .cnf (rows f) w=true ↔ f.Satisfied w := by
  rw [PalomarBridge.satisfied_iff_all]
  simp [rows,evaluate,rowTruth,List.all_map,List.any_map,Function.comp_def,Signed.eval,Literal.eval]

def rawWitnesses (f : CNF) : WitnessEquiv (Solutions satProblem f)
    {w : Fin f.n → Bool // evaluate .cnf (rows f) w=true} where
  encode w := ⟨w.val,(semantics f w.val).mpr w.property⟩
  decode w := ⟨w.val,(semantics f w.val).mp w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def output (f : CNF) : CNF := FiniteCNF.formula (f.n+1) (CNFFreeBit.rows (rows f))

def witnesses {A : Type} {f : CNF} (e : WitnessEquiv A (Solutions satProblem f)) :
    WitnessEquiv (A × Bool) (Solutions satProblem (output f)) :=
  FunctionalBlocks.taggedWitnesses (rows f) (e.trans (rawWitnesses f))

theorem encode_eval {A : Type} {f : CNF} (e : WitnessEquiv A (Solutions satProblem f)) (source : A) (tag : Bool) :
    ((witnesses e).encode (source,tag)).val=Fin.lastCases tag ((e.encode source).val) := rfl

theorem count_factor (f : CNF) :
    EncodingBounds.modelCount (output f).n (PalomarBridge.formula (output f))=
      EncodingBounds.modelCount f.n (PalomarBridge.formula f)*2 := by
  have counted := OrdinaryCNF.count_of_equiv (output f) (witnesses (WitnessEquiv.refl (Solutions satProblem f)))
    ((OrdinaryCNF.enumeration f).product BooleanGadgets.boolEnumeration)
  simpa [Enumeration.product_length,OrdinaryCNF.enumeration_length,BooleanGadgets.boolEnumeration] using counted

theorem parameters (f : CNF) : (output f).n=f.n+1 ∧
    (output f).clauses.length=f.clauses.length ∧
    ((output f).clauses.map List.length).sum=(f.clauses.map List.length).sum := by
  have preserved := CNFFreeBit.parameters (rows f)
  have emitted := FiniteCNF.formula_parameters (f.n+1) (CNFFreeBit.rows (rows f))
  simp only [rows,List.length_map,List.map_map,Function.comp_def] at preserved
  change (output f).n=_ ∧ _
  simp only [output,emitted.1,emitted.2.1,emitted.2.2]
  simpa [rows,List.length_map,List.map_map,Function.comp_def] using preserved

end NPFormal.OrdinaryPadding
