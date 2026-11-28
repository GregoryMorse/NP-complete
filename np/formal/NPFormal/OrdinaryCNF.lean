import NPFormal.FiniteModels
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.OrdinaryCNF

def witnesses (f : CNF) : WitnessEquiv (Solutions satProblem f)
    (FiniteModels.Model f.n (PalomarBridge.formula f)) where
  encode w := ⟨w.val,by
    apply (PalomarBridge.eval_iff f (PalomarBridge.extend w.val)).mpr
    have correct : f.Satisfied w.val := w.property
    exact Eq.mpr (congrArg f.Satisfied (PalomarBridge.restrict_extend w.val)) correct⟩
  decode w := ⟨w.val,by
    have accepted := (PalomarBridge.eval_iff f (PalomarBridge.extend w.val)).mp w.property
    change f.Satisfied w.val
    simpa only [PalomarBridge.restrict_extend] using accepted⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def enumeration (f : CNF) : Enumeration (Solutions satProblem f) :=
  (FiniteModels.enumeration f.n (PalomarBridge.formula f)).map (witnesses f).symm

theorem enumeration_length (f : CNF) :
    (enumeration f).values.length = EncodingBounds.modelCount f.n (PalomarBridge.formula f) := by
  change (((FiniteModels.enumeration f.n (PalomarBridge.formula f)).values).map _).length = _
  rw [List.length_map,FiniteModels.enumeration_length]

theorem count_of_equiv {A : Type} (f : CNF) (equivalence : WitnessEquiv A (Solutions satProblem f))
    (sources : Enumeration A) :
    EncodingBounds.modelCount f.n (PalomarBridge.formula f) = sources.values.length := by
  classical
  letI : BEq (Solutions satProblem f) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions satProblem f) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have equal := witness_count_eq equivalence sources (enumeration f)
  simpa only [enumeration_length] using equal.symm

end NPFormal.OrdinaryCNF
