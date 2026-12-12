import OneHotNarrowComparison
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CNFIndependentTag
open GadgetSubstitution
open OneHotNarrowComparison (ofTape)

def signed (f : CNF) : Formula (Fin f.n) :=
  f.clauses.map (List.map (fun l => ⟨l.index,l.positive⟩))

theorem restored (f : CNF) : FiniteCNF.formula f.n (signed f)=f := by
  have literals (l : Literal f.n) : (⟨l.index,l.positive⟩ : Literal f.n)=l := by cases l; rfl
  cases f
  simp [FiniteCNF.formula,signed,List.map_map,Function.comp_def,literals]

def emit (f : CNF) : CNF := FiniteCNF.formula (f.n+1) (CNFFreeBit.rows (signed f))

def lift {W : Type} (f : CNF) (e : WitnessEquiv W (Solutions satProblem f)) :
    WitnessEquiv (W × Bool) (Solutions satProblem (emit f)) := by
  let rename : WitnessEquiv (Solutions satProblem f)
      (Solutions satProblem (FiniteCNF.formula f.n (signed f))) :=
    (restored f).symm ▸ (WitnessEquiv.refl (Solutions satProblem f))
  exact FunctionalBlocks.taggedWitnesses (signed f)
    (e.trans (rename.trans (FiniteCNF.formulaWitnesses f.n (signed f)).symm))

theorem count_factor {W : Type} (f : CNF) (e : WitnessEquiv W (Solutions satProblem f))
    (source : Enumeration W) :
    EncodingBounds.modelCount (emit f).n (PalomarBridge.formula (emit f))=source.values.length*2 := by
  have equal := OrdinaryCNF.count_of_equiv (emit f) (lift f e)
    (source.product BooleanGadgets.boolEnumeration)
  simpa only [Enumeration.product_length,BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil] using equal

theorem size_add (f : CNF) : ofTape (emit f)=(⟨1,0,0,0⟩ : VariableOneHot.Cost).add (ofTape f) := by
  have base : (signed f).map List.length=f.clauses.map List.length := by
    simp [signed,List.map_map,Function.comp_def]
  have k : (emit f).clauses.map List.length=f.clauses.map List.length := by
    simp only [emit,FiniteCNF.formula,List.map_map,Function.comp_def,List.length_map]
    exact (substitution_sizes _ (signed f)).2.trans base
  have m := congrArg List.length k
  simp only [List.length_map] at m
  change (⟨f.n+1,_,_,_⟩ : VariableOneHot.Cost)=_
  simp only [VariableOneHot.Cost.add,ofTape,m,ClauseCosts.width,k,Nat.add_zero,Nat.zero_add,Nat.zero_max,
    Nat.add_comm]

end NPFormal.CNFIndependentTag
