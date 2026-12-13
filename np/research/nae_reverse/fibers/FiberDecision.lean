import FiberSplit
import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeFibers.Split
open NPFormal Complexity.SAT TripleBridge NaeTape NaeEmission

open NaeWitnesses

theorem safe (f : NPFormal.CNF) : ∀ t∈emit (start f) (shifted f),bounded (dimension true f) t :=
  fun t m => tape_below true _ _ (by simp [start]) (shifted_below f) t ((subEmit _ _).subset m)

def leanTape (f : NPFormal.CNF) := pack (dimension true f) (emit (start f) (shifted f)) (safe f)

def layout (f : NPFormal.CNF) : Input := if bad f then failed else leanTape f

theorem push (f : NPFormal.CNF) (x : Fin f.n → Bool) (sat : f.Satisfied x) :
    accepts .nae (leanTape f) (build true f x false)=true := by
  let w := build true f x false
  have pos : 0<dimension true f := by unfold dimension start; omega
  have h := (pack_semantics _ pos _ (tape_below true _ _ (by simp [start]) (shifted_below f))
    w false).mp (build_accepts true false f x sat false (by simp))
  apply (pack_semantics _ pos _ (safe f) w false).mpr
  exact ⟨List.all_eq_true.mpr (fun t m => List.all_eq_true.mp h.1 t ((subEmit _ _).subset m)),h.2⟩

theorem pull (f : NPFormal.CNF) (w : Fin (dimension true f) → Bool)
    (ok : accepts .nae (leanTape f) w=true) : f.Satisfied (decode true f w) := by
  have pos : 0<dimension true f := by unfold dimension start; omega
  have valid := ((pack_semantics _ pos _ (safe f) w false).mp ok).1
  rw [← relative_preserves] at valid
  have sat := soundEmit _ (relative_reference _) _ _ valid
  have shiftedEval (a : NaeTape.Word) :
      evalCNF a (shifted f)=evalCNF (fun i => a (i+1)) (PalomarBridge.formula f) := by
    simp [shifted,evalCNF,evalClause,List.all_map,List.any_map,Function.comp_def,evalLiteral,shift]
    rfl
  rw [shiftedEval] at sat
  exact (PalomarBridge.eval_iff f (fun i => relative (PalomarBridge.extend w) (i+1))).mp sat

def decision : DecisionReduction satProblem (sourceProblem .nae) where
  map f := ⟨layout f,rfl⟩
  correct f := by
    by_cases h : bad f=true
    · have eq : layout f=output true f := by simp [layout,output,h]
      have same : (⟨layout f,rfl⟩ : (sourceProblem .nae).Instance)=
          (counted true).map f := Subtype.ext eq
      rw [same]
      exact (counted true).toDecision.correct f
    · rw [show (⟨layout f,rfl⟩ : (sourceProblem .nae).Instance)=
          (⟨leanTape f,rfl⟩ : (sourceProblem .nae).Instance) from
          Subtype.ext (show layout f=leanTape f by simp [layout,h])]
      exact ⟨fun ⟨x⟩ => ⟨⟨_,push f x.val x.property⟩⟩,
        fun ⟨w⟩ => ⟨⟨_,pull f w.val w.property⟩⟩⟩

theorem decisionSize (f : NPFormal.CNF) :
    NaeSizes.emitted (layout f) =
    if bad f then (1,1) else (f.n+1+NaeSizes.slots true f,f.clauses.length+NaeSizes.slots true f) := by
  unfold layout
  split
  · rfl
  apply Prod.ext
  · change start f + auxiliaries true (shifted f)=_
    rw [NaeSizes.shifted_slots]
    rfl
  · calc
      _ = (emit (start f) (shifted f)).length :=
        @List.length_pmap _ _ (bounded (dimension true f)) (typedTriple (dimension true f)) _ _
      _ = _ := by
        rw [size,NaeSizes.shifted_slots]
        simp [shifted,PalomarBridge.formula]

variable {S : Problem} (before : ParsimoniousReduction S satProblem) (p : S.Instance)
def through := before.toUniform.trans (counted true)

theorem decideThrough : Nonempty (Solutions S p) ↔
    Nonempty (Solutions (sourceProblem .nae) (decision.map (before.map p))) :=
  (before.preserves_decision p).trans (decision.correct _)

theorem normalizedCount (a : Enumeration (Solutions S p))
    [BEq (Solutions (sourceProblem .normalizedNae) ((before.trans (normalized true)).map p))]
    [LawfulBEq (Solutions (sourceProblem .normalizedNae) ((before.trans (normalized true)).map p))]
    (b : Enumeration (Solutions (sourceProblem .normalizedNae) ((before.trans (normalized true)).map p))) :
    a.values.length=b.values.length :=
  witness_count_eq ((before.trans (normalized true)).witnesses p) a b

theorem rawCount [BEq (Solutions S p)] [LawfulBEq (Solutions S p)]
    (a : Enumeration (Solutions S p)) (b : Enumeration (Solutions (sourceProblem .nae) ((through before).map p))) :
    b.values.length=a.values.length*2 ∧ b.values.length/2=a.values.length :=
  ⟨uniform_count_eq ((through before).witnesses p) a b,
   uniform_count_recover ((through before).witnesses p) ((through before).positive p) a b⟩

end NaeFibers.Split
