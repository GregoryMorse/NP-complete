import ExactOneEmission

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOneWitnesses
open Complexity.SAT TripleBridge ExactOneTape ExactOneEmission
open NaeTape (gateInputs residual)

private theorem traces_congr (compact : Bool) (n : Nat) (cs : List (List NaeTape.Raw))
    (a b : Assignment) (safe : FlatCompiler.Below n cs) (same : ∀ i, i<n → a i=b i) :
    traces compact a cs = traces compact b cs := by
  unfold traces
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro c hc
  cases c with
  | nil => rfl
  | cons x xs =>
    have eval (l : NaeTape.Raw) (hl : l ∈ x::xs) :
        evalLiteral a l = evalLiteral b l := by
      simp [evalLiteral,same l.var (safe _ hc l hl)]
    have inputs : (gateInputs compact xs).map (evalLiteral a) =
        (gateInputs compact xs).map (evalLiteral b) := by
      apply List.map_congr_left
      intro l hl
      apply eval l (List.mem_cons_of_mem _ ?_)
      cases compact
      · exact hl
      · exact List.dropLast_subset xs hl
    have last : (residual compact xs).map (evalLiteral a) =
        (residual compact xs).map (evalLiteral b) := by
      cases h : residual compact xs with
      | none => rfl
      | some l =>
        have included : l ∈ xs := by
          cases compact
          · simp [residual] at h
          · have found : xs.getLast? = some l := by simpa [residual] using h
            obtain ⟨front,eq⟩ := List.getLast?_eq_some_iff.mp found
            simp [eq]
        simp [eval l (List.mem_cons_of_mem _ included)]
    simp [clauseTrace,eval x (by simp),inputs,last]

def decode (compact : Bool) (f : NPFormal.CNF) (w : Fin (dimension compact f) → Bool) : Fin f.n → Bool :=
  PalomarBridge.restrict f.n (PalomarBridge.extend w)

def suffix (compact : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool) : List Bool :=
  anchorBits compact f ++ traces compact (PalomarBridge.extend w) (PalomarBridge.formula f)

@[simp] theorem suffix_length (compact : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool) :
    (suffix compact f w).length = (anchorBits compact f).length + auxiliaries compact (PalomarBridge.formula f) := by
  simp [suffix]

def build (compact : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool) : Fin (dimension compact f) → Bool :=
  PalomarBridge.restrict _ (FlatCompiler.extendAt (PalomarBridge.extend w) f.n (suffix compact f w))

theorem build_decode (compact : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool) :
    decode compact f (build compact f w) = w := by
  funext i
  have size : i.val < dimension compact f := by
    have hi := i.isLt
    simp only [dimension,start]
    omega
  simp [decode,build,PalomarBridge.restrict,PalomarBridge.extend,FlatCompiler.extendAt,size,i.isLt]

theorem live_accepts (compact : Bool) (f : NPFormal.CNF) (ok : bad f = false)
    (w : Fin (dimension compact f) → Bool) :
    TripleBridge.accepts .exactOne (live compact f ok) w = true ↔
      FlatCompiler.block (PalomarBridge.extend w) f.n
        ((anchorBits compact f).length + auxiliaries compact (PalomarBridge.formula f)) =
          suffix compact f (decode compact f w) ∧ f.Satisfied (decode compact f w) := by
  rw [live_iff]
  let a := PalomarBridge.extend w
  have source : evalCNF a (PalomarBridge.formula f) = true ↔ f.Satisfied (decode compact f w) :=
    PalomarBridge.eval_iff f a
  have traceEq := traces_congr compact f.n (PalomarBridge.formula f) a
    (PalomarBridge.extend (decode compact f w)) (FlatCompiler.input_below f)
    (fun i hi => by simp [a,decode,PalomarBridge.extend,PalomarBridge.restrict,hi])
  change (_ = anchorBits compact f ++ traces compact a _ ∧ evalCNF a _ = true) ↔ _
  rw [traceEq,source]
  rfl

theorem build_accepts (compact : Bool) (f : NPFormal.CNF) (ok : bad f = false)
    (w : Fin f.n → Bool) (sat : f.Satisfied w) :
    TripleBridge.accepts .exactOne (live compact f ok) (build compact f w) = true := by
  apply (live_accepts compact f ok _).mpr
  rw [build_decode,← suffix_length compact f w]
  refine ⟨?_,sat⟩
  apply FlatCompiler.block_eq_list
  intro i hi
  have fits : f.n+i < dimension compact f := by
    rw [suffix_length] at hi
    simp only [dimension,start]
    omega
  have outside : ¬ f.n+i < f.n := by omega
  simp [PalomarBridge.extend,build,PalomarBridge.restrict,FlatCompiler.extendAt,fits,outside]

theorem recover_word (compact : Bool) (f : NPFormal.CNF) (ok : bad f = false)
    (w : Fin (dimension compact f) → Bool)
    (good : TripleBridge.accepts .exactOne (live compact f ok) w = true) :
      build compact f (decode compact f w) = w := by
  obtain ⟨completion,_⟩ := (live_accepts compact f ok w).mp good
  funext i
  by_cases head : i.val < f.n
  · simp [build,decode,PalomarBridge.restrict,FlatCompiler.extendAt,PalomarBridge.extend,head,i.isLt]
  · have within : i.val - f.n < (anchorBits compact f).length + auxiliaries compact (PalomarBridge.formula f) := by
      have h := i.isLt
      simp only [dimension,start] at h
      omega
    have atValue := congrArg (fun bits => bits.getD (i.val - f.n) false) completion
    rw [FlatCompiler.block_getD _ _ _ _ within,show f.n+(i.val-f.n)=i.val by omega] at atValue
    simpa [build,PalomarBridge.restrict,FlatCompiler.extendAt,PalomarBridge.extend,i.isLt,head] using atValue.symm

private theorem bad_source (f : NPFormal.CNF) (h : bad f = true) (w : Fin f.n → Bool) :
    ¬f.Satisfied w := by
  obtain ⟨c,member,isEmpty⟩ := List.any_eq_true.mp h
  have eq : c = [] := List.isEmpty_iff.mp isEmpty
  intro accepted
  have needed := List.all_eq_true.mp ((PalomarBridge.satisfied_iff_all f w).mp accepted) c member
  simp [eq] at needed

private theorem bad_target (w : Fin failed.n → Bool) :
    TripleBridge.accepts .exactOne failed w ≠ true := by
  have on : zeroGuard .exactOne failed = true := by decide
  rw [guard_unsat _ _ on w]
  decide

def target (compact : Bool) (f : NPFormal.CNF) : (sourceProblem .exactOne).Instance :=
  ⟨output compact f,rfl⟩

def exact (compact : Bool) : ParsimoniousReduction satProblem (sourceProblem .exactOne) where
  map f := target compact f
  witnesses f := by
    change WitnessEquiv (Solutions satProblem f)
      {w : Fin (output compact f).n → Bool // TripleBridge.accepts .exactOne (output compact f) w = true}
    cases h : bad f
    · rw [show output compact f = live compact f h by simp [output,h]]
      exact {
        encode := fun s => ⟨build compact f s.val,build_accepts _ _ h _ s.property⟩
        decode := fun t => ⟨decode compact f t.val,((live_accepts compact f h t.val).mp t.property).2⟩
        decode_encode := fun _ => Subtype.ext (build_decode _ _ _)
        encode_decode := fun t => Subtype.ext (recover_word _ _ h _ t.property) }
    · rw [show output compact f = failed by simp [output,h]]
      have hs (s : Solutions satProblem f) : False := bad_source f h s.val s.property
      have ht (t : {w : Fin failed.n → Bool // TripleBridge.accepts .exactOne failed w = true}) :
          False := bad_target t.val t.property
      exact ⟨fun s => (hs s).elim,fun t => (ht t).elim,fun s => (hs s).elim,fun t => (ht t).elim⟩

def exactThree (compact : Bool) : ParsimoniousReduction NumericRoutes.threeSatProblem (sourceProblem .exactOne) :=
  TypedCNF.inclusion.trans (exact compact)

end NPFormal.ExactOneWitnesses
