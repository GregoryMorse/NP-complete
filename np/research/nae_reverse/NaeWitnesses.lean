import NaeEmission

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeWitnesses
open Complexity.SAT TripleBridge NaeTape NaeEmission

private def base {n : Nat} (w : Fin n → Bool) : NaeTape.Word
  | 0 => false
  | i+1 => PalomarBridge.extend w i

private def anchored (compact : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool) : NaeTape.Word :=
  FlatCompiler.extendAt (base w) (start f) (traces compact (base w) (shifted f))

def build (compact : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool) (phase : Bool) :
    Fin (dimension compact f) → Bool := fun i => Bool.xor (anchored compact f w i.val) phase

private def refIndex (compact : Bool) (f : NPFormal.CNF) : Fin (dimension compact f) :=
  ⟨0,by unfold dimension start; omega⟩

def tagOf (compact : Bool) (f : NPFormal.CNF) (w : Fin (dimension compact f) → Bool) : Bool :=
  w (refIndex compact f)

def decode (compact : Bool) (f : NPFormal.CNF) (w : Fin (dimension compact f) → Bool) : Fin f.n → Bool :=
  fun i => relative (PalomarBridge.extend w) (i.val+1)

private theorem base_eq (f : NPFormal.CNF) (compact : Bool) (w : Fin (dimension compact f) → Bool)
    (i : Nat) (h : i < start f) : base (decode compact f w) i = relative (PalomarBridge.extend w) i := by
  cases i with
  | zero => exact (relative_reference _).symm
  | succ i =>
      have within : i < f.n := by unfold start at h; omega
      simp [base,PalomarBridge.extend,decode,within]

private theorem traces_congr (compact : Bool) (n : Nat) (cs : List (List Raw))
    (a b : NaeTape.Word) (safe : FlatCompiler.Below n cs) (same : ∀ i, i<n → a i=b i) :
    traces compact a cs = traces compact b cs := by
  unfold traces
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro c hc
  cases c with
  | nil => rfl
  | cons x xs =>
      have head : evalLiteral a x = evalLiteral b x := by
        have h := same x.var (safe _ hc x (by simp))
        simp [evalLiteral,h]
      have inputs : (gateInputs compact xs).map (evalLiteral a) =
          (gateInputs compact xs).map (evalLiteral b) := by
        apply List.map_congr_left
        intro l found
        have included : l ∈ xs := by
          cases compact
          · exact found
          · exact List.dropLast_subset xs found
        have h := same l.var (safe _ hc l (by simp [included]))
        simp [evalLiteral,h]
      simp [clauseTrace,head,inputs]

private theorem shifted_eval (f : NPFormal.CNF) (a : NaeTape.Word) :
    evalCNF a (shifted f) = evalCNF (fun i => a (i+1)) (PalomarBridge.formula f) := by
  simp [shifted,evalCNF,evalClause,List.all_map,List.any_map,Function.comp_def,evalLiteral,shift]
  rfl

theorem live_accepts (compact normalized : Bool) (f : NPFormal.CNF)
    (w : Fin (dimension compact f) → Bool) :
    TripleBridge.accepts (targetKind normalized) (live compact f) w = true ↔
      f.Satisfied (decode compact f w) ∧
      FlatCompiler.block (relative (PalomarBridge.extend w)) (start f) (auxiliaries compact (shifted f)) =
        traces compact (relative (PalomarBridge.extend w)) (shifted f) ∧
      (normalized = true → tagOf compact f w = false) := by
  have pos : 0 < dimension compact f := (refIndex compact f).isLt
  have sem := pack_semantics _ pos (tape compact (start f) (shifted f))
    (tape_below compact (start f) (shifted f) (by simp [start]) (shifted_below f)) w normalized
  change _ ↔ _
  apply sem.trans
  rw [← relative_preserves, tape_iff compact _ (relative_reference _),shifted_eval]
  have source := PalomarBridge.eval_iff f (fun i => relative (PalomarBridge.extend w) (i+1))
  rw [source]
  exact ⟨fun ⟨⟨traceEq,sat⟩,pin⟩ => ⟨sat,traceEq,pin⟩,
    fun ⟨sat,traceEq,pin⟩ => ⟨⟨traceEq,sat⟩,pin⟩⟩

@[simp] theorem build_tag (compact : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool) (phase : Bool) :
    tagOf compact f (build compact f w phase) = phase := by
  have positive : 0 < start f := by simp [start]
  change Bool.xor (anchored compact f w 0) phase = _
  simp [anchored,FlatCompiler.extendAt,positive,base]

private theorem build_relative (compact : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool)
    (phase : Bool) (i : Nat) (hi : i < dimension compact f) :
    relative (PalomarBridge.extend (build compact f w phase)) i = anchored compact f w i := by
  have h0 := (refIndex compact f).isLt
  change 0 < dimension compact f at h0
  change Bool.xor (PalomarBridge.extend (build compact f w phase) i)
    (PalomarBridge.extend (build compact f w phase) 0) = _
  simp only [PalomarBridge.extend,hi,h0,dite_true]
  have h : build compact f w phase ⟨0,h0⟩ = phase := build_tag compact f w phase
  rw [h]
  change Bool.xor (Bool.xor (anchored compact f w i) phase) phase = _
  cases phase <;> cases v : anchored compact f w i <;> rfl

@[simp] theorem build_decode (compact : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool) (phase : Bool) :
    decode compact f (build compact f w phase) = w := by
  funext i
  have within : i.val + 1 < start f := by
    have h := i.isLt
    unfold start
    omega
  have hi : i.val + 1 < dimension compact f := Nat.lt_of_lt_of_le within (Nat.le_add_right _ _)
  change relative (PalomarBridge.extend (build compact f w phase)) (i.val+1) = _
  rw [build_relative _ _ _ _ _ hi]
  simp [anchored,FlatCompiler.extendAt,within,base,PalomarBridge.extend,i.isLt]

theorem build_accepts (compact normalized : Bool) (f : NPFormal.CNF) (w : Fin f.n → Bool)
    (sat : f.Satisfied w) (phase : Bool) (phaseOK : normalized = true → phase = false) :
    TripleBridge.accepts (targetKind normalized) (live compact f) (build compact f w phase) = true := by
  apply (live_accepts compact normalized f _).mpr
  refine ⟨by simpa using sat,?_,by simpa using phaseOK⟩
  let a := relative (PalomarBridge.extend (build compact f w phase))
  let values := traces compact (base w) (shifted f)
  have same (i : Nat) (hi : i < start f) : a i = base w i := by
    rw [show a i = anchored compact f w i from
      build_relative compact f w phase i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))]
    exact FlatCompiler.extendAt_original _ _ _ _ hi
  have traceEq := traces_congr compact (start f) (shifted f) a (base w) (shifted_below f) same
  change FlatCompiler.block a (start f) (auxiliaries compact (shifted f)) =
    traces compact a (shifted f)
  rw [traceEq]
  have len : values.length = auxiliaries compact (shifted f) := traces_length _ _ _
  rw [← len]
  apply FlatCompiler.block_eq_list
  intro i hi
  have h : start f + i < dimension compact f := by unfold dimension; omega
  rw [show a (start f+i) = anchored compact f w (start f+i) from build_relative _ _ _ _ _ h]
  have eq : start f+i-start f=i := by omega
  have bound : ¬start f+i<start f := by omega
  simp [anchored,FlatCompiler.extendAt,bound,eq,values]

theorem recover_word (compact normalized : Bool) (f : NPFormal.CNF)
    (w : Fin (dimension compact f) → Bool)
    (good : TripleBridge.accepts (targetKind normalized) (live compact f) w = true) :
    build compact f (decode compact f w) (tagOf compact f w) = w := by
  let a := relative (PalomarBridge.extend w)
  let original := decode compact f w
  obtain ⟨_,blockEq,_⟩ := (live_accepts compact normalized f w).mp good
  have traceEq := traces_congr compact (start f) (shifted f) (base original) a (shifted_below f)
    (base_eq f compact w)
  funext i
  have atLane : anchored compact f original i.val = a i.val := by
    by_cases before : i.val<start f
    · rw [anchored,FlatCompiler.extendAt_original _ _ _ _ before]
      exact base_eq f compact w _ before
    · have bounded : i.val-start f < auxiliaries compact (shifted f) := by
        have h := i.isLt
        unfold dimension at h
        omega
      have ev := congrArg (fun xs => xs.getD (i.val-start f) false) blockEq
      rw [FlatCompiler.block_getD _ _ _ _ bounded] at ev
      have add : start f+(i.val-start f)=i.val := by omega
      rw [add] at ev
      simp only [anchored,FlatCompiler.extendAt,before,dite_false,ite_false,traceEq]
      exact ev.symm
  change Bool.xor (anchored compact f original i.val) (tagOf compact f w) = w i
  rw [atLane]
  change Bool.xor (Bool.xor (PalomarBridge.extend w i.val) (PalomarBridge.extend w 0))
    (tagOf compact f w) = w i
  have pos : 0 < dimension compact f := (refIndex compact f).isLt
  simp only [PalomarBridge.extend,i.isLt,pos,dite_true,tagOf,refIndex]
  cases w ⟨0,pos⟩ <;> cases w i <;> rfl

def target (compact normalized : Bool) (f : NPFormal.CNF) : (sourceProblem (targetKind normalized)).Instance :=
  ⟨output compact f,wellFormed compact normalized f⟩

private theorem bad_source (f : NPFormal.CNF) (h : bad f = true) (w : Fin f.n → Bool) :
    ¬f.Satisfied w := by
  obtain ⟨c,member,isEmpty⟩ := List.any_eq_true.mp h
  have eq : c = [] := List.isEmpty_iff.mp isEmpty
  intro accepted
  have needed := List.all_eq_true.mp ((PalomarBridge.satisfied_iff_all f w).mp accepted) c member
  simp [eq] at needed

private theorem bad_target (normalized : Bool) (w : Fin failed.n → Bool) :
    TripleBridge.accepts (targetKind normalized) failed w ≠ true := by
  have on : zeroGuard (targetKind normalized) failed = true := by cases normalized <;> decide
  rw [guard_unsat _ _ on w]
  decide

def normalized (compact : Bool) : ParsimoniousReduction satProblem (sourceProblem .normalizedNae) where
  map f := target compact true f
  witnesses f := by
    change WitnessEquiv (Solutions satProblem f)
      {w : Fin (output compact f).n → Bool // TripleBridge.accepts (targetKind true) (output compact f) w = true}
    cases h : bad f
    · rw [show output compact f = live compact f by simp [output,h]]
      refine {
        encode := fun s => ⟨build compact f s.val false,build_accepts _ _ _ _ s.property _ (fun _ => rfl)⟩
        decode := fun t => ⟨decode compact f t.val,((live_accepts compact true f t.val).mp t.property).1⟩
        decode_encode := fun _ => Subtype.ext (build_decode _ _ _ _)
        encode_decode := fun t => ?_ }
      apply Subtype.ext
      have key := recover_word compact true f t.val t.property
      rw [((live_accepts compact true f t.val).mp t.property).2.2 rfl] at key
      exact key
    · rw [show output compact f = failed by simp [output,h]]
      have hs (s : Solutions satProblem f) : False := bad_source f h s.val s.property
      have ht (t : {w : Fin failed.n → Bool // TripleBridge.accepts (targetKind true) failed w = true}) :
          False := bad_target true t.val t.property
      exact ⟨fun s => (hs s).elim,fun t => (ht t).elim,fun s => (hs s).elim,fun t => (ht t).elim⟩

def counted (compact : Bool) : UniformReduction satProblem (sourceProblem .nae) where
  map f := target compact false f
  factor _ := 2
  positive _ := by decide
  witnesses f := by
    change WitnessEquiv
      {w : Fin (output compact f).n → Bool // TripleBridge.accepts (targetKind false) (output compact f) w = true}
      (Solutions satProblem f × Fin 2)
    apply WitnessEquiv.trans ?_ ((WitnessEquiv.refl _).product WitnessEquiv.boolFin)
    cases h : bad f
    · rw [show output compact f = live compact f by simp [output,h]]
      refine {
        encode := fun t => (⟨decode compact f t.val,((live_accepts compact false f t.val).mp t.property).1⟩,
          tagOf compact f t.val)
        decode := fun s => ⟨build compact f s.1.val s.2,
          build_accepts _ _ _ _ s.1.property _ (by simp)⟩
        decode_encode := fun t => Subtype.ext (recover_word compact false f t.val t.property)
        encode_decode := fun s => Prod.ext
          (Subtype.ext (build_decode compact f s.1.val s.2)) (build_tag compact f s.1.val s.2) }
    · rw [show output compact f = failed by simp [output,h]]
      have hs (s : Solutions satProblem f × Bool) : False := bad_source f h s.1.val s.1.property
      have ht (t : {w : Fin failed.n → Bool // TripleBridge.accepts (targetKind false) failed w = true}) :
          False := bad_target false t.val t.property
      exact ⟨fun t => (ht t).elim,fun s => (hs s).elim,fun t => (ht t).elim,fun s => (hs s).elim⟩

def normalizedThree (compact : Bool) :
    ParsimoniousReduction NumericRoutes.threeSatProblem (sourceProblem .normalizedNae) :=
  TypedCNF.inclusion.trans (normalized compact)

def countedThree (compact : Bool) :
    UniformReduction NumericRoutes.threeSatProblem (sourceProblem .nae) :=
  TypedCNF.inclusion.toUniform.trans (counted compact)

end NPFormal.NaeWitnesses
