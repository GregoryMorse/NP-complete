import NPFormal.GuardedPrograms
import Init.Data.Vector.Lemmas
import Init.Data.Vector.OfFn
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MemoizedPrograms
open GadgetSubstitution FunctionalBlocks GuardedPrograms

def assignment {n : Nat} (v : Vector Bool n) : Fin n → Bool := fun i => v[i.val]

@[simp] theorem assignment_ofFn {n : Nat} (w : Fin n → Bool) : assignment (Vector.ofFn w)=w := by
  funext i
  simp [assignment]

theorem assignment_append {n h : Nat} (first : Vector Bool n) (second : Vector Bool h) :
    assignment (first++second)=(PrivateLayout.join n h Bool).encode (assignment first,assignment second) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [assignment,Vector.getElem_append,PrivateLayout.join]
  · simp [assignment,Vector.getElem_append,PrivateLayout.join]

/-- The result is data, so each prior block is evaluated once before its helpers. -/
def eval {n N : Nat} : Program n N → Vector Bool n → Vector Bool N
  | .nil _,source => source
  | .snoc prior cell,source =>
      let old := eval prior source
      old++Vector.ofFn (cell.values (assignment old))

theorem eval_correct {n N : Nat} (p : Program n N) (source : Vector Bool n) :
    assignment (eval p source)=Program.eval p (assignment source) := by
  induction p with
  | nil => rfl
  | snoc prior cell ih =>
    simp only [eval,assignment_append,assignment_ofFn,ih,Program.eval,extend]

def run {n N : Nat} (p : Program n N) (source : Fin n → Bool) : Vector Bool N :=
  eval p (Vector.ofFn source)

@[simp] theorem run_correct {n N : Nat} (p : Program n N) (source : Fin n → Bool) :
    assignment (run p source)=Program.eval p source := by simp [run,eval_correct]

/-- Reuse the inverse proof while running each gate once in the forward map. -/
def cachedWitnesses {n N : Nat} (s : Script n N) :
    WitnessEquiv {w : Fin n → Bool // GuardedPrograms.valid s w=true}
      (Solutions satProblem (GuardedPrograms.output s)) := by
  let base := GuardedPrograms.ordinaryWitnesses s
  let values := fun w => assignment (run (program s) w)
  have reads (w : {w : Fin n → Bool // GuardedPrograms.valid s w=true}) :
      values w.val=(base.encode w).val :=
    (run_correct _ w.val).trans (GuardedPrograms.encode_eval s w).symm
  let encode := fun (w : {w : Fin n → Bool // GuardedPrograms.valid s w=true}) =>
    (⟨values w.val,by rw [reads w]; exact (base.encode w).property⟩ :
      Solutions satProblem (GuardedPrograms.output s))
  have agrees (w : {w : Fin n → Bool // GuardedPrograms.valid s w=true}) :
      encode w=base.encode w := Subtype.ext (reads w)
  exact ⟨encode,base.decode,fun w => (congrArg base.decode (agrees w)).trans (base.decode_encode w),
    fun w => (agrees (base.decode w)).trans (base.encode_decode w)⟩

def valid {n N : Nat} (s : Script n N) (source : Fin n → Bool) : Bool :=
  evaluate .cnf (rows s) (assignment (run (program s) source))

theorem valid_correct {n N : Nat} (s : Script n N) (source : Fin n → Bool) :
    valid s source=GuardedPrograms.valid s source := by
  have functional : evaluate .cnf (Program.rows (program s)) (Program.eval (program s) source)=true := by
    rw [← Program.encode_eval]
    exact ((Program.witnesses (program s)).encode source).property
  rw [valid,run_correct,normalized,evaluate_append,functional]
  rfl

def sourceWitnesses {n N : Nat} (s : Script n N) :
    WitnessEquiv {w : Fin n → Bool // valid s w=true} {w : Fin n → Bool // GuardedPrograms.valid s w=true} :=
  (WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by rw [valid_correct];rfl)

def rawWitnesses {n N : Nat} (s : Script n N) :
    WitnessEquiv {w : Fin n → Bool // valid s w=true} {w : Fin N → Bool // evaluate .cnf (rows s) w=true} :=
  (sourceWitnesses s).trans (GuardedPrograms.rawWitnesses s)

def ordinaryWitnesses {n N : Nat} (s : Script n N) :
    WitnessEquiv {w : Fin n → Bool // valid s w=true} (Solutions satProblem (GuardedPrograms.output s)) :=
  (rawWitnesses s).trans (FiniteCNF.formulaWitnesses N (rows s))

theorem encode_correct {n N : Nat} (s : Script n N) (w : {w : Fin n → Bool // valid s w=true}) :
    assignment (run (program s) w.val)=((ordinaryWitnesses s).encode w).val :=
  (run_correct (program s) w.val).trans (GuardedPrograms.encode_eval s ((sourceWitnesses s).encode w)).symm

def strictWitnesses {n N : Nat} (s : Script n N) :
    WitnessEquiv (({w : Fin n → Bool // valid s w=true}) × Bool)
      (Solutions satProblem (FiniteCNF.formula (N+1) (CNFFreeBit.rows (rows s)))) :=
  taggedWitnesses (rows s) (rawWitnesses s)

def strictRun {n N : Nat} (s : Script n N) (w : Fin n → Bool) (tag : Bool) : Vector Bool (N+1) :=
  run (program s) w++Vector.ofFn (fun _ : Fin 1 => tag)

def appendTag {n : Nat} (values : Vector Bool n) (tag : Bool) : Vector Bool (n+1) :=
  values++Vector.ofFn (fun _ : Fin 1 => tag)

theorem appendTag_assignment {n : Nat} (values : Vector Bool n) (tag : Bool) :
    assignment (appendTag values tag)=Fin.lastCases tag (assignment values) := by
  rw [appendTag,assignment_append,assignment_ofFn]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [PrivateLayout.join,Fin.lastCases_last]
    rw [show Fin.last n=Fin.natAdd n (0 : Fin 1) by apply Fin.ext;simp]
    simp
  · simp only [PrivateLayout.join,Fin.lastCases_castSucc]
    rw [show j.castSucc=Fin.castAdd 1 j by apply Fin.ext;rfl]
    simp

theorem strict_encode_correct {n N : Nat} (s : Script n N) (w : {w : Fin n → Bool // valid s w=true}) (tag : Bool) :
    assignment (strictRun s w.val tag)=((strictWitnesses s).encode (w,tag)).val := by
  rw [strictRun,assignment_append,assignment_ofFn,run_correct]
  change (PrivateLayout.join N 1 Bool).encode (Program.eval (program s) w.val,fun _ => tag)=
    Fin.lastCases tag (((rawWitnesses s).encode w).val)
  have encoded : ((rawWitnesses s).encode w).val=Program.eval (program s) w.val :=
    GuardedPrograms.encode_eval s ((sourceWitnesses s).encode w)
  rw [encoded]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [PrivateLayout.join,Fin.lastCases_last]
    rw [show Fin.last N=Fin.natAdd N (0 : Fin 1) by apply Fin.ext;simp]
    simp
  · simp only [PrivateLayout.join,Fin.lastCases_castSucc]
    rw [show j.castSucc=Fin.castAdd 1 j by apply Fin.ext;rfl]
    simp

end NPFormal.MemoizedPrograms
