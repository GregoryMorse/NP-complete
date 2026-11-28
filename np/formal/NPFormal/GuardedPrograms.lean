import NPFormal.FunctionalBlocks
import NPFormal.ClauseCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GuardedPrograms
open GadgetSubstitution FunctionalBlocks

/-- Preserve the actual interleaving of emitted assertions and total blocks. -/
inductive Script : Nat → Nat → Type where
  | pure {n N : Nat} (program : Program n N) : Script n N
  | block {n N h : Nat} (prior : Script n N) (cell : Block N h) : Script n (N+h)
  | constrain {n N : Nat} (prior : Script n N) (assertions : Formula (Fin N)) : Script n N

def program {n N : Nat} : Script n N → Program n N
  | .pure p => p
  | .block prior cell => .snoc (program prior) cell
  | .constrain prior _ => program prior

theorem source_le_target {n N : Nat} (s : Script n N) : n≤N := by
  induction s with
  | pure p => exact Program.source_le_target p
  | block prior cell ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  | constrain prior assertions ih => exact ih

/-- Construct the retained coordinate directly; the script is used only in its erased bound proof. -/
def liftLiteral {n N : Nat} (s : Script n N) (l : Signed (Fin n)) : Signed (Fin N) :=
  ⟨⟨l.var.val,Nat.lt_of_lt_of_le l.var.isLt (source_le_target s)⟩,l.positive⟩

theorem liftLiteral_program {n N : Nat} (s : Script n N) (l : Signed (Fin n)) :
    liftLiteral s l=Program.liftLiteral (program s) l := rfl

@[simp] theorem liftLiteral_eval {n N : Nat} (s : Script n N) (l : Signed (Fin n)) (w : Fin n → Bool) :
    (liftLiteral s l).eval (Program.eval (program s) w)=l.eval w :=
  Program.liftLiteral_eval (program s) l w

def rows {n N : Nat} : Script n N → Formula (Fin N)
  | .pure p => Program.rows p
  | .block prior cell => frame cell (rows prior)
  | .constrain prior assertions => rows prior++assertions

def guards {n N : Nat} : Script n N → Formula (Fin N)
  | .pure _ => []
  | .block (N:=N) (h:=h) prior _ => substitute (lift N h) (guards prior)
  | .constrain prior assertions => guards prior++assertions

def prepend {n m N : Nat} (first : Program n m) : Script m N → Script n N
  | .pure p => .pure (Program.concat first p)
  | .block prior cell => .block (prepend first prior) cell
  | .constrain prior assertions => .constrain (prepend first prior) assertions

theorem prepend_program {n m N : Nat} (first : Program n m) (s : Script m N) :
    program (prepend first s)=Program.concat first (program s) := by
  induction s with
  | pure p => rfl
  | block prior cell ih => simp [prepend,program,Program.concat,ih]
  | constrain prior assertions ih => exact ih

theorem prepend_guards {n m N : Nat} (first : Program n m) (s : Script m N) :
    guards (prepend first s)=guards s := by
  induction s with
  | pure p => rfl
  | block prior cell ih => simp [prepend,guards,ih]
  | constrain prior assertions ih => simp [prepend,guards,ih]

theorem evaluate_append {V : Type} (first second : Formula V) (w : V → Bool) :
    evaluate .cnf (first++second) w = (evaluate .cnf first w && evaluate .cnf second w) := by
  simp only [evaluate,List.all_append]

theorem evaluate_lift {n h : Nat} (old : Formula (Fin n)) (w : Fin (n+h) → Bool) :
    evaluate .cnf (substitute (lift n h) old) w=evaluate .cnf old (read w) := by
  rw [evaluate_substitute]
  rfl

theorem normalized {n N : Nat} (s : Script n N) (w : Fin N → Bool) :
    evaluate .cnf (rows s) w = evaluate .cnf (Program.rows (program s)++guards s) w := by
  induction s with
  | pure p => simp [rows,program,guards,evaluate_append,evaluate]
  | block prior cell ih =>
    simp only [rows,frame,evaluate_append,evaluate_lift,program,Program.rows,guards]
    rw [ih]
    simp only [evaluate_append,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
  | constrain prior assertions ih =>
    simp only [rows,evaluate_append,program,guards]
    rw [ih]
    simp only [evaluate_append,Bool.and_assoc]

def rawWitnesses {n N : Nat} (s : Script n N) :
    WitnessEquiv {w : Fin n → Bool // evaluate .cnf (guards s) (Program.eval (program s) w)=true}
      {w : Fin N → Bool // evaluate .cnf (rows s) w=true} :=
  (Program.assertedWitnesses (program s) (guards s)).trans {
    encode w := ⟨w.val,by rw [normalized];exact w.property⟩
    decode w := ⟨w.val,by rw [← normalized];exact w.property⟩
    decode_encode _ := rfl
    encode_decode _ := rfl }

def output {n N : Nat} (s : Script n N) : CNF := FiniteCNF.formula N (rows s)

def ordinaryWitnesses {n N : Nat} (s : Script n N) :
    WitnessEquiv {w : Fin n → Bool // evaluate .cnf (guards s) (Program.eval (program s) w)=true}
      (Solutions satProblem (output s)) :=
  (rawWitnesses s).trans (FiniteCNF.formulaWitnesses N (rows s))

theorem encode_eval {n N : Nat} (s : Script n N)
    (w : {w : Fin n → Bool // evaluate .cnf (guards s) (Program.eval (program s) w)=true}) :
    ((rawWitnesses s).encode w).val=Program.eval (program s) w.val :=
  Program.encode_eval (program s) w.val

theorem count_eq {n N : Nat} (s : Script n N) :
    EncodingBounds.modelCount N (PalomarBridge.formula (output s)) =
      ((CanonicalColumns.columns n).values.filter
        (fun w => evaluate .cnf (guards s) (Program.eval (program s) w))).length := by
  have counted := OrdinaryCNF.count_of_equiv _ (ordinaryWitnesses s)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n)
      (fun w => evaluate .cnf (guards s) (Program.eval (program s) w)))
  simpa only [FiniteModels.filterEnumeration_length,output,FiniteCNF.formula] using counted

theorem parameters {n N : Nat} (s : Script n N) :
    (rows s).length=Program.clauseCost (program s)+(guards s).length ∧
    ((rows s).map List.length).sum=Program.occurrenceCost (program s)+((guards s).map List.length).sum := by
  induction s with
  | pure p => simpa [rows,program,guards] using Program.parameters p
  | @block N h prior cell ih =>
    have framed := FunctionalBlocks.parameters cell (rows prior)
    have sizes := substitution_sizes (lift N h) (guards prior)
    simp only [rows,program,guards,Program.clauseCost,Program.occurrenceCost,
      sizes.1,sizes.2] at framed ⊢
    omega
  | constrain prior assertions ih =>
    simp [rows,program,guards,List.map_append,List.sum_append,ih.1,ih.2,Nat.add_assoc]

theorem prepend_parameters {n m N : Nat} (first : Program n m) (s : Script m N) :
    (rows (prepend first s)).length=Program.clauseCost first+(rows s).length ∧
    ((rows (prepend first s)).map List.length).sum=
      Program.occurrenceCost first+((rows s).map List.length).sum := by
  have combined := parameters (prepend first s)
  have suffix := parameters s
  simp only [prepend_program,prepend_guards,(Program.concat_cost _ _).1,(Program.concat_cost _ _).2] at combined
  omega

def Bounded {n N : Nat} : Script n N → Nat → Prop
  | .pure p,k => Program.Bounded p k
  | .block prior cell,k => Bounded prior k ∧ ∀ row ∈ cell.rows,row.length≤k
  | .constrain prior assertions,k => Bounded prior k ∧ ∀ row ∈ assertions,row.length≤k

theorem prepend_bounded {n m N : Nat} (first : Program n m) (s : Script m N) (k : Nat)
    (hp : Program.Bounded first k) (hs : Bounded s k) : Bounded (prepend first s) k := by
  induction s with
  | pure p => exact Program.concat_bounded first p k hp hs
  | block prior cell ih => exact ⟨ih hs.1,hs.2⟩
  | constrain prior assertions ih => exact ⟨ih hs.1,hs.2⟩

theorem width {n N : Nat} (s : Script n N) (k : Nat) (bounded : Bounded s k) :
    ∀ row ∈ rows s,row.length≤k := by
  induction s with
  | pure p => exact Program.width p k bounded
  | block prior cell ih => exact FunctionalBlocks.width cell (rows prior) k (ih bounded.1) bounded.2
  | constrain prior assertions ih =>
    intro row member
    rcases List.mem_append.mp member with old | fresh
    · exact ih bounded.1 row old
    · exact bounded.2 row fresh

def valid {n N : Nat} (s : Script n N) (w : Fin n → Bool) : Bool :=
  evaluate .cnf (guards s) (Program.eval (program s) w)

theorem prepend_valid {n m N : Nat} (first : Program n m) (s : Script m N) (w : Fin n → Bool) :
    valid (prepend first s) w=valid s (Program.eval first w) := by
  simp [valid,prepend_guards,prepend_program,Program.concat_eval]

def sourceAssertions {n N : Nat} (p : Program n N) (source : Formula (Fin n)) : Script n N :=
  .constrain (.pure p) (substitute (fun i => Program.liftLiteral p ⟨i,true⟩) source)

theorem sourceAssertions_valid {n N : Nat} (p : Program n N) (source : Formula (Fin n))
    (w : Fin n → Bool) : valid (sourceAssertions p source) w=evaluate .cnf source w := by
  change evaluate .cnf (substitute (fun i => Program.liftLiteral p ⟨i,true⟩) source) (Program.eval p w)=_
  rw [evaluate_substitute]
  apply congrArg (evaluate .cnf source)
  funext i
  exact Program.liftLiteral_eval p ⟨i,true⟩ w

@[simp] theorem block_valid {n N h : Nat} (s : Script n N) (cell : Block N h) (w : Fin n → Bool) :
    valid (.block s cell) w=valid s w := by
  simp [valid,guards,program,Program.eval,evaluate_lift,read_extend]

@[simp] theorem constrain_valid {n N : Nat} (s : Script n N) (assertions : Formula (Fin N))
    (w : Fin n → Bool) : valid (.constrain s assertions) w=
      (valid s w && evaluate .cnf assertions (Program.eval (program s) w)) := by
  simp [valid,guards,program,evaluate_append]

def sourceConstraints {n N : Nat} (s : Script n N) (source : Formula (Fin n)) : Script n N :=
  .constrain s (substitute (fun i => Program.liftLiteral (program s) ⟨i,true⟩) source)

theorem sourceConstraints_valid {n N : Nat} (s : Script n N) (source : Formula (Fin n))
    (w : Fin n → Bool) : valid (sourceConstraints s source) w=(valid s w && evaluate .cnf source w) := by
  rw [sourceConstraints,constrain_valid,evaluate_substitute]
  have same : pullback (fun i => Program.liftLiteral (program s) ⟨i,true⟩) (Program.eval (program s) w)=w := by
    funext i
    exact Program.liftLiteral_eval (program s) ⟨i,true⟩ w
  rw [same]

/-- Append total computation without dropping earlier assertions. -/
def appendProgram {n m N : Nat} (first : Script n m) : Program m N → Script n N
  | .nil _ => first
  | .snoc prior cell => .block (appendProgram first prior) cell

theorem appendProgram_program {n m N : Nat} (first : Script n m) (second : Program m N) :
    program (appendProgram first second)=Program.concat (program first) second := by
  induction second with
  | nil => rfl
  | snoc prior cell ih => simp [appendProgram,program,Program.concat,ih]

theorem appendProgram_rows {n m N : Nat} (first : Script n m) (second : Program m N) :
    rows (appendProgram first second)=Program.framedRows second (rows first) := by
  induction second with
  | nil => rfl
  | snoc prior cell ih => simp [appendProgram,rows,Program.framedRows,ih]

theorem frame_lengths {n h : Nat} (cell : Block n h) (old : Formula (Fin n)) :
    (frame cell old).map List.length=old.map List.length++cell.rows.map List.length := by
  simp [frame,substitute,List.map_append,List.map_map,Function.comp_def]

theorem framed_lengths {n N : Nat} (p : Program n N) (old : Formula (Fin n)) :
    (Program.framedRows p old).map List.length=old.map List.length++(Program.rows p).map List.length := by
  induction p with
  | nil => simp [Program.framedRows,Program.rows]
  | snoc prior cell ih => simp [Program.framedRows,Program.rows,frame_lengths,ih,List.append_assoc]

theorem appendProgram_valid {n m N : Nat} (first : Script n m) (second : Program m N)
    (w : Fin n → Bool) : valid (appendProgram first second) w=valid first w := by
  induction second with
  | nil => rfl
  | snoc prior cell ih => simpa [appendProgram] using ih

theorem appendProgram_parameters {n m N : Nat} (first : Script n m) (second : Program m N) :
    (rows (appendProgram first second)).length=(rows first).length+Program.clauseCost second ∧
    ((rows (appendProgram first second)).map List.length).sum=
      ((rows first).map List.length).sum+Program.occurrenceCost second := by
  rw [appendProgram_rows]
  exact Program.framed_parameters second (rows first)

theorem appendProgram_bounded {n m N : Nat} (first : Script n m) (second : Program m N) (k : Nat)
    (hf : Bounded first k) (hs : Program.Bounded second k) : Bounded (appendProgram first second) k := by
  induction second with
  | nil => exact hf
  | snoc prior cell ih => exact ⟨ih hs.1,hs.2⟩

/-- Sequence two guarded programs in their actual emitted order. -/
def concat {n m N : Nat} (first : Script n m) : Script m N → Script n N
  | .pure p => appendProgram first p
  | .block prior cell => .block (concat first prior) cell
  | .constrain prior assertions => .constrain (concat first prior) assertions

theorem concat_program {n m N : Nat} (first : Script n m) (second : Script m N) :
    program (concat first second)=Program.concat (program first) (program second) := by
  induction second with
  | pure p => exact appendProgram_program first p
  | block prior cell ih => simp [concat,program,Program.concat,ih]
  | constrain prior assertions ih => exact ih

theorem concat_valid {n m N : Nat} (first : Script n m) (second : Script m N) (w : Fin n → Bool) :
    valid (concat first second) w=
      (valid first w && valid second (Program.eval (program first) w)) := by
  induction second with
  | pure p =>
    change valid (appendProgram first p) w=(valid first w && true)
    rw [appendProgram_valid,Bool.and_true]
  | block prior cell ih => simpa [concat] using ih
  | constrain prior assertions ih =>
    simp only [concat,constrain_valid,ih,concat_program,Program.concat_eval,program]
    simp [Bool.and_assoc]

theorem concat_parameters {n m N : Nat} (first : Script n m) (second : Script m N) :
    (rows (concat first second)).length=(rows first).length+(rows second).length ∧
    ((rows (concat first second)).map List.length).sum=
      ((rows first).map List.length).sum+((rows second).map List.length).sum := by
  induction second with
  | pure p =>
    have combined := appendProgram_parameters first p
    have sizes := Program.parameters p
    simpa only [concat,rows,sizes.1,sizes.2] using combined
  | block prior cell ih =>
    have combined := FunctionalBlocks.parameters cell (rows (concat first prior))
    have suffix := FunctionalBlocks.parameters cell (rows prior)
    simp only [concat,rows] at combined suffix ⊢
    omega
  | constrain prior assertions ih =>
    simp [concat,rows,List.map_append,List.sum_append,ih.1,ih.2,Nat.add_assoc]

theorem concat_lengths {n m N : Nat} (first : Script n m) (second : Script m N) :
    (rows (concat first second)).map List.length=(rows first).map List.length++(rows second).map List.length := by
  induction second with
  | pure p => simp [concat,appendProgram_rows,framed_lengths,rows]
  | block prior cell ih => simp [concat,rows,frame_lengths,ih,List.append_assoc]
  | constrain prior assertions ih => simp [concat,rows,List.map_append,ih,List.append_assoc]

theorem concat_width {n m N : Nat} (first : Script n m) (second : Script m N) :
    ClauseCosts.width (rows (concat first second))=
      Nat.max (ClauseCosts.width (rows first)) (ClauseCosts.width (rows second)) := by
  unfold ClauseCosts.width
  rw [concat_lengths,List.foldr_append]
  exact ClauseCosts.foldr_max _ _

theorem concat_bounded {n m N : Nat} (first : Script n m) (second : Script m N) (k : Nat)
    (hf : Bounded first k) (hs : Bounded second k) : Bounded (concat first second) k := by
  induction second with
  | pure p => exact appendProgram_bounded first p k hf hs
  | block prior cell ih => exact ⟨ih hs.1,hs.2⟩
  | constrain prior assertions ih => exact ⟨ih hs.1,hs.2⟩

def strictWitnesses {n N : Nat} (s : Script n N) :
    WitnessEquiv (({w : Fin n → Bool // valid s w=true}) × Bool)
      (Solutions satProblem (FiniteCNF.formula (N+1) (CNFFreeBit.rows (rows s)))) :=
  taggedWitnesses (rows s) (rawWitnesses s)

theorem strict_count_eq {n N : Nat} (s : Script n N) :
    EncodingBounds.modelCount (N+1) (PalomarBridge.formula
      (FiniteCNF.formula (N+1) (CNFFreeBit.rows (rows s)))) =
      ((CanonicalColumns.columns n).values.filter (valid s)).length*2 := by
  have counted := tagged_count (rows s) (rawWitnesses s)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (valid s))
  exact counted.trans (congrArg (fun v : Nat => v*2)
    (FiniteModels.filterEnumeration_length (CanonicalColumns.columns n) (valid s)))

end NPFormal.GuardedPrograms
