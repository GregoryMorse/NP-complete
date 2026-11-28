import NPFormal.FiniteCNF
import NPFormal.OrdinaryCNF
import NPFormal.ModelSuccessor
import Init.Data.BitVec.Bitblast
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

/- Next shared backend layer, outside the current production audit. -/
namespace NPFormal.Research.FunctionalGates
open GadgetSubstitution

inductive Op (n : Nat) where
  | falseValue
  | conj (a b : Signed (Fin n))
  | disj (a b : Signed (Fin n))
  | xor (a b : Signed (Fin n))

def Op.eval {n : Nat} (op : Op n) (w : Fin n → Bool) : Bool :=
  match op with
  | .falseValue => false
  | .conj a b => a.eval w && b.eval w
  | .disj a b => a.eval w || b.eval w
  | .xor a b => a.eval w != b.eval w

def lift {n : Nat} (l : Signed (Fin n)) : Signed (Fin (n+1)) := ⟨l.var.castSucc,l.positive⟩
def fresh (n : Nat) : Signed (Fin (n+1)) := ⟨Fin.last n,true⟩
def read {n : Nat} (w : Fin (n+1) → Bool) : Fin n → Bool := fun i => w i.castSucc

@[simp] theorem lift_eval {n : Nat} (l : Signed (Fin n)) (w : Fin (n+1) → Bool) :
    (lift l).eval w = l.eval (read w) := rfl
@[simp] theorem fresh_eval {n : Nat} (w : Fin (n+1) → Bool) :
    (fresh n).eval w = w (Fin.last n) := rfl

def rows {n : Nat} (op : Op n) : Formula (Fin (n+1)) :=
  let z := fresh n
  match op with
  | .falseValue => [[z.neg]]
  | .conj a b =>
    let x := lift a
    let y := lift b
    [[x.neg,y.neg,z],[x,z.neg],[y,z.neg]]
  | .disj a b =>
    let x := lift a
    let y := lift b
    [[x,y,z.neg],[x.neg,z],[y.neg,z]]
  | .xor a b =>
    let x := lift a
    let y := lift b
    [[x,y,z.neg],[x.neg,y.neg,z.neg],[x,y.neg,z],[x.neg,y,z]]

theorem semantics {n : Nat} (op : Op n) (w : Fin (n+1) → Bool) :
    evaluate .cnf (rows op) w = true ↔ w (Fin.last n) = op.eval (read w) := by
  cases op with
  | falseValue =>
    cases output : w (Fin.last n) <;> simp [rows,evaluate,rowTruth,Op.eval,output]
  | conj a b =>
    cases av : a.eval (read w) <;> cases bv : b.eval (read w) <;>
      cases output : w (Fin.last n) <;> simp [rows,evaluate,rowTruth,Op.eval,av,bv,output]
  | disj a b =>
    cases av : a.eval (read w) <;> cases bv : b.eval (read w) <;>
      cases output : w (Fin.last n) <;> simp [rows,evaluate,rowTruth,Op.eval,av,bv,output]
  | xor a b =>
    cases av : a.eval (read w) <;> cases bv : b.eval (read w) <;>
      cases output : w (Fin.last n) <;> simp [rows,evaluate,rowTruth,Op.eval,av,bv,output]

def extend {n : Nat} (op : Op n) (w : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.lastCases (n:=n) (motive:=fun _ => Bool) (op.eval w) w

theorem read_extend {n : Nat} (op : Op n) (w : Fin n → Bool) : read (extend op w) = w := by
  funext i
  exact Fin.lastCases_castSucc (n:=n) (motive:=fun _ => Bool) (last:=op.eval w) (cast:=w) i

theorem last_extend {n : Nat} (op : Op n) (w : Fin n → Bool) :
    extend op w (Fin.last n) = op.eval w :=
  Fin.lastCases_last (n:=n) (motive:=fun _ => Bool) (last:=op.eval w) (cast:=w)

theorem extend_valid {n : Nat} (op : Op n) (w : Fin n → Bool) :
    evaluate .cnf (rows op) (extend op w) = true := by
  apply (semantics op _).mpr
  rw [read_extend,last_extend]

theorem restore {n : Nat} (op : Op n) (w : Fin (n+1) → Bool)
    (valid : evaluate .cnf (rows op) w = true) : extend op (read w) = w := by
  have determined := (semantics op w).mp valid
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (last_extend op (read w)).trans determined.symm
  · exact Fin.lastCases_castSucc (n:=n) (motive:=fun _ => Bool) (last:=op.eval (read w)) (cast:=read w) j

def witnesses {n : Nat} (op : Op n) :
    WitnessEquiv (Fin n → Bool) {w : Fin (n+1) → Bool // evaluate .cnf (rows op) w = true} where
  encode w := ⟨extend op w,extend_valid op w⟩
  decode w := read w.val
  decode_encode w := read_extend op w
  encode_decode w := Subtype.ext (restore op w.val w.property)

def output {n : Nat} (op : Op n) : CNF := FiniteCNF.formula (n+1) (rows op)
def ordinaryWitnesses {n : Nat} (op : Op n) :
    WitnessEquiv (Fin n → Bool) (Solutions satProblem (output op)) :=
  (witnesses op).trans (FiniteCNF.formulaWitnesses (n+1) (rows op))

def clauses {n : Nat} : Op n → Nat
  | .falseValue => 1
  | .xor _ _ => 4
  | _ => 3
def occurrences {n : Nat} : Op n → Nat
  | .falseValue => 1
  | .xor _ _ => 12
  | _ => 7

theorem row_parameters {n : Nat} (op : Op n) :
    (rows op).length = clauses op ∧ ((rows op).map List.length).sum = occurrences op ∧
      (∀ row ∈ rows op, row.length≤3) := by
  cases op <;> simp [rows,clauses,occurrences]

theorem output_parameters {n : Nat} (op : Op n) :
    (output op).n = n+1 ∧ (output op).clauses.length = clauses op ∧
      ((output op).clauses.map List.length).sum = occurrences op := by
  have mapped := FiniteCNF.formula_parameters (n+1) (rows op)
  have cost := row_parameters op
  exact ⟨mapped.1,mapped.2.1.trans cost.1,mapped.2.2.trans cost.2.1⟩

theorem count_eq {n : Nat} (op : Op n) :
    EncodingBounds.modelCount (output op).n (PalomarBridge.formula (output op)) = 2^n := by
  classical
  letI : BEq (Solutions satProblem (output op)) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions satProblem (output op)) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have equal := witness_count_eq (ordinaryWitnesses op) (CanonicalColumns.columns n)
    (OrdinaryCNF.enumeration (output op))
  simpa only [CanonicalColumns.columns_length,OrdinaryCNF.enumeration_length] using equal.symm

def liftOld {n : Nat} (old : Formula (Fin n)) : Formula (Fin (n+1)) :=
  substitute (fun i => ⟨i.castSucc,true⟩) old

theorem liftOld_eval {n : Nat} (old : Formula (Fin n)) (w : Fin (n+1) → Bool) :
    evaluate .cnf (liftOld old) w = evaluate .cnf old (read w) := by
  rw [liftOld,evaluate_substitute]
  rfl

def stepRows {n : Nat} (old : Formula (Fin n)) (op : Op n) : Formula (Fin (n+1)) :=
  liftOld old ++ rows op

theorem step_valid_iff {n : Nat} (old : Formula (Fin n)) (op : Op n) (w : Fin (n+1) → Bool) :
    evaluate .cnf (stepRows old op) w = true ↔
      evaluate .cnf old (read w) = true ∧ evaluate .cnf (rows op) w = true := by
  rw [stepRows,ModelSuccessor.evaluate_append,liftOld_eval]
  simp only [Bool.and_eq_true]

def stepWitnesses {n : Nat} (old : Formula (Fin n)) (op : Op n) :
    WitnessEquiv {w : Fin n → Bool // evaluate .cnf old w = true}
      {w : Fin (n+1) → Bool // evaluate .cnf (stepRows old op) w = true} where
  encode w := ⟨extend op w.val,by
    apply (step_valid_iff old op _).mpr
    exact ⟨Eq.mpr (congrArg (fun a => evaluate .cnf old a = true) (read_extend op w.val)) w.property,
      extend_valid op w.val⟩⟩
  decode w := ⟨read w.val,((step_valid_iff old op w.val).mp w.property).1⟩
  decode_encode w := Subtype.ext (read_extend op w.val)
  encode_decode w := Subtype.ext (restore op w.val ((step_valid_iff old op w.val).mp w.property).2)

theorem step_parameters {n : Nat} (old : Formula (Fin n)) (op : Op n) :
    (stepRows old op).length = old.length + clauses op ∧
      ((stepRows old op).map List.length).sum = (old.map List.length).sum + occurrences op := by
  have oldM : (liftOld old).length=old.length := by simp [liftOld,substitute]
  have oldL : ((liftOld old).map List.length).sum=(old.map List.length).sum := by
    simp [liftOld,substitute,List.map_map,Function.comp_def]
  have current := row_parameters op
  constructor
  · simp only [stepRows,List.length_append,oldM,current.1]
  · simp only [stepRows,List.map_append,List.sum_append,oldL,current.2.1]

inductive Program (n : Nat) : Nat → Type where
  | nil : Program n 0
  | snoc {k : Nat} (initial : Program n k) (op : Op (n+k)) : Program n (k+1)

def programRows {n k : Nat} (p : Program n k) : Formula (Fin (n+k)) :=
  match p with
  | .nil => []
  | .snoc initial op => stepRows (programRows initial) op

def programEval {n k : Nat} (p : Program n k) (w : Fin n → Bool) : Fin (n+k) → Bool :=
  match p with
  | .nil => w
  | .snoc initial op => extend op (programEval initial w)

def programWitnesses {n k : Nat} (p : Program n k) :
    WitnessEquiv (Fin n → Bool) {w : Fin (n+k) → Bool // evaluate .cnf (programRows p) w = true} :=
  match p with
  | .nil => {
    encode := fun w => ⟨w,rfl⟩
    decode := Subtype.val
    decode_encode := fun _ => rfl
    encode_decode := fun _ => rfl }
  | .snoc initial op => (programWitnesses initial).trans (stepWitnesses (programRows initial) op)

theorem program_encode_eval {n k : Nat} (p : Program n k) (w : Fin n → Bool) :
    ((programWitnesses p).encode w).val = programEval p w := by
  induction p with
  | nil => rfl
  | snoc initial op ih =>
    change extend op (((programWitnesses initial).encode w).val) = extend op (programEval initial w)
    rw [ih]

def programOutput {n k : Nat} (p : Program n k) : CNF :=
  FiniteCNF.formula (n+k) (programRows p)
def programOrdinaryWitnesses {n k : Nat} (p : Program n k) :
    WitnessEquiv (Fin n → Bool) (Solutions satProblem (programOutput p)) :=
  (programWitnesses p).trans (FiniteCNF.formulaWitnesses (n+k) (programRows p))

def programClauses {n k : Nat} (p : Program n k) : Nat :=
  match p with
  | .nil => 0
  | .snoc initial op => programClauses initial + clauses op
def programOccurrences {n k : Nat} (p : Program n k) : Nat :=
  match p with
  | .nil => 0
  | .snoc initial op => programOccurrences initial + occurrences op

theorem program_row_parameters {n k : Nat} (p : Program n k) :
    (programRows p).length = programClauses p ∧
      ((programRows p).map List.length).sum = programOccurrences p := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | snoc initial op ih =>
    have current := step_parameters (programRows initial) op
    change (stepRows (programRows initial) op).length = programClauses initial + clauses op ∧
      ((stepRows (programRows initial) op).map List.length).sum = programOccurrences initial + occurrences op
    rw [current.1,current.2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem program_parameters {n k : Nat} (p : Program n k) :
    (programOutput p).n = n+k ∧ (programOutput p).clauses.length = programClauses p ∧
      ((programOutput p).clauses.map List.length).sum = programOccurrences p := by
  have mapped := FiniteCNF.formula_parameters (n+k) (programRows p)
  have current := program_row_parameters p
  exact ⟨mapped.1,mapped.2.1.trans current.1,mapped.2.2.trans current.2⟩

theorem program_count {n k : Nat} (p : Program n k) :
    EncodingBounds.modelCount (programOutput p).n (PalomarBridge.formula (programOutput p)) = 2^n := by
  classical
  letI : BEq (Solutions satProblem (programOutput p)) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions satProblem (programOutput p)) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have equal := witness_count_eq (programOrdinaryWitnesses p) (CanonicalColumns.columns n)
    (OrdinaryCNF.enumeration (programOutput p))
  simpa only [CanonicalColumns.columns_length,OrdinaryCNF.enumeration_length] using equal.symm

def appendWitnesses {n : Nat} (left right : Formula (Fin n)) :
    WitnessEquiv {w : {a : Fin n → Bool // evaluate .cnf left a = true} // evaluate .cnf right w.val = true}
      {w : Fin n → Bool // evaluate .cnf (left++right) w = true} where
  encode w := ⟨w.val.val,by
    rw [ModelSuccessor.evaluate_append]
    simpa only [Bool.and_eq_true] using And.intro w.val.property w.property⟩
  decode w := by
    have both : evaluate .cnf left w.val = true ∧ evaluate .cnf right w.val = true := by
      have accepted := w.property
      rw [ModelSuccessor.evaluate_append] at accepted
      simpa only [Bool.and_eq_true] using accepted
    exact ⟨⟨w.val,both.1⟩,both.2⟩
  decode_encode _ := Subtype.ext (Subtype.ext rfl)
  encode_decode _ := Subtype.ext rfl

def assertedOutput {n k : Nat} (p : Program n k) (assertions : Formula (Fin (n+k))) : CNF :=
  FiniteCNF.formula (n+k) (programRows p ++ assertions)

def assertedWitnesses {n k : Nat} (p : Program n k) (assertions : Formula (Fin (n+k)))
    (P : (Fin n → Bool) → Prop)
    (correct : ∀ w, P w ↔ evaluate .cnf assertions (programEval p w) = true) :
    WitnessEquiv {w : Fin n → Bool // P w} (Solutions satProblem (assertedOutput p assertions)) :=
  ((programWitnesses p).restrict P (fun w => evaluate .cnf assertions w.val = true) (fun w => by
    rw [program_encode_eval]
    exact correct w)).trans
      ((appendWitnesses (programRows p) assertions).trans
        (FiniteCNF.formulaWitnesses (n+k) (programRows p++assertions)))

theorem asserted_parameters {n k : Nat} (p : Program n k) (assertions : Formula (Fin (n+k))) :
    (assertedOutput p assertions).n = n+k ∧
      (assertedOutput p assertions).clauses.length = programClauses p + assertions.length ∧
      ((assertedOutput p assertions).clauses.map List.length).sum =
        programOccurrences p + (assertions.map List.length).sum := by
  have mapped := FiniteCNF.formula_parameters (n+k) (programRows p++assertions)
  have current := program_row_parameters p
  simp only [List.length_append,List.map_append,List.sum_append,current.1,current.2] at mapped
  exact mapped

/- The five gates are in the exact order used by CircuitCNF.add_words.
   Every intermediate output, including a discarded final carry, is constrained. -/
def fullAdder {n : Nat} (a b c : Signed (Fin n)) : Program n 5 :=
  let p1 : Program n 1 := .snoc .nil (.xor a b)
  let p2 : Program n 2 := .snoc p1 (.xor (fresh n) (lift c))
  let p3 : Program n 3 := .snoc p2 (.conj (lift (lift a)) (lift (lift b)))
  let p4 : Program n 4 := .snoc p3 (.conj (lift (lift (fresh n))) (lift (lift (lift c))))
  .snoc p4 (.disj (lift (fresh (n+2))) (fresh (n+3)))

def sumPort (n : Nat) : Signed (Fin (n+5)) := lift (lift (lift (fresh (n+1))))
def carryPort (n : Nat) : Signed (Fin (n+5)) := fresh (n+4)

theorem fullAdder_sum {n : Nat} (a b c : Signed (Fin n)) (w : Fin n → Bool) :
    (sumPort n).eval (programEval (fullAdder a b c) w) = ((a.eval w != b.eval w) != c.eval w) := by
  simp [sumPort,fullAdder,programEval,Op.eval,read_extend,last_extend]

theorem fullAdder_carry {n : Nat} (a b c : Signed (Fin n)) (w : Fin n → Bool) :
    (carryPort n).eval (programEval (fullAdder a b c) w) =
      ((a.eval w && b.eval w) || ((a.eval w != b.eval w) && c.eval w)) := by
  simp [carryPort,fullAdder,programEval,Op.eval,read_extend,last_extend]

theorem fullAdder_bit_identity {n : Nat} (a b c : Signed (Fin n)) (w : Fin n → Bool) :
    ((sumPort n).eval (programEval (fullAdder a b c) w)).toNat +
        2*((carryPort n).eval (programEval (fullAdder a b c) w)).toNat =
      (a.eval w).toNat+(b.eval w).toNat+(c.eval w).toNat := by
  rw [fullAdder_sum,fullAdder_carry]
  cases a.eval w <;> cases b.eval w <;> cases c.eval w <;> decide

theorem fullAdder_adcb {n : Nat} (a b c : Signed (Fin n)) (w : Fin n → Bool) :
    ((carryPort n).eval (programEval (fullAdder a b c) w),
      (sumPort n).eval (programEval (fullAdder a b c) w)) =
      BitVec.adcb (a.eval w) (b.eval w) (c.eval w) := by
  rw [fullAdder_sum,fullAdder_carry]
  cases a.eval w <;> cases b.eval w <;> cases c.eval w <;> decide

theorem fullAdder_parameters {n : Nat} (a b c : Signed (Fin n)) :
    (programOutput (fullAdder a b c)).n = n+5 ∧
      (programOutput (fullAdder a b c)).clauses.length = 17 ∧
      ((programOutput (fullAdder a b c)).clauses.map List.length).sum = 45 := by
  simpa [fullAdder,programClauses,programOccurrences,clauses,occurrences] using
    program_parameters (fullAdder a b c)

theorem fullAdder_count {n : Nat} (a b c : Signed (Fin n)) :
    EncodingBounds.modelCount (programOutput (fullAdder a b c)).n
      (PalomarBridge.formula (programOutput (fullAdder a b c))) = 2^n :=
  program_count (fullAdder a b c)

/- Word semantics reuse the pinned core library. This is the functional
   ripple recurrence; refinement of a concrete multi-cell CNF log is separate. -/
def bitStep (a b c : Bool) : Bool × Bool :=
  ((a && b) || ((a != b) && c),(a != b) != c)

theorem bitStep_adcb (a b c : Bool) : bitStep a b c = BitVec.adcb a b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem fullAdder_bitStep {n : Nat} (a b c : Signed (Fin n)) (w : Fin n → Bool) :
    ((carryPort n).eval (programEval (fullAdder a b c) w),
      (sumPort n).eval (programEval (fullAdder a b c) w)) = bitStep (a.eval w) (b.eval w) (c.eval w) :=
  (fullAdder_adcb a b c w).trans (bitStep_adcb (a.eval w) (b.eval w) (c.eval w)).symm

def ripple {width : Nat} (a b : BitVec width) (c : Bool) : Bool × BitVec width :=
  BitVec.iunfoldr (fun i carry => bitStep (a.getLsbD i.val) (b.getLsbD i.val) carry) c

theorem ripple_adc {width : Nat} (a b : BitVec width) (c : Bool) :
    ripple a b c = BitVec.adc a b c := by
  simp only [ripple,bitStep_adcb,BitVec.adc]

theorem ripple_spec {width : Nat} (a b : BitVec width) (c : Bool) :
    ripple a b c = (BitVec.carry width a b c,a+b+BitVec.setWidth width (BitVec.ofBool c)) :=
  (ripple_adc a b c).trans (BitVec.adc_spec a b c)

theorem ripple_mod {width : Nat} (a b : BitVec width) (c : Bool) :
    (ripple a b c).snd.toNat = (a.toNat+b.toNat+c.toNat) % 2^width := by
  rw [ripple_spec]
  simp only [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofBool,Nat.mod_add_mod,Nat.add_mod_mod]

theorem ripple_no_overflow {width : Nat} (a b : BitVec width)
    (bound : a.toNat+b.toNat < 2^width) :
    (ripple a b false).fst = false ∧ (ripple a b false).snd.toNat = a.toNat+b.toNat := by
  constructor
  · rw [ripple_spec,BitVec.carry_width]
    simp only [Bool.toNat_false,Nat.add_zero,decide_eq_false_iff_not]
    omega
  · rw [ripple_mod]
    simpa only [Bool.toNat_false,Nat.add_zero] using Nat.mod_eq_of_lt bound

theorem ripple_total {width : Nat} (a b : BitVec width) (c : Bool) :
    (ripple a b c).snd.toNat + (ripple a b c).fst.toNat * 2^width =
      a.toNat+b.toNat+c.toNat := by
  rw [ripple_mod,ripple_spec,BitVec.carry_width]
  have aBound := a.isLt
  have bBound := b.isLt
  have cBound : c.toNat ≤ 1 := by cases c <;> decide
  have totalBound : a.toNat+b.toNat+c.toNat < 2*(2^width) := by omega
  by_cases small : a.toNat+b.toNat+c.toNat < 2^width
  · have noCarry : ¬ (a.toNat+b.toNat+c.toNat ≥ 2^width) := by omega
    simp only [noCarry,decide_false,Bool.toNat_false,Nat.zero_mul,Nat.add_zero]
    exact Nat.mod_eq_of_lt small
  · have big : a.toNat+b.toNat+c.toNat ≥ 2^width := by omega
    simp only [big,decide_true,Bool.toNat_true,Nat.one_mul]
    rw [Nat.mod_eq_sub_mod big,Nat.mod_eq_of_lt (show a.toNat+b.toNat+c.toNat-2^width < 2^width by omega)]
    omega

end NPFormal.Research.FunctionalGates
