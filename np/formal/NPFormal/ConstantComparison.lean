import NPFormal.GuardedPrograms
import NPFormal.BooleanCells
import NPFormal.WordCircuits
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ConstantComparison
open GadgetSubstitution FunctionalBlocks GuardedPrograms

/-- Bits are supplied from most significant to least significant. -/
abbrev Inputs (n : Nat) := List (Signed (Fin n) × Bool)

structure Result (n : Nat) where
  dimension : Nat
  script : Script n dimension
  equal : Signed (Fin dimension)

def initial {n : Nat} (equal : Signed (Fin n)) : Result n := ⟨n,.pure (.nil n),equal⟩

def flag {n : Nat} (r : Result n) (w : Fin n → Bool) : Bool :=
  r.equal.eval (Program.eval (program r.script) w)

def input {n : Nat} (r : Result n) (bit : Signed (Fin n)) : Signed (Fin r.dimension) :=
  GuardedPrograms.liftLiteral r.script bit

def guard {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool) : Result n :=
  if pair.2 then r else
    ⟨r.dimension,.constrain r.script [[r.equal.neg,(input r pair.1).neg]],r.equal⟩

def advance {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool) : Result n :=
  let g := guard r pair
  let bit := input g pair.1
  let cell := BooleanCells.conj g.equal (if pair.2 then bit else bit.neg)
  ⟨g.dimension+1,.block g.script cell,helper g.dimension 1 0⟩

def run {n : Nat} : Inputs n → Result n → Result n
  | [],r => r
  | [pair],r => guard r pair
  | pair::next::rest,r => run (next::rest) (advance r pair)

def compile {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) : Result n :=
  run pairs (initial equal)

def inputs {n : Nat} (pairs : Inputs n) (w : Fin n → Bool) : List (Bool × Bool) :=
  pairs.map (fun pair => (pair.1.eval w,pair.2))

def check : List (Bool × Bool) → Bool → Bool
  | [],_ => true
  | (bit,digit)::rest,equal =>
      (digit || !equal || !bit) && check rest (equal && (if digit then bit else !bit))

def lex : List (Bool × Bool) → Bool
  | [] => true
  | (bit,digit)::rest => if bit==digit then lex rest else (!bit && digit)

theorem guard_flag {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool) (w : Fin n → Bool) :
    flag (guard r pair) w=flag r w := by
  rcases pair with ⟨bit,digit⟩
  cases digit <;> rfl

theorem guard_valid {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool) (w : Fin n → Bool) :
    valid (guard r pair).script w = (valid r.script w && (pair.2 || !(flag r w) || !(pair.1.eval w))) := by
  rcases pair with ⟨bit,digit⟩
  cases digit <;> simp [guard,constrain_valid,evaluate,rowTruth,input,flag,Program.liftLiteral_eval]

theorem advance_valid {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool) (w : Fin n → Bool) :
    valid (advance r pair).script w = (valid r.script w && (pair.2 || !(flag r w) || !(pair.1.eval w))) := by
  simp only [advance,block_valid,guard_valid]

theorem advance_flag {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool) (w : Fin n → Bool) :
    flag (advance r pair) w=(flag r w && (if pair.2 then pair.1.eval w else !(pair.1.eval w))) := by
  simp only [advance,flag,program,Program.eval,helper_extend,BooleanCells.conj,BooleanCells.values]
  change (flag (guard r pair) w && ((if pair.2 then input (guard r pair) pair.1 else
    (input (guard r pair) pair.1).neg).eval (Program.eval (program (guard r pair).script) w))) = _
  rw [guard_flag]
  cases pair.2 <;> simp [input,Program.liftLiteral_eval,flag]

theorem run_valid {n : Nat} (pairs : Inputs n) (r : Result n) (w : Fin n → Bool) :
    valid (run pairs r).script w = (valid r.script w && check (inputs pairs w) (flag r w)) := by
  induction pairs generalizing r with
  | nil => simp [run,check,inputs]
  | cons pair rest ih =>
    cases rest with
    | nil => simpa [run,check,inputs] using guard_valid r pair w
    | cons next rest =>
      rw [run,ih,advance_valid,advance_flag]
      simp only [inputs,List.map_cons,check,Bool.and_assoc]

theorem check_lex (pairs : List (Bool × Bool)) (equal : Bool) :
    check pairs equal=(!equal || lex pairs) := by
  induction pairs generalizing equal with
  | nil => cases equal <;> rfl
  | cons pair rest ih =>
    rcases pair with ⟨bit,digit⟩
    cases bit <;> cases digit <;> cases equal <;> simp [check,lex,ih]

def value : List Bool → Nat
  | [] => 0
  | bit::rest => bit.toNat*2^rest.length+value rest

theorem value_bound (word : List Bool) : value word<2^word.length := by
  induction word with
  | nil => decide
  | cons bit rest ih =>
    cases bit <;> simp only [value,List.length_cons,Nat.pow_succ,Bool.toNat_false,Bool.toNat_true,
      Nat.zero_mul,Nat.one_mul,Nat.zero_add] <;> omega

theorem lex_le (pairs : List (Bool × Bool)) :
    lex pairs=decide (value (pairs.map Prod.fst)≤value (pairs.map Prod.snd)) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    have left := value_bound (rest.map Prod.fst)
    have right := value_bound (rest.map Prod.snd)
    simp only [List.length_map] at left right
    rcases pair with ⟨bit,digit⟩
    cases bit <;> cases digit <;> simp [lex,value,ih,List.length_map]
    · omega
    · omega

theorem compile_valid {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) (w : Fin n → Bool) :
    valid (compile pairs equal).script w = (!(equal.eval w) ||
      decide (value ((inputs pairs w).map Prod.fst)≤value ((inputs pairs w).map Prod.snd))) := by
  rw [compile,run_valid,check_lex,lex_le]
  rfl

def output {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) : CNF :=
  GuardedPrograms.output (compile pairs equal).script

def ordinaryWitnesses {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) :
    WitnessEquiv {w : Fin n → Bool // (!(equal.eval w) ||
      decide (value ((inputs pairs w).map Prod.fst)≤value ((inputs pairs w).map Prod.snd)))=true}
      (Solutions satProblem (output pairs equal)) :=
  (WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change _ ↔ valid (compile pairs equal).script w=true
    rw [compile_valid]) |>.trans
    (GuardedPrograms.ordinaryWitnesses (compile pairs equal).script)

def zeros {A : Type} : List (A × Bool) → Nat
  | [] => 0
  | pair::rest => (if pair.2 then 0 else 1)+zeros rest

def clauses {n : Nat} (r : Result n) : Nat := (rows r.script).length

def literals {n : Nat} (r : Result n) : Nat := ((rows r.script).map List.length).sum

def helpers {n : Nat} (r : Result n) : Nat := Program.helperCost (program r.script)

theorem guard_parameters {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool) :
    (guard r pair).dimension=r.dimension ∧ helpers (guard r pair)=helpers r ∧
    clauses (guard r pair)=clauses r+(if pair.2 then 0 else 1) ∧
    literals (guard r pair)=literals r+2*(if pair.2 then 0 else 1) := by
  rcases pair with ⟨bit,digit⟩
  cases digit <;> simp [guard,helpers,clauses,literals,program,rows,List.map_append,List.sum_append]

theorem advance_parameters {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool) :
    (advance r pair).dimension=r.dimension+1 ∧ helpers (advance r pair)=helpers r+1 ∧
    clauses (advance r pair)=clauses r+3+(if pair.2 then 0 else 1) ∧
    literals (advance r pair)=literals r+7+2*(if pair.2 then 0 else 1) := by
  have prior := guard_parameters r pair
  have framed := FunctionalBlocks.parameters
    (BooleanCells.conj (guard r pair).equal
      (if pair.2 then input (guard r pair) pair.1 else (input (guard r pair) pair.1).neg))
    (rows (guard r pair).script)
  have costs : clauses (advance r pair)=clauses (guard r pair)+3 ∧
      literals (advance r pair)=literals (guard r pair)+7 := ⟨framed.1,framed.2⟩
  have dimension : (advance r pair).dimension=(guard r pair).dimension+1 := rfl
  have fresh : helpers (advance r pair)=helpers (guard r pair)+1 := rfl
  omega

theorem run_parameters {n : Nat} (pairs : Inputs n) (r : Result n) :
    (run pairs r).dimension=r.dimension+(pairs.length-1) ∧
    helpers (run pairs r)=helpers r+(pairs.length-1) ∧
    clauses (run pairs r)=clauses r+3*(pairs.length-1)+zeros pairs ∧
    literals (run pairs r)=literals r+7*(pairs.length-1)+2*zeros pairs := by
  induction pairs generalizing r with
  | nil => simp [run,zeros]
  | cons pair rest ih =>
    cases rest with
    | nil => simpa [run,zeros] using guard_parameters r pair
    | cons next rest =>
      have current := advance_parameters r pair
      have later := ih (advance r pair)
      simp only [run,List.length_cons,zeros]
      simp only [zeros,List.length_cons] at later
      omega

theorem parameters {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) :
    (compile pairs equal).dimension=n+(pairs.length-1) ∧
    helpers (compile pairs equal)=pairs.length-1 ∧
    clauses (compile pairs equal)=3*(pairs.length-1)+zeros pairs ∧
    literals (compile pairs equal)=7*(pairs.length-1)+2*zeros pairs := by
  simpa [compile,initial,helpers,clauses,literals,program,rows,Program.helperCost,Program.rows] using
    run_parameters pairs (initial equal)

theorem guard_bounded {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool)
    (prior : GuardedPrograms.Bounded r.script 3) : GuardedPrograms.Bounded (guard r pair).script 3 := by
  rcases pair with ⟨bit,digit⟩
  cases digit with
  | false =>
    refine ⟨prior,?_⟩
    intro row member
    have same := List.mem_singleton.mp member
    subst row
    change 2≤3
    decide
  | true => exact prior

theorem advance_bounded {n : Nat} (r : Result n) (pair : Signed (Fin n) × Bool)
    (prior : GuardedPrograms.Bounded r.script 3) : GuardedPrograms.Bounded (advance r pair).script 3 :=
  ⟨guard_bounded r pair prior,(BooleanCells.width _ _).1⟩

theorem run_bounded {n : Nat} (pairs : Inputs n) (r : Result n)
    (prior : GuardedPrograms.Bounded r.script 3) : GuardedPrograms.Bounded (run pairs r).script 3 := by
  induction pairs generalizing r with
  | nil => exact prior
  | cons pair rest ih =>
    cases rest with
    | nil => exact guard_bounded r pair prior
    | cons next rest => exact ih (advance r pair) (advance_bounded r pair prior)

theorem bounded {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) :
    GuardedPrograms.Bounded (compile pairs equal).script 3 := run_bounded pairs (initial equal) trivial

theorem count_eq {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) :
    EncodingBounds.modelCount (compile pairs equal).dimension (PalomarBridge.formula (output pairs equal)) =
      ((CanonicalColumns.columns n).values.filter (fun w => !(equal.eval w) ||
        decide (value ((inputs pairs w).map Prod.fst)≤value ((inputs pairs w).map Prod.snd)))).length := by
  have counted := OrdinaryCNF.count_of_equiv _ (ordinaryWitnesses pairs equal)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => !(equal.eval w) ||
      decide (value ((inputs pairs w).map Prod.fst)≤value ((inputs pairs w).map Prod.snd))))
  exact counted.trans (FiniteModels.filterEnumeration_length _ _)

def rawWitnesses {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) :
    WitnessEquiv {w : Fin n → Bool // (!(equal.eval w) ||
      decide (value ((inputs pairs w).map Prod.fst)≤value ((inputs pairs w).map Prod.snd)))=true}
      {w : Fin (compile pairs equal).dimension → Bool // evaluate .cnf (rows (compile pairs equal).script) w=true} :=
  (ordinaryWitnesses pairs equal).trans
    (FiniteCNF.formulaWitnesses (compile pairs equal).dimension (rows (compile pairs equal).script)).symm

def strictWitnesses {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) :
    WitnessEquiv (({w : Fin n → Bool // (!(equal.eval w) ||
      decide (value ((inputs pairs w).map Prod.fst)≤value ((inputs pairs w).map Prod.snd)))=true}) × Bool)
      (Solutions satProblem (FiniteCNF.formula ((compile pairs equal).dimension+1)
        (CNFFreeBit.rows (rows (compile pairs equal).script)))) :=
  taggedWitnesses (rows (compile pairs equal).script) (rawWitnesses pairs equal)

theorem strict_count_eq {n : Nat} (pairs : Inputs n) (equal : Signed (Fin n)) :
    EncodingBounds.modelCount ((compile pairs equal).dimension+1) (PalomarBridge.formula
      (FiniteCNF.formula ((compile pairs equal).dimension+1) (CNFFreeBit.rows (rows (compile pairs equal).script)))) =
      ((CanonicalColumns.columns n).values.filter (fun w => !(equal.eval w) ||
        decide (value ((inputs pairs w).map Prod.fst)≤value ((inputs pairs w).map Prod.snd)))).length*2 := by
  have counted := tagged_count (rows (compile pairs equal).script) (rawWitnesses pairs equal)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => !(equal.eval w) ||
      decide (value ((inputs pairs w).map Prod.fst)≤value ((inputs pairs w).map Prod.snd))))
  exact counted.trans (congrArg (fun v : Nat => v*2) (FiniteModels.filterEnumeration_length _ _))

def digits : Nat → Nat → List Bool
  | 0,_ => []
  | bitCount+1,bound => bound.testBit bitCount::digits bitCount bound

theorem digits_length (width bound : Nat) : (digits width bound).length=width := by
  induction width with
  | zero => rfl
  | succ width ih => simp [digits,ih]

theorem digits_value (width bound : Nat) : value (digits width bound)=bound%2^width := by
  induction width with
  | zero => exact (Nat.mod_one bound).symm
  | succ width ih =>
    simp only [digits,value,digits_length,ih,Nat.mod_pow_succ,Nat.toNat_testBit]
    ac_rfl

def bind {n : Nat} : List (Signed (Fin n)) → Nat → Inputs n
  | [],_ => []
  | bit::rest,bound => (bit,bound.testBit rest.length)::bind rest bound

theorem bind_fst {n : Nat} (word : List (Signed (Fin n))) (bound : Nat) :
    (bind word bound).map Prod.fst=word := by
  induction word with
  | nil => rfl
  | cons bit rest ih => simp [bind,ih]

theorem bind_snd {n : Nat} (word : List (Signed (Fin n))) (bound : Nat) :
    (bind word bound).map Prod.snd=digits word.length bound := by
  induction word with
  | nil => rfl
  | cons bit rest ih => simp [bind,digits,ih]

theorem bind_length {n : Nat} (word : List (Signed (Fin n))) (bound : Nat) :
    (bind word bound).length=word.length := by
  have same := congrArg List.length (bind_fst word bound)
  simpa only [List.length_map] using same

theorem value_append (first second : List Bool) :
    value (first++second)=value first*2^second.length+value second := by
  induction first with
  | nil => simp [value]
  | cons bit rest ih =>
    simp [value,ih,List.length_append,Nat.pow_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem value_reverse (word : List Bool) : value word.reverse=WordCircuits.value word := by
  induction word with
  | nil => rfl
  | cons bit rest ih =>
    simp only [List.reverse_cons,value_append,WordCircuits.value,ih]
    simp only [value,List.length_cons,List.length_nil,Nat.pow_one,Nat.pow_zero,Nat.mul_one,Nat.add_zero]
    omega

def compileLSB {n : Nat} (word : List (Signed (Fin n))) (bound : Nat) (equal : Signed (Fin n)) : Result n :=
  compile (bind word.reverse bound) equal

theorem compileLSB_valid {n : Nat} (word : List (Signed (Fin n))) (bound : Nat) (equal : Signed (Fin n))
    (small : bound<2^word.length) (w : Fin n → Bool) :
    valid (compileLSB word bound equal).script w =
      (!(equal.eval w) || decide (WordCircuits.value (word.map (fun l => l.eval w))≤bound)) := by
  rw [compileLSB,compile_valid]
  have left : (inputs (bind word.reverse bound) w).map Prod.fst=(word.map (fun l => l.eval w)).reverse := by
    have mapped := congrArg (List.map (fun l => l.eval w)) (bind_fst word.reverse bound)
    simpa only [inputs,List.map_map,Function.comp_def,List.map_reverse] using mapped
  have right : (inputs (bind word.reverse bound) w).map Prod.snd=digits word.length bound := by
    simpa only [inputs,List.map_map,Function.comp_def,List.length_reverse] using bind_snd word.reverse bound
  rw [left,right,value_reverse,digits_value,Nat.mod_eq_of_lt small]

def withFalse {n : Nat} (word : List (Signed (Fin (n+1)))) (bound : Nat) : Result n :=
  let comparison := compileLSB word bound (helper n 1 0).neg
  ⟨comparison.dimension,prepend (WordCircuits.falsePrefix n) comparison.script,comparison.equal⟩

theorem withFalse_valid {n : Nat} (word : List (Signed (Fin (n+1)))) (bound : Nat)
    (small : bound<2^word.length) (w : Fin n → Bool) :
    valid (withFalse word bound).script w =
      decide (WordCircuits.value (word.map (fun l => l.eval (WordCircuits.falseInput w)))≤bound) := by
  change valid (prepend (WordCircuits.falsePrefix n)
    (compileLSB word bound (helper n 1 0).neg).script) w=_
  rw [prepend_valid,compileLSB_valid word bound _ small]
  have equalTrue : (helper n 1 0).neg.eval (Program.eval (WordCircuits.falsePrefix n) w)=true := by
    simp [WordCircuits.falsePrefix,Program.eval,BooleanCells.falseValue,BooleanCells.values]
  rw [equalTrue]
  rfl

def zeroDigits (width bound : Nat) : Nat := (digits width bound).count false

theorem zeros_bind {n : Nat} (word : List (Signed (Fin n))) (bound : Nat) :
    zeros (bind word bound)=zeroDigits word.length bound := by
  induction word with
  | nil => rfl
  | cons bit rest ih =>
    cases hb : bound.testBit rest.length <;> simp [bind,zeros,zeroDigits,digits,ih,hb] <;> omega

theorem compileLSB_parameters {n : Nat} (word : List (Signed (Fin n))) (bound : Nat) (equal : Signed (Fin n)) :
    (compileLSB word bound equal).dimension=n+(word.length-1) ∧
    helpers (compileLSB word bound equal)=word.length-1 ∧
    clauses (compileLSB word bound equal)=3*(word.length-1)+zeroDigits word.length bound ∧
    literals (compileLSB word bound equal)=7*(word.length-1)+2*zeroDigits word.length bound := by
  simpa only [compileLSB,bind_length,zeros_bind,List.length_reverse] using
    parameters (bind word.reverse bound) equal

theorem withFalse_parameters {n : Nat} (word : List (Signed (Fin (n+1)))) (bound : Nat) :
    (withFalse word bound).dimension=n+1+(word.length-1) ∧
    helpers (withFalse word bound)=1+(word.length-1) ∧
    clauses (withFalse word bound)=1+3*(word.length-1)+zeroDigits word.length bound ∧
    literals (withFalse word bound)=1+7*(word.length-1)+2*zeroDigits word.length bound := by
  have suffix := compileLSB_parameters word bound (helper n 1 0).neg
  have combined := prepend_parameters (WordCircuits.falsePrefix n) (compileLSB word bound (helper n 1 0).neg).script
  have dimension : (withFalse word bound).dimension=n+1+(word.length-1) := suffix.1
  have emitted : clauses (withFalse word bound)=1+clauses (compileLSB word bound (helper n 1 0).neg) ∧
      literals (withFalse word bound)=1+literals (compileLSB word bound (helper n 1 0).neg) :=
    ⟨combined.1,combined.2⟩
  have fresh : helpers (withFalse word bound)=1+helpers (compileLSB word bound (helper n 1 0).neg) := by
    change Program.helperCost (program (prepend (WordCircuits.falsePrefix n)
      (compileLSB word bound (helper n 1 0).neg).script))=_
    rw [prepend_program,Program.concat_helpers]
    rfl
  omega

end NPFormal.ConstantComparison
