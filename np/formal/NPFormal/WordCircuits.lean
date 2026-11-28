import NPFormal.BooleanCells
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WordCircuits
open GadgetSubstitution FunctionalBlocks

abbrev Inputs (n : Nat) := List (Signed (Fin n) × Signed (Fin n))
abbrev State := List Bool × Bool

structure Result (n : Nat) where
  dimension : Nat
  program : Program n dimension
  sums : List (Signed (Fin dimension))
  carry : Signed (Fin dimension)

def initial {n : Nat} (carry : Signed (Fin n)) : Result n := ⟨n,.nil n,[],carry⟩

def step {n : Nat} (r : Result n) (pair : Signed (Fin n) × Signed (Fin n)) : Result n :=
  let cell := fullAdder (Program.liftLiteral r.program pair.1)
    (Program.liftLiteral r.program pair.2) r.carry
  ⟨r.dimension+3,.snoc r.program cell,
    r.sums.map (signedInput (h:=3))++[helper r.dimension 3 1],helper r.dimension 3 2⟩

def run {n : Nat} : Inputs n → Result n → Result n
  | [],r => r
  | pair::rest,r => run rest (step r pair)

def compile {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) : Result n :=
  run pairs (initial carry)

def state {n : Nat} (r : Result n) (w : Fin n → Bool) : State :=
  let values := Program.eval r.program w
  (r.sums.map (fun l => l.eval values),r.carry.eval values)

def inputs {n : Nat} (pairs : Inputs n) (w : Fin n → Bool) : List (Bool × Bool) :=
  pairs.map (fun p => (p.1.eval w,p.2.eval w))

def pureStep (s : State) (pair : Bool × Bool) : State :=
  let v := FullAdderCell.values pair.1 pair.2 s.2
  (s.1++[v 1],v 2)

def ripple : List (Bool × Bool) → State → State
  | [],s => s
  | pair::rest,s => ripple rest (pureStep s pair)

def rippleBits : List (Bool × Bool) → Bool → State
  | [],carry => ([],carry)
  | pair::rest,carry =>
      let v := FullAdderCell.values pair.1 pair.2 carry
      let tail := rippleBits rest (v 2)
      (v 1::tail.1,tail.2)

theorem step_eval {n : Nat} (r : Result n) (pair : Signed (Fin n) × Signed (Fin n))
    (w : Fin n → Bool) : state (step r pair) w = pureStep (state r w) (pair.1.eval w,pair.2.eval w) := by
  simp only [step,state,Program.eval,List.map_append,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,signedInput_extend,helper_extend]
  simp only [fullAdder,Program.liftLiteral_eval,pureStep]

theorem run_eval {n : Nat} (pairs : Inputs n) (r : Result n) (w : Fin n → Bool) :
    state (run pairs r) w = ripple (inputs pairs w) (state r w) := by
  induction pairs generalizing r with
  | nil => rfl
  | cons pair rest ih => simp only [run,inputs,List.map_cons,ripple,ih,step_eval]

theorem ripple_append (pairs : List (Bool × Bool)) (s : State) :
    ripple pairs s = (s.1++(rippleBits pairs s.2).1,(rippleBits pairs s.2).2) := by
  induction pairs generalizing s with
  | nil => simp [ripple,rippleBits]
  | cons pair rest ih => simp [ripple,rippleBits,ih,pureStep,List.append_assoc]

theorem compile_eval {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) (w : Fin n → Bool) :
    state (compile pairs carry) w = rippleBits (inputs pairs w) (carry.eval w) := by
  rw [compile,run_eval,ripple_append]
  rfl

def value : List Bool → Nat
  | [] => 0
  | b::rest => b.toNat+2*value rest

theorem value_bound (word : List Bool) : value word < 2^word.length := by
  induction word with
  | nil => decide
  | cons b rest ih =>
    have digit : b.toNat≤1 := by cases b <;> decide
    simp only [value,List.length_cons,Nat.pow_succ]
    omega

theorem rippleBits_length (pairs : List (Bool × Bool)) (carry : Bool) :
    (rippleBits pairs carry).1.length=pairs.length := by
  induction pairs generalizing carry with
  | nil => rfl
  | cons pair rest ih => simp [rippleBits,ih]

theorem rippleBits_arithmetic (pairs : List (Bool × Bool)) (carry : Bool) :
    value (rippleBits pairs carry).1 + 2^pairs.length*(rippleBits pairs carry).2.toNat =
      value (pairs.map Prod.fst)+value (pairs.map Prod.snd)+carry.toNat := by
  induction pairs generalizing carry with
  | nil => simp [rippleBits,value]
  | cons pair rest ih =>
    rcases pair with ⟨a,b⟩
    have tail := ih (FullAdderCell.values a b carry 2)
    have cell := FullAdderCell.value_identity a b carry
    simp only [rippleBits,List.map_cons,value,List.length_cons,Nat.pow_succ]
    rw [show (2^rest.length*2)*(rippleBits rest (FullAdderCell.values a b carry 2)).2.toNat =
      2*(2^rest.length*(rippleBits rest (FullAdderCell.values a b carry 2)).2.toNat) by ac_rfl]
    omega

theorem rippleBits_mod (pairs : List (Bool × Bool)) (carry : Bool) :
    value (rippleBits pairs carry).1 =
      (value (pairs.map Prod.fst)+value (pairs.map Prod.snd)+carry.toNat) % 2^pairs.length := by
  have bound := value_bound (rippleBits pairs carry).1
  rw [rippleBits_length] at bound
  have reduced := congrArg (fun v => v % 2^pairs.length) (rippleBits_arithmetic pairs carry)
  simpa [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt bound] using reduced

theorem rippleBits_carry (pairs : List (Bool × Bool)) (carry : Bool) :
    (rippleBits pairs carry).2 =
      decide (2^pairs.length ≤ value (pairs.map Prod.fst)+value (pairs.map Prod.snd)+carry.toNat) := by
  have bound := value_bound (rippleBits pairs carry).1
  rw [rippleBits_length] at bound
  have total := rippleBits_arithmetic pairs carry
  cases out : (rippleBits pairs carry).2 with
  | false =>
    simp only [out,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at total
    have small : ¬ 2^pairs.length ≤ value (pairs.map Prod.fst)+value (pairs.map Prod.snd)+carry.toNat := by omega
    simp [small]
  | true =>
    simp only [out,Bool.toNat_true,Nat.mul_one] at total
    have large : 2^pairs.length ≤ value (pairs.map Prod.fst)+value (pairs.map Prod.snd)+carry.toNat := by omega
    simp [large]

theorem arithmetic {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) (w : Fin n → Bool) :
    value (state (compile pairs carry) w).1 + 2^pairs.length*(state (compile pairs carry) w).2.toNat =
      value ((inputs pairs w).map Prod.fst)+value ((inputs pairs w).map Prod.snd)+(carry.eval w).toNat := by
  rw [compile_eval]
  simpa [inputs] using rippleBits_arithmetic (inputs pairs w) (carry.eval w)

theorem step_parameters {n : Nat} (r : Result n) (pair : Signed (Fin n) × Signed (Fin n)) :
    (step r pair).dimension=r.dimension+3 ∧
    (step r pair).sums.length=r.sums.length+1 ∧
    Program.helperCost (step r pair).program=Program.helperCost r.program+3 ∧
    Program.clauseCost (step r pair).program=Program.clauseCost r.program+10 ∧
    Program.occurrenceCost (step r pair).program=Program.occurrenceCost r.program+30 := by
  simp [step,Program.helperCost,Program.clauseCost,Program.occurrenceCost,fullAdder,FullAdderCell.rows]

theorem run_parameters {n : Nat} (pairs : Inputs n) (r : Result n) :
    (run pairs r).dimension=r.dimension+3*pairs.length ∧
    (run pairs r).sums.length=r.sums.length+pairs.length ∧
    Program.helperCost (run pairs r).program=Program.helperCost r.program+3*pairs.length ∧
    Program.clauseCost (run pairs r).program=Program.clauseCost r.program+10*pairs.length ∧
    Program.occurrenceCost (run pairs r).program=Program.occurrenceCost r.program+30*pairs.length := by
  induction pairs generalizing r with
  | nil => simp [run]
  | cons pair rest ih =>
    have current := step_parameters r pair
    have later := ih (step r pair)
    simp only [run,List.length_cons]
    omega

theorem parameters {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) :
    (compile pairs carry).dimension=n+3*pairs.length ∧
    (compile pairs carry).sums.length=pairs.length ∧
    Program.helperCost (compile pairs carry).program=3*pairs.length ∧
    Program.clauseCost (compile pairs carry).program=10*pairs.length ∧
    Program.occurrenceCost (compile pairs carry).program=30*pairs.length := by
  simpa [compile,initial,Program.helperCost,Program.clauseCost,Program.occurrenceCost] using
    run_parameters pairs (initial carry)

theorem run_bounded {n : Nat} (pairs : Inputs n) (r : Result n) (bounded : Program.Bounded r.program 3) :
    Program.Bounded (run pairs r).program 3 := by
  induction pairs generalizing r with
  | nil => exact bounded
  | cons pair rest ih =>
    apply ih (step r pair)
    refine ⟨bounded,?_⟩
    intro row member
    exact Nat.le_of_eq ((FullAdderCell.parameters _ _ _).2.2.2 row member)

theorem bounded {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) :
    Program.Bounded (compile pairs carry).program 3 := run_bounded pairs (initial carry) trivial

def ordinaryWitnesses {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) :
    WitnessEquiv (Fin n → Bool) (Solutions satProblem
      (FiniteCNF.formula (compile pairs carry).dimension (Program.rows (compile pairs carry).program))) :=
  Program.ordinaryWitnesses (compile pairs carry).program

theorem count_eq {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) :
    EncodingBounds.modelCount (compile pairs carry).dimension (PalomarBridge.formula
      (FiniteCNF.formula (compile pairs carry).dimension (Program.rows (compile pairs carry).program))) = 2^n :=
  Program.count_eq (compile pairs carry).program

def output {n : Nat} (r : Result n) : CNF := FiniteCNF.formula r.dimension (Program.rows r.program)

theorem output_parameters {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) :
    (output (compile pairs carry)).n=n+3*pairs.length ∧
    (output (compile pairs carry)).clauses.length=10*pairs.length ∧
    ((output (compile pairs carry)).clauses.map List.length).sum=30*pairs.length := by
  have emitted := FiniteCNF.formula_parameters (compile pairs carry).dimension (Program.rows (compile pairs carry).program)
  have costs := Program.parameters (compile pairs carry).program
  have vector := parameters pairs carry
  exact ⟨emitted.1.trans vector.1,emitted.2.1.trans (costs.1.trans vector.2.2.2.1),
    emitted.2.2.trans (costs.2.trans vector.2.2.2.2)⟩

def strictWitnesses {n : Nat} (r : Result n) : WitnessEquiv ((Fin n → Bool) × Bool)
    (Solutions satProblem (FiniteCNF.formula (r.dimension+1) (CNFFreeBit.rows (Program.rows r.program)))) :=
  taggedWitnesses (Program.rows r.program) (Program.witnesses r.program)

theorem strict_count_eq {n : Nat} (r : Result n) :
    EncodingBounds.modelCount (r.dimension+1) (PalomarBridge.formula
      (FiniteCNF.formula (r.dimension+1) (CNFFreeBit.rows (Program.rows r.program))))=2^n*2 := by
  have equal := tagged_count (Program.rows r.program) (Program.witnesses r.program) (CanonicalColumns.columns n)
  simpa only [CanonicalColumns.columns_length,FiniteCNF.formula] using equal

theorem modular {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) (w : Fin n → Bool) :
    value (state (compile pairs carry) w).1 =
      (value ((inputs pairs w).map Prod.fst)+value ((inputs pairs w).map Prod.snd)+(carry.eval w).toNat)%2^pairs.length := by
  rw [compile_eval]
  simpa [inputs] using rippleBits_mod (inputs pairs w) (carry.eval w)

theorem overflow {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) (w : Fin n → Bool) :
    (state (compile pairs carry) w).2 =
      decide (2^pairs.length ≤ value ((inputs pairs w).map Prod.fst)+value ((inputs pairs w).map Prod.snd)+(carry.eval w).toNat) := by
  rw [compile_eval]
  simpa [inputs] using rippleBits_carry (inputs pairs w) (carry.eval w)

theorem no_overflow {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) (w : Fin n → Bool)
    (small : value ((inputs pairs w).map Prod.fst)+value ((inputs pairs w).map Prod.snd)+(carry.eval w).toNat < 2^pairs.length) :
    (state (compile pairs carry) w).2=false ∧ value (state (compile pairs carry) w).1=
      value ((inputs pairs w).map Prod.fst)+value ((inputs pairs w).map Prod.snd)+(carry.eval w).toNat := by
  have below : ¬ 2^pairs.length ≤ value ((inputs pairs w).map Prod.fst)+value ((inputs pairs w).map Prod.snd)+(carry.eval w).toNat := by omega
  exact ⟨by simp [overflow,below],by rw [modular,Nat.mod_eq_of_lt small]⟩

def ids {n : Nat} (r : Result n) : List Nat := r.sums.map (fun l => l.var.val+1)

def sumIds : Nat → Nat → List Nat
  | _,0 => []
  | base,width+1 => (base+2)::sumIds (base+3) width

theorem step_ids {n : Nat} (r : Result n) (pair : Signed (Fin n) × Signed (Fin n)) :
    ids (step r pair)=ids r++[r.dimension+2] := by
  simp [ids,step,signedInput,helper,List.map_map,Function.comp_def,Nat.add_assoc]

theorem run_ids {n : Nat} (pairs : Inputs n) (r : Result n) :
    ids (run pairs r)=ids r++sumIds r.dimension pairs.length := by
  induction pairs generalizing r with
  | nil => simp [run,sumIds]
  | cons pair rest ih =>
    rw [run,ih,step_ids]
    change (ids r++[r.dimension+2])++sumIds (r.dimension+3) rest.length =
      ids r++((r.dimension+2)::sumIds (r.dimension+3) rest.length)
    simp only [List.append_assoc,List.singleton_append]

theorem compile_ids {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) :
    ids (compile pairs carry)=sumIds n pairs.length := by
  simpa [compile,initial,ids] using run_ids pairs (initial carry)

theorem sumIds_length (base width : Nat) : (sumIds base width).length=width := by
  induction width generalizing base with
  | zero => rfl
  | succ width ih => simp [sumIds,ih]

theorem sumIds_get (base width i : Nat) (inside : i<width) :
    (sumIds base width)[i]'(by rw [sumIds_length];exact inside)=base+2+3*i := by
  induction width generalizing base i with
  | zero => omega
  | succ width ih =>
    cases i with
    | zero => simp [sumIds]
    | succ i =>
      have smaller : i<width := by omega
      have previous := ih (base+3) i smaller
      simpa only [sumIds,List.getElem_cons_succ] using
        previous.trans (show (base+3)+2+3*i=base+2+3*(i+1) by omega)

theorem step_carry {n : Nat} (r : Result n) (pair : Signed (Fin n) × Signed (Fin n)) :
    (step r pair).carry.var.val+1=(step r pair).dimension ∧ (step r pair).carry.positive=true := by
  simp [step,helper,Nat.add_assoc]

theorem run_carry {n : Nat} (pairs : Inputs n) (r : Result n)
    (last : r.carry.var.val+1=r.dimension ∧ r.carry.positive=true) :
    (run pairs r).carry.var.val+1=(run pairs r).dimension ∧ (run pairs r).carry.positive=true := by
  induction pairs generalizing r with
  | nil => exact last
  | cons pair rest ih => exact ih (step r pair) (step_carry r pair)

theorem compile_carry {n : Nat} (pairs : Inputs n) (carry : Signed (Fin n)) (positive : 0<pairs.length) :
    (compile pairs carry).carry.var.val+1=n+3*pairs.length ∧ (compile pairs carry).carry.positive=true := by
  cases pairs with
  | nil => simp at positive
  | cons pair rest =>
    have final := run_carry rest (step (initial carry) pair) (step_carry (initial carry) pair)
    change (compile (pair::rest) carry).carry.var.val+1=_ ∧ _ at final
    exact ⟨final.1.trans (parameters (pair::rest) carry).1,final.2⟩

def falsePrefix (n : Nat) : Program n (n+1) := .snoc (.nil n) (BooleanCells.falseValue n)

def withFalse {n : Nat} (pairs : Inputs (n+1)) : Result n :=
  let word := compile pairs (helper n 1 0)
  ⟨word.dimension,Program.concat (falsePrefix n) word.program,word.sums,word.carry⟩

def falseInput {n : Nat} (w : Fin n → Bool) : Fin (n+1) → Bool := extend (BooleanCells.falseValue n) w

theorem withFalse_eval {n : Nat} (pairs : Inputs (n+1)) (w : Fin n → Bool) :
    state (withFalse pairs) w=rippleBits (inputs pairs (falseInput w)) false := by
  simp only [withFalse,state,Program.concat_eval,falsePrefix,Program.eval]
  change state (compile pairs (helper n 1 0)) (falseInput w)=_
  rw [compile_eval]
  simp [falseInput,BooleanCells.falseValue,BooleanCells.values]

theorem withFalse_parameters {n : Nat} (pairs : Inputs (n+1)) :
    (withFalse pairs).dimension=n+1+3*pairs.length ∧
    (withFalse pairs).sums.length=pairs.length ∧
    Program.helperCost (withFalse pairs).program=1+3*pairs.length ∧
    Program.clauseCost (withFalse pairs).program=1+10*pairs.length ∧
    Program.occurrenceCost (withFalse pairs).program=1+30*pairs.length := by
  have costs := parameters pairs (helper n 1 0)
  simp only [withFalse,Program.concat_helpers,(Program.concat_cost _ _).1,(Program.concat_cost _ _).2]
  simpa [falsePrefix,Program.helperCost,Program.clauseCost,Program.occurrenceCost,BooleanCells.falseValue,
    BooleanCells.falseRows] using costs

theorem withFalse_bounded {n : Nat} (pairs : Inputs (n+1)) :
    Program.Bounded (withFalse pairs).program 3 :=
  Program.concat_bounded (falsePrefix n) (compile pairs (helper n 1 0)).program 3
    ⟨trivial,BooleanCells.false_width n⟩ (bounded pairs (helper n 1 0))

theorem withFalse_arithmetic {n : Nat} (pairs : Inputs (n+1)) (w : Fin n → Bool) :
    value (state (withFalse pairs) w).1 + 2^pairs.length*(state (withFalse pairs) w).2.toNat =
      value ((inputs pairs (falseInput w)).map Prod.fst)+value ((inputs pairs (falseInput w)).map Prod.snd) := by
  rw [withFalse_eval]
  simpa [inputs] using rippleBits_arithmetic (inputs pairs (falseInput w)) false

def withFalseWitnesses {n : Nat} (pairs : Inputs (n+1)) :
    WitnessEquiv (Fin n → Bool) (Solutions satProblem (output (withFalse pairs))) :=
  Program.ordinaryWitnesses (withFalse pairs).program

theorem withFalse_count {n : Nat} (pairs : Inputs (n+1)) :
    EncodingBounds.modelCount (withFalse pairs).dimension (PalomarBridge.formula (output (withFalse pairs)))=2^n :=
  Program.count_eq (withFalse pairs).program

def falsePort {n : Nat} (pairs : Inputs (n+1)) : Signed (Fin (withFalse pairs).dimension) :=
  Program.liftLiteral (compile pairs (helper n 1 0)).program (helper n 1 0)

@[simp] theorem falsePort_eval {n : Nat} (pairs : Inputs (n+1)) (w : Fin n → Bool) :
    (falsePort pairs).eval (Program.eval (withFalse pairs).program w)=false := by
  simp [falsePort,withFalse,Program.concat_eval,falsePrefix,Program.eval,
    BooleanCells.falseValue,BooleanCells.values]

theorem withFalse_mod {n : Nat} (pairs : Inputs (n+1)) (w : Fin n → Bool) :
    value (state (withFalse pairs) w).1 =
      (value ((inputs pairs (falseInput w)).map Prod.fst)+value ((inputs pairs (falseInput w)).map Prod.snd))%2^pairs.length := by
  rw [withFalse_eval]
  simpa [inputs] using rippleBits_mod (inputs pairs (falseInput w)) false

end NPFormal.WordCircuits
