import NPFormal.SumBit
import NPFormal.HalfAdderCell
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ModularWords
open GadgetSubstitution FunctionalBlocks

def finish {n : Nat} (r : WordCircuits.Result n) (pair : Signed (Fin n) × Signed (Fin n)) :
    WordCircuits.Result n :=
  let cell := SumBit.compile (Program.liftLiteral r.program pair.1)
    (Program.liftLiteral r.program pair.2) r.carry
  ⟨r.dimension+2,Program.concat r.program cell,
    r.sums.map (Program.liftLiteral cell)++[SumBit.sum],Program.liftLiteral cell r.carry⟩

theorem finish_eval {n : Nat} (r : WordCircuits.Result n) (pair : Signed (Fin n) × Signed (Fin n))
    (w : Fin n → Bool) : (WordCircuits.state (finish r pair) w).1=
      (WordCircuits.pureStep (WordCircuits.state r w) (pair.1.eval w,pair.2.eval w)).1 := by
  simp [finish,WordCircuits.state,Program.concat_eval,List.map_map,Function.comp_def,
    Program.liftLiteral_eval,SumBit.value,WordCircuits.pureStep,FullAdderCell.values]

def run {n : Nat} : WordCircuits.Inputs n → WordCircuits.Result n → WordCircuits.Result n
  | [],r => r
  | [pair],r => finish r pair
  | pair::next::rest,r => run (next::rest) (WordCircuits.step r pair)

theorem run_eval {n : Nat} (pairs : WordCircuits.Inputs n) (r : WordCircuits.Result n)
    (w : Fin n → Bool) : (WordCircuits.state (run pairs r) w).1=
      (WordCircuits.state (WordCircuits.run pairs r) w).1 := by
  induction pairs generalizing r with
  | nil => rfl
  | cons pair rest ih =>
    cases rest with
    | nil =>
      change (WordCircuits.state (finish r pair) w).1=(WordCircuits.state (WordCircuits.step r pair) w).1
      rw [finish_eval,WordCircuits.step_eval]
    | cons next tail => exact ih (WordCircuits.step r pair)

def halfInitial {n : Nat} (pair : Signed (Fin n) × Signed (Fin n)) : WordCircuits.Result n :=
  ⟨n+2,.snoc (.nil n) (HalfAdderCell.block pair.1 pair.2),[helper n 2 0],helper n 2 1⟩

theorem half_state (a b : Bool) : WordCircuits.pureStep ([],false) (a,b) =
      ([HalfAdderCell.values a b 0],HalfAdderCell.values a b 1) := by
  cases a <;> cases b <;> decide

theorem halfInitial_eval {n : Nat} (pair : Signed (Fin n) × Signed (Fin n)) (w : Fin n → Bool) :
    WordCircuits.state (halfInitial pair) w=
      WordCircuits.pureStep ([],false) (pair.1.eval w,pair.2.eval w) := by
  rw [half_state]
  simp [halfInitial,WordCircuits.state,Program.eval,helper_extend,HalfAdderCell.block]

structure Output (n : Nat) where
  dimension : Nat
  program : Program n dimension
  sums : List (Signed (Fin dimension))

def discard {n : Nat} (r : WordCircuits.Result n) : Output n := ⟨r.dimension,r.program,r.sums⟩

def single {n : Nat} (pair : Signed (Fin n) × Signed (Fin n)) : Output n :=
  ⟨n+1,.snoc (.nil n) (BooleanCells.xor pair.1 pair.2),[helper n 1 0]⟩

def compile {n : Nat} : WordCircuits.Inputs n → Output n
  | [] => ⟨n,.nil n,[]⟩
  | [pair] => single pair
  | pair::next::rest => discard (run (next::rest) (halfInitial pair))

def values {n : Nat} (r : Output n) (w : Fin n → Bool) : List Bool :=
  r.sums.map (fun l => l.eval (Program.eval r.program w))

theorem single_eval {n : Nat} (pair : Signed (Fin n) × Signed (Fin n)) (w : Fin n → Bool) :
    values (single pair) w=(WordCircuits.rippleBits [(pair.1.eval w,pair.2.eval w)] false).1 := by
  simp [values,single,Program.eval,helper_extend,BooleanCells.xor,BooleanCells.values,
    WordCircuits.rippleBits,FullAdderCell.values]

theorem compile_eval {n : Nat} (pairs : WordCircuits.Inputs n) (w : Fin n → Bool) :
    values (compile pairs) w=(WordCircuits.rippleBits (WordCircuits.inputs pairs w) false).1 := by
  cases pairs with
  | nil => rfl
  | cons pair rest =>
    cases rest with
    | nil => exact single_eval pair w
    | cons next tail =>
      change (WordCircuits.state (run (next::tail) (halfInitial pair)) w).1=_
      rw [run_eval,WordCircuits.run_eval,halfInitial_eval]
      have joined := congrArg Prod.fst (WordCircuits.ripple_append
        (WordCircuits.inputs (pair::next::tail) w) ([],false))
      simpa [WordCircuits.inputs,WordCircuits.ripple] using joined

theorem modular {n : Nat} (pairs : WordCircuits.Inputs n) (w : Fin n → Bool) :
    WordCircuits.value (values (compile pairs) w)=
      (WordCircuits.value (pairs.map (fun pair => pair.1.eval w))+
        WordCircuits.value (pairs.map (fun pair => pair.2.eval w)))%2^pairs.length := by
  rw [compile_eval,WordCircuits.rippleBits_mod]
  simp [WordCircuits.inputs,List.map_map,Function.comp_def]

theorem finish_parameters {n : Nat} (r : WordCircuits.Result n) (pair : Signed (Fin n) × Signed (Fin n)) :
    (finish r pair).dimension=r.dimension+2 ∧
    (finish r pair).sums.length=r.sums.length+1 ∧
    Program.helperCost (finish r pair).program=Program.helperCost r.program+2 ∧
    Program.clauseCost (finish r pair).program=Program.clauseCost r.program+8 ∧
    Program.occurrenceCost (finish r pair).program=Program.occurrenceCost r.program+24 := by
  simp [finish,SumBit.compile,Program.concat,Program.helperCost,Program.clauseCost,
    Program.occurrenceCost,BooleanCells.xor,BooleanCells.xorRows,Nat.add_assoc]

theorem run_parameters {n : Nat} (first : Signed (Fin n) × Signed (Fin n))
    (rest : WordCircuits.Inputs n) (r : WordCircuits.Result n) :
    (run (first::rest) r).dimension=r.dimension+2+3*rest.length ∧
    (run (first::rest) r).sums.length=r.sums.length+1+rest.length ∧
    Program.helperCost (run (first::rest) r).program=Program.helperCost r.program+2+3*rest.length ∧
    Program.clauseCost (run (first::rest) r).program=Program.clauseCost r.program+8+10*rest.length ∧
    Program.occurrenceCost (run (first::rest) r).program=Program.occurrenceCost r.program+24+30*rest.length := by
  induction rest generalizing r first with
  | nil => simpa [run] using finish_parameters r first
  | cons next tail ih =>
    have current := WordCircuits.step_parameters r first
    have later := ih (r:=WordCircuits.step r first) (first:=next)
    simp only [run,List.length_cons]
    omega

theorem halfInitial_parameters {n : Nat} (pair : Signed (Fin n) × Signed (Fin n)) :
    (halfInitial pair).dimension=n+2 ∧ (halfInitial pair).sums.length=1 ∧
    Program.helperCost (halfInitial pair).program=2 ∧
    Program.clauseCost (halfInitial pair).program=6 ∧
    Program.occurrenceCost (halfInitial pair).program=16 := by
  simp [halfInitial,Program.helperCost,Program.clauseCost,Program.occurrenceCost,
    HalfAdderCell.block,HalfAdderCell.rows]

def helpers : Nat → Nat
  | 0 => 0
  | 1 => 1
  | w+2 => 4+3*w

def clauses : Nat → Nat
  | 0 => 0
  | 1 => 4
  | w+2 => 14+10*w

def occurrences : Nat → Nat
  | 0 => 0
  | 1 => 12
  | w+2 => 40+30*w

theorem parameters {n : Nat} (pairs : WordCircuits.Inputs n) :
    (compile pairs).dimension=n+helpers pairs.length ∧
    (compile pairs).sums.length=pairs.length ∧
    Program.helperCost (compile pairs).program=helpers pairs.length ∧
    Program.clauseCost (compile pairs).program=clauses pairs.length ∧
    Program.occurrenceCost (compile pairs).program=occurrences pairs.length := by
  cases pairs with
  | nil => simp [compile,helpers,clauses,occurrences,Program.helperCost,Program.clauseCost,Program.occurrenceCost]
  | cons first rest =>
    cases rest with
    | nil =>
      simp [compile,single,helpers,clauses,occurrences,Program.helperCost,Program.clauseCost,
        Program.occurrenceCost,BooleanCells.xor,BooleanCells.xorRows]
    | cons next tail =>
      have current := halfInitial_parameters first
      have later := run_parameters next tail (halfInitial first)
      simp only [compile,discard,List.length_cons,helpers,clauses,occurrences]
      omega

theorem positive_parameters (w : Nat) (positive : 2≤w) :
    helpers w=3*w-2 ∧ clauses w=10*w-6 ∧ occurrences w=30*w-20 := by
  cases w with
  | zero => omega
  | succ w =>
    cases w with
    | zero => omega
    | succ w => simp only [helpers,clauses,occurrences];omega

theorem reference_savings {n : Nat} (pairs : WordCircuits.Inputs n)
    (carry : Signed (Fin n)) (wide : 2≤pairs.length) :
    (WordCircuits.compile pairs carry).dimension=(compile pairs).dimension+2 ∧
    Program.clauseCost (WordCircuits.compile pairs carry).program=Program.clauseCost (compile pairs).program+6 ∧
    Program.occurrenceCost (WordCircuits.compile pairs carry).program=Program.occurrenceCost (compile pairs).program+20 := by
  have old := WordCircuits.parameters pairs carry
  have current := parameters pairs
  have formulas := positive_parameters pairs.length wide
  omega

theorem run_bounded {n : Nat} (pairs : WordCircuits.Inputs n) (r : WordCircuits.Result n)
    (prior : Program.Bounded r.program 3) : Program.Bounded (run pairs r).program 3 := by
  induction pairs generalizing r with
  | nil => exact prior
  | cons pair rest ih =>
    cases rest with
    | nil => exact Program.concat_bounded r.program _ 3 prior (SumBit.bounded _ _ _)
    | cons next tail =>
      apply ih (WordCircuits.step r pair)
      simpa only [WordCircuits.run] using WordCircuits.run_bounded [pair] r prior

theorem bounded {n : Nat} (pairs : WordCircuits.Inputs n) : Program.Bounded (compile pairs).program 3 := by
  cases pairs with
  | nil => trivial
  | cons pair rest =>
    cases rest with
    | nil => exact ⟨trivial,(BooleanCells.width pair.1 pair.2).2.2⟩
    | cons next tail =>
      exact run_bounded (next::tail) (halfInitial pair) ⟨trivial,(HalfAdderCell.parameters _ _).2.2⟩

def output {n : Nat} (pairs : WordCircuits.Inputs n) : CNF :=
  FiniteCNF.formula (compile pairs).dimension (Program.rows (compile pairs).program)

def ordinaryWitnesses {n : Nat} (pairs : WordCircuits.Inputs n) :
    WitnessEquiv (Fin n → Bool) (Solutions satProblem (output pairs)) :=
  Program.ordinaryWitnesses (compile pairs).program

def strictWitnesses {n : Nat} (pairs : WordCircuits.Inputs n) :
    WitnessEquiv ((Fin n → Bool) × Bool) (Solutions satProblem (OrdinaryPadding.output (output pairs))) :=
  OrdinaryPadding.witnesses (ordinaryWitnesses pairs)

theorem count_eq {n : Nat} (pairs : WordCircuits.Inputs n) :
    EncodingBounds.modelCount (compile pairs).dimension (PalomarBridge.formula (output pairs))=2^n :=
  Program.count_eq (compile pairs).program

theorem strict_count_eq {n : Nat} (pairs : WordCircuits.Inputs n) :
    EncodingBounds.modelCount (OrdinaryPadding.output (output pairs)).n
      (PalomarBridge.formula (OrdinaryPadding.output (output pairs)))=2^n*2 := by
  have counted := OrdinaryPadding.count_factor (output pairs)
  change EncodingBounds.modelCount (OrdinaryPadding.output (output pairs)).n
    (PalomarBridge.formula (OrdinaryPadding.output (output pairs)))=
      EncodingBounds.modelCount (compile pairs).dimension (PalomarBridge.formula (output pairs))*2 at counted
  rw [count_eq] at counted
  exact counted

theorem output_parameters {n : Nat} (pairs : WordCircuits.Inputs n) :
    (output pairs).n=n+helpers pairs.length ∧
    (output pairs).clauses.length=clauses pairs.length ∧
    ((output pairs).clauses.map List.length).sum=occurrences pairs.length := by
  have native := FiniteCNF.formula_parameters (compile pairs).dimension (Program.rows (compile pairs).program)
  have costs := Program.parameters (compile pairs).program
  have sizes := parameters pairs
  simp only [output,native.1,native.2.1,native.2.2,costs.1,costs.2]
  exact ⟨sizes.1,sizes.2.2.2.1,sizes.2.2.2.2⟩

theorem integer {n : Nat} (pairs : WordCircuits.Inputs n) (w : Fin n → Bool)
    (capacity : WordCircuits.value (pairs.map (fun pair => pair.1.eval w))+
      WordCircuits.value (pairs.map (fun pair => pair.2.eval w))<2^pairs.length) :
    WordCircuits.value (values (compile pairs) w)=
      WordCircuits.value (pairs.map (fun pair => pair.1.eval w))+
        WordCircuits.value (pairs.map (fun pair => pair.2.eval w)) := by
  rw [modular,Nat.mod_eq_of_lt capacity]

def framedOutput {n : Nat} (pairs : WordCircuits.Inputs n) (old : Formula (Fin n)) : CNF :=
  FiniteCNF.formula (compile pairs).dimension (Program.framedRows (compile pairs).program old)

def framedWitnesses {n : Nat} (pairs : WordCircuits.Inputs n) (old : Formula (Fin n)) :
    WitnessEquiv (Solutions satProblem (FiniteCNF.formula n old))
      (Solutions satProblem (framedOutput pairs old)) :=
  Program.ordinaryFramedWitnesses (compile pairs).program old

def strictFramedWitnesses {n : Nat} (pairs : WordCircuits.Inputs n) (old : Formula (Fin n)) :
    WitnessEquiv ((Solutions satProblem (FiniteCNF.formula n old)) × Bool)
      (Solutions satProblem (OrdinaryPadding.output (framedOutput pairs old))) :=
  OrdinaryPadding.witnesses (framedWitnesses pairs old)

theorem framed_count_eq {n : Nat} (pairs : WordCircuits.Inputs n) (old : Formula (Fin n)) :
    EncodingBounds.modelCount (framedOutput pairs old).n (PalomarBridge.formula (framedOutput pairs old))=
      EncodingBounds.modelCount (FiniteCNF.formula n old).n (PalomarBridge.formula (FiniteCNF.formula n old)) :=
  Program.framed_count_eq (compile pairs).program old

theorem strict_framed_count_eq {n : Nat} (pairs : WordCircuits.Inputs n) (old : Formula (Fin n)) :
    EncodingBounds.modelCount (OrdinaryPadding.output (framedOutput pairs old)).n
      (PalomarBridge.formula (OrdinaryPadding.output (framedOutput pairs old)))=
      EncodingBounds.modelCount (FiniteCNF.formula n old).n (PalomarBridge.formula (FiniteCNF.formula n old))*2 := by
  rw [OrdinaryPadding.count_factor,framed_count_eq]

theorem framed_parameters {n : Nat} (pairs : WordCircuits.Inputs n) (old : Formula (Fin n)) :
    (framedOutput pairs old).n=n+helpers pairs.length ∧
    (framedOutput pairs old).clauses.length=old.length+clauses pairs.length ∧
    ((framedOutput pairs old).clauses.map List.length).sum=(old.map List.length).sum+occurrences pairs.length := by
  have native := FiniteCNF.formula_parameters (compile pairs).dimension (Program.framedRows (compile pairs).program old)
  have costs := Program.framed_parameters (compile pairs).program old
  have sizes := parameters pairs
  simp [framedOutput,native.1,native.2.1,native.2.2,costs.1,costs.2,
    sizes.1,sizes.2.2.2.1,sizes.2.2.2.2]

end NPFormal.ModularWords
