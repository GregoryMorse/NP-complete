import NPFormal.ModularILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ModularILPCosts
open GadgetSubstitution MixedBlocks

structure Totals where
  addedBits : Nat := 0
  additions : Nat := 0
  comparisonGates : Nat := 0
  zeroChecks : Nat := 0
  clauseCount : Nat := 0
  clauseLiterals : Nat := 0
  prefixHelpers : Nat := 0

def totals {n : Nat} (three : Bool) : List (Piece n) → Totals
  | [] => {}
  | .clause row::rest =>
    let tail := totals three rest
    {tail with
      clauseCount := tail.clauseCount+1
      clauseLiterals := tail.clauseLiterals+row.length
      prefixHelpers := tail.prefixHelpers+PrefixClauses.extras three row}
  | .arithmetic w terms b _ _::rest =>
    let tail := totals three rest
    {tail with
      addedBits := tail.addedBits+w*(terms.length-1)
      additions := tail.additions+(terms.length-1)
      comparisonGates := tail.comparisonGates+(w-1)
      zeroChecks := tail.zeroChecks+ConstantComparison.zeroDigits w b}

theorem balances {n : Nat} (three : Bool) (pieces : List (Piece n))
    (proper : ∀ p∈pieces,ArithmeticDomain.Supported p) :
    (pieces.map (MixedBackend.helpers RowBackends.modular three)).sum+2*(totals three pieces).additions=
      3*(totals three pieces).addedBits+(totals three pieces).comparisonGates+(totals three pieces).prefixHelpers ∧
    (pieces.map (MixedBackend.clauses RowBackends.modular three)).sum+6*(totals three pieces).additions=
      10*(totals three pieces).addedBits+3*(totals three pieces).comparisonGates+
        (totals three pieces).zeroChecks+(totals three pieces).clauseCount+3*(totals three pieces).prefixHelpers ∧
    (pieces.map (MixedBackend.literals RowBackends.modular three)).sum+20*(totals three pieces).additions=
      30*(totals three pieces).addedBits+7*(totals three pieces).comparisonGates+
        2*(totals three pieces).zeroChecks+(totals three pieces).clauseLiterals+6*(totals three pieces).prefixHelpers := by
  induction pieces with
  | nil => simp [totals]
  | cons piece rest ih =>
    have later := ih (fun p member => proper p (List.mem_cons_of_mem _ member))
    have first := proper piece (List.mem_cons_self ..)
    cases piece with
    | clause row =>
      simp only [totals,List.map_cons,List.sum_cons,MixedBackend.helpers,MixedBackend.clauses,
        MixedBackend.literals,Nat.mul_add] at *
      omega
    | arithmetic w terms b small capacity =>
      have wide : 2≤w := first.1
      have prices := ModularWords.positive_parameters w wide
      have h : ModularWords.helpers w+2=3*w := by omega
      have m : ModularWords.clauses w+6=10*w := by omega
      have l : ModularWords.occurrences w+20=30*w := by omega
      have hq := congrArg (fun cost => cost*(terms.length-1)) h
      have mq := congrArg (fun cost => cost*(terms.length-1)) m
      have lq := congrArg (fun cost => cost*(terms.length-1)) l
      simp only [totals,List.map_cons,List.sum_cons,MixedBackend.helpers,MixedBackend.clauses,
        MixedBackend.literals,RowBackends.modular,RowBackends.seeded,WordBackends.modular,
        Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *
      omega

theorem addition_capacity {n : Nat} (three : Bool) (pieces : List (Piece n))
    (proper : ∀ p∈pieces,ArithmeticDomain.Supported p) :
    2*(totals three pieces).additions≤(totals three pieces).addedBits := by
  induction pieces with
  | nil => simp [totals]
  | cons piece rest ih =>
    have later := ih (fun p member => proper p (List.mem_cons_of_mem _ member))
    have first := proper piece (List.mem_cons_self ..)
    cases piece with
    | clause row => exact later
    | arithmetic w terms b small capacity =>
      have price := Nat.mul_le_mul_right (terms.length-1) first.1
      simp only [totals,Nat.mul_add]
      omega

theorem grouped_parameters (three : Bool) (p : BinaryILP.Instance)
    (regular : ClausalFrontend.anyImpossible p=false) :
    (ModularILP.output three p).n=p.n+HybridCompiler.constant (ILPFrontend.pieces true p)+
      (3*(totals three (ILPFrontend.pieces true p)).addedBits-2*(totals three (ILPFrontend.pieces true p)).additions)+
      (totals three (ILPFrontend.pieces true p)).comparisonGates+(totals three (ILPFrontend.pieces true p)).prefixHelpers ∧
    (ModularILP.output three p).clauses.length=HybridCompiler.constant (ILPFrontend.pieces true p)+
      (10*(totals three (ILPFrontend.pieces true p)).addedBits-6*(totals three (ILPFrontend.pieces true p)).additions)+
      3*(totals three (ILPFrontend.pieces true p)).comparisonGates+(totals three (ILPFrontend.pieces true p)).zeroChecks+
      (totals three (ILPFrontend.pieces true p)).clauseCount+3*(totals three (ILPFrontend.pieces true p)).prefixHelpers ∧
    ((ModularILP.output three p).clauses.map List.length).sum=HybridCompiler.constant (ILPFrontend.pieces true p)+
      (30*(totals three (ILPFrontend.pieces true p)).addedBits-20*(totals three (ILPFrontend.pieces true p)).additions)+
      7*(totals three (ILPFrontend.pieces true p)).comparisonGates+2*(totals three (ILPFrontend.pieces true p)).zeroChecks+
      (totals three (ILPFrontend.pieces true p)).clauseLiterals+6*(totals three (ILPFrontend.pieces true p)).prefixHelpers := by
  have sizes := ModularILP.regular_parameters three p regular
  have sums := balances three (ILPFrontend.pieces true p) (ArithmeticDomain.pieces_supported p)
  have enough := addition_capacity three (ILPFrontend.pieces true p) (ArithmeticDomain.pieces_supported p)
  omega

end NPFormal.ModularILPCosts
