import GuardedDecisionPrefix
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PairGuardCheck
open Complexity.SAT FlatCompiler GuardedDecisionPrefix

def paired (cs : Complexity.SAT.CNF) (a b : Complexity.SAT.Literal) : Bool :=
  decide ([negative a,negative b]∈cs ∨ [negative b,negative a]∈cs)

def guarded (cs : Complexity.SAT.CNF) : Complexity.SAT.Clause → Bool
  | [] => true
  | a::r => r.all (paired cs a) && guarded cs r

def check (f : NPFormal.CNF) : Bool :=
  let cs := PalomarBridge.formula f
  cs.all (fun r => decide (r.length≤3) || guarded cs r)

theorem pair_sound (a : Assignment) (cs : Complexity.SAT.CNF) (good : evalCNF a cs=true)
    (l r : Complexity.SAT.Literal) (known : paired cs l r=true) (hit : evalLiteral a l=true) :
    evalLiteral a r=false := by
  have pair := of_decide_eq_true known
  rcases pair with orig | flip
  · have row := List.all_eq_true.mp good _ orig
    change (evalLiteral a (negative l) || (evalLiteral a (negative r) || false))=true at row
    cases h : evalLiteral a r <;> simp [h,hit] at row ⊢
  · have row := List.all_eq_true.mp good _ flip
    change (evalLiteral a (negative r) || (evalLiteral a (negative l) || false))=true at row
    cases h : evalLiteral a r <;> simp [h,hit] at row ⊢

theorem clause_guard (a : Assignment) (cs : Complexity.SAT.CNF) (good : evalCNF a cs=true)
    (ls : Complexity.SAT.Clause) (known : guarded cs ls=true) : active a ls≤1 := by
  induction ls with
  | nil => exact Nat.zero_le _
  | cons l r ih =>
    change (r.all (paired cs l) && guarded cs r)=true at known
    obtain ⟨first,rest⟩ := by simpa only [Bool.and_eq_true] using known
    rw [active_cons]
    by_cases hit : evalLiteral a l=true
    · have allFalse (x : Complexity.SAT.Literal) (mem : x∈r) : evalLiteral a x=false :=
        pair_sound a cs good l x (List.all_eq_true.mp first x mem) hit
      have empty : active a r=0 := by
        unfold active
        rw [List.map_congr_left allFalse,List.map_const',List.count_replicate]
        simp
      simp [hit,empty]
    · simp [hit,ih rest]

theorem sound (f : NPFormal.CNF) (h : check f=true) : Guard f := by
  intro a good row found wide
  have both := List.all_eq_true.mp h row found
  have notShort : ¬ row.length≤3 := by omega
  simp only [decide_eq_false notShort,Bool.false_or] at both
  exact clause_guard a _ good row both

def certified : Problem where
  Instance := {f : NPFormal.CNF // check f=true}
  Witness f := satProblem.Witness f.val
  valid f := satProblem.valid f.val

def compile : ParsimoniousReduction certified NumericRoutes.threeSatProblem :=
  GuardedDecisionPrefix.reduction (⟨Subtype.val,fun _ => WitnessEquiv.refl _⟩ :
    ParsimoniousReduction certified satProblem) (fun f => sound f.val f.property)

end NPFormal.PairGuardCheck
