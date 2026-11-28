import NPFormal.CSP.OneHotPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.VariableOneHot
open GadgetSubstitution FunctionalBlocks GuardedPrograms

/-- Compile the same local relation with separate choices for the block formats. -/
def block {n : Nat} (counter : Nat → Bool) (lits : List (Signed (Fin n))) : PrefixClauses.Result n :=
  if counter lits.length then TerminalOneHot.compile lits else TerminalOneHot.raw lits

theorem block_valid {n : Nat} (counter : Nat → Bool) (lits : List (Signed (Fin n))) (w : Fin n → Bool) :
    valid (block counter lits).script w=OneHotPrograms.good w lits := by
  by_cases flag : counter lits.length = true
  · rw [block,ite_eq_left flag]
    exact TerminalOneHot.compile_valid lits w
  · rw [block,ite_eq_right flag]
    exact TerminalOneHot.raw_valid lits w

def sequence {n : Nat} (counter : Nat → Bool) (inputs : List (List (Signed (Fin n)))) : PrefixClauses.Result n :=
  match inputs with
  | [] => ⟨n,.pure (.nil n)⟩
  | head::tail =>
    let first := block counter head
    let rest := sequence counter (OneHotPrograms.lift first.script tail)
    ⟨rest.dimension,concat first.script rest.script⟩
termination_by inputs.length
decreasing_by simp [OneHotPrograms.lift]

theorem valid_eq {n : Nat} (counter : Nat → Bool) (inputs : List (List (Signed (Fin n)))) (w : Fin n → Bool) :
    valid (sequence counter inputs).script w=inputs.all (OneHotPrograms.good w) := by
  match inputs with
  | [] => rw [sequence]; rfl
  | head::tail =>
    let first := block counter head
    let next := OneHotPrograms.lift first.script tail
    have remaining := valid_eq counter next (Program.eval (program first.script) w)
    rw [sequence]
    change valid (concat first.script (sequence counter next).script) w=_
    rw [concat_valid,remaining,OneHotPrograms.good_lift,block_valid]
    rfl
termination_by inputs.length
decreasing_by simp_all [next,OneHotPrograms.lift]

structure Cost where
  helpers : Nat
  clauses : Nat
  occurrences : Nat
  width : Nat
  deriving DecidableEq

def Cost.add (a b : Cost) : Cost :=
  ⟨a.helpers+b.helpers,a.clauses+b.clauses,a.occurrences+b.occurrences,max a.width b.width⟩

def blockCost (counter : Nat → Bool) (d : Nat) : Cost :=
  if counter d then ⟨d-3,OneHotPrograms.clauses d,OneHotPrograms.occurrences d,min 3 d⟩
  else ⟨0,1+d*(d-1)/2,d+2*(d*(d-1)/2),d⟩

def totalCost (counter : Nat → Bool) (lengths : List Nat) : Cost :=
  (lengths.map (blockCost counter)).foldr Cost.add ⟨0,0,0,0⟩

def HasCost {n : Nat} (script : PrefixClauses.Result n) (cost : Cost) : Prop :=
  script.dimension=n+cost.helpers ∧ (rows script.script).length=cost.clauses ∧
    ((rows script.script).map List.length).sum=cost.occurrences ∧ ClauseCosts.width (rows script.script)=cost.width

theorem block_cost {n : Nat} (counter : Nat → Bool) (lits : List (Signed (Fin n))) :
    HasCost (block counter lits) (blockCost counter lits.length) := by
  unfold block blockCost
  split
  · exact TerminalOneHot.compile_shape lits
  · have sizeSeq := TerminalOneHot.raw_lengths lits
    have count := congrArg List.length sizeSeq
    have occ := congrArg List.sum sizeSeq
    simp only [List.length_map,List.length_cons,List.length_replicate] at count
    simp only [List.sum_cons,List.sum_replicate_nat] at occ
    exact ⟨(Nat.add_zero _).symm,by rw [count,Nat.add_comm],
      by rw [occ,Nat.mul_comm (lits.length*(lits.length-1)/2) 2],TerminalOneHot.raw_width lits⟩

theorem lift_lengths {n N : Nat} (s : Script n N) (inputs : List (List (Signed (Fin n)))) :
    (OneHotPrograms.lift s inputs).map List.length=inputs.map List.length := by
  simp [OneHotPrograms.lift,List.map_map,Function.comp_def]

theorem sequence_cost {n : Nat} (counter : Nat → Bool) (inputs : List (List (Signed (Fin n)))) :
    HasCost (sequence counter inputs) (totalCost counter (inputs.map List.length)) := by
  match inputs with
  | [] => rw [sequence]; simp [HasCost,totalCost,rows,Program.rows,ClauseCosts.width]
  | head::tail =>
    let first := block counter head
    let next := OneHotPrograms.lift first.script tail
    let rest := sequence counter next
    have a := block_cost counter head
    have b := sequence_cost counter next
    have same := lift_lengths first.script tail
    change HasCost rest (totalCost counter (next.map List.length)) at b
    rw [show next.map List.length=tail.map List.length from same] at b
    rw [sequence]
    change HasCost ⟨rest.dimension,concat first.script rest.script⟩
      ((blockCost counter head.length).add (totalCost counter (tail.map List.length)))
    rcases a with ⟨av,ac,al,aw⟩
    rcases b with ⟨bv,bc,bl,bw⟩
    exact ⟨by rw [bv,av]; exact Nat.add_assoc _ _ _,
      by rw [(concat_parameters first.script rest.script).1,ac,bc]; rfl,
      by rw [(concat_parameters first.script rest.script).2,al,bl]; rfl,
      by rw [concat_width,aw,bw]; rfl⟩
termination_by inputs.length
decreasing_by simp_all [next,OneHotPrograms.lift]

end NPFormal.VariableOneHot
