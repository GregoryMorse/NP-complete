import NPFormal.CSP.TerminalOneHot
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotPrograms
open GadgetSubstitution FunctionalBlocks GuardedPrograms

def lift {n N : Nat} (script : Script n N) (inputs : List (List (Signed (Fin n)))) :
    List (List (Signed (Fin N))) :=
  inputs.map (List.map (liftLiteral script))

def good {n : Nat} (w : Fin n → Bool) (row : List (Signed (Fin n))) : Bool :=
  decide ((row.map (fun l => l.eval w)).count true=1)

theorem good_lift {n N : Nat} (script : Script n N) (inputs : List (List (Signed (Fin n))))
    (w : Fin n → Bool) :
    (lift script inputs).all (good (Program.eval (program script) w))=inputs.all (good w) := by
  simp [lift,good,List.all_map,List.map_map,Function.comp_def]
  rfl

theorem lift_uniform {n N h : Nat} (script : Script n N) (inputs : List (List (Signed (Fin n))))
    (uniform : ∀ row ∈ inputs,row.length=h) :
    ∀ row ∈ lift script inputs,row.length=h := by
  intro row mem
  obtain ⟨root,present,rfl⟩ := List.mem_map.mp mem
  simpa only [List.length_map] using uniform root present

def sequence {n : Nat} (inputs : List (List (Signed (Fin n)))) : PrefixClauses.Result n :=
  match inputs with
  | [] => ⟨n,.pure (.nil n)⟩
  | head::tail =>
    let first := TerminalOneHot.compile head
    let rest := sequence (lift first.script tail)
    ⟨rest.dimension,concat first.script rest.script⟩
termination_by inputs.length
decreasing_by simp [lift]

theorem valid_eq {n : Nat} (inputs : List (List (Signed (Fin n)))) (w : Fin n → Bool) :
    valid (sequence inputs).script w=inputs.all (good w) := by
  match inputs with
  | [] => rw [sequence]; rfl
  | head::tail =>
    let first := TerminalOneHot.compile head
    let next := lift first.script tail
    have remaining := valid_eq next (Program.eval (program first.script) w)
    rw [sequence]
    change valid (concat first.script (sequence next).script) w=_
    rw [concat_valid,remaining,good_lift,TerminalOneHot.compile_valid]
    rfl
termination_by inputs.length
decreasing_by simp_all [next,lift]

def clauses (h : Nat) : Nat :=
  if h≤3 then 1+h*(h-1)/2 else 4*h-8

def occurrences (h : Nat) : Nat :=
  if h≤3 then h+2*(h*(h-1)/2) else 9*h-18

theorem parameters {n : Nat} (h : Nat) (inputs : List (List (Signed (Fin n))))
    (uniform : ∀ row ∈ inputs,row.length=h) :
    let r := sequence inputs
    r.dimension=n+inputs.length*(h-3) ∧
      (rows r.script).length=inputs.length*clauses h ∧
      ((rows r.script).map List.length).sum=inputs.length*occurrences h ∧
      ClauseCosts.width (rows r.script)=if inputs.isEmpty then 0 else min h 3 := by
  match inputs with
  | [] => rw [sequence]; simp [rows,Program.rows,ClauseCosts.width]
  | head::tail =>
    let first := TerminalOneHot.compile head
    let next := lift first.script tail
    let rest := sequence next
    have headSize := uniform head (by simp)
    have right := parameters h next (lift_uniform first.script tail (fun row mem => uniform row (by simp [mem])))
    have left := TerminalOneHot.compile_shape head
    change first.dimension=n+(head.length-3) ∧ (rows first.script).length=clauses head.length ∧
      ((rows first.script).map List.length).sum=occurrences head.length ∧
      ClauseCosts.width (rows first.script)=min 3 head.length at left
    rw [headSize,Nat.min_comm 3 h] at left
    have nextSize : next.length=tail.length := by simp [next,lift]
    rw [sequence]
    change rest.dimension=_ ∧ (rows (concat first.script rest.script)).length=_ ∧
      ((rows (concat first.script rest.script)).map List.length).sum=_ ∧
      ClauseCosts.width (rows (concat first.script rest.script))=_
    dsimp only at right
    refine ⟨?_,?_,?_,?_⟩
    · rw [right.1,nextSize,left.1]
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rw [(concat_parameters first.script rest.script).1,left.2.1,right.2.1,nextSize]
      simp [Nat.add_mul,Nat.add_comm]
    · rw [(concat_parameters first.script rest.script).2,left.2.2.1,right.2.2.1,nextSize]
      simp [Nat.add_mul,Nat.add_comm]
    · rw [concat_width,left.2.2.2,right.2.2.2]
      cases next <;> simp
termination_by inputs.length
decreasing_by simp_all [next,lift]

end NPFormal.OneHotPrograms
