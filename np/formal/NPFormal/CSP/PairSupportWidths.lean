import NPFormal.GraphMap.GraphMapOneHotSupports
import NPFormal.CSP.MatchSupportCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PairSupportWidths
open GadgetSubstitution GuardedPrograms FunctionalBlocks MatchSupportCosts

def binary {n : Nat} : TableScript.Job n → Prop
  | .clause _ => True
  | .supports terms => ∀ row∈terms,row.2.length=1

theorem lift_binary {n N : Nat} (p : Program n N) (job : TableScript.Job n) (ok : binary job) :
    binary (TableScript.lift p job) := by
  cases job with
  | clause _ => trivial
  | supports choices =>
    intro row member
    obtain ⟨old,inSource,rfl⟩ := List.mem_map.mp member
    change (old.2.map (Program.liftLiteral p)).length=1
    simpa only [List.length_map] using ok old inSource

theorem chain_width {n : Nat} (term : TableSupports.Term n) (ok : term.2.length=1) :
    ClauseCosts.width (Program.rows (TableSupports.chain term.1 term.2).program)=3 := by
  rcases term with ⟨first,rest⟩
  obtain ⟨second,rfl⟩ := List.length_eq_one_iff.mp ok
  rw [TableSupports.chain]
  change ClauseCosts.width (Program.rows (Program.concat (.snoc (.nil n) (BooleanCells.conj first second))
    (TableSupports.chain (helper n 1 0) []).program))=3
  rw [TableSupports.chain]
  rfl

theorem support_group_width {n : Nat} (choices : List (TableSupports.Term n))
    (ok : ∀ row∈choices,row.2.length=1) :
    ClauseCosts.width (Program.rows (TableSupports.supports choices).program)=if choices.isEmpty then 0 else 3 := by
  match choices with
  | [] => rw [TableSupports.supports]; rfl
  | row::tail =>
    let first := TableSupports.chain row.1 row.2
    let next := tail.map (TableSupports.lifted first.program)
    have accept : ∀ row∈next,row.2.length=1 := by
      intro r includes
      obtain ⟨old,inside,rfl⟩ := List.mem_map.mp includes
      simpa only [TableSupports.lifted,List.length_map] using ok old (List.mem_cons_of_mem _ inside)
    have rest := support_group_width next accept
    have top := chain_width row (ok row List.mem_cons_self)
    rw [TableSupports.supports]
    change ClauseCosts.width (rows (prepend first.program (.pure (TableSupports.supports next).program)))=_
    rw [prepend_width,top]
    change max 3 (ClauseCosts.width (Program.rows (TableSupports.supports next).program))=3
    rw [rest]
    cases next <;> rfl
termination_by choices.length
decreasing_by simp_all [next]

def jobWidth {n : Nat} (widthThree : Bool) : TableScript.Job n → Nat
  | .clause row => cap widthThree row.length
  | .supports pairs =>
    if pairs.isEmpty then 0 else max 3 (cap widthThree pairs.length)

theorem width_lift {n N : Nat} (widthThree : Bool) (p : Program n N) (job : TableScript.Job n) :
    jobWidth widthThree (TableScript.lift p job)=jobWidth widthThree job := by
  cases job with
  | clause row => simp [jobWidth,TableScript.lift]
  | supports pairs => cases pairs <;> simp [jobWidth,TableScript.lift]

theorem emit_width {n : Nat} (widthThree : Bool) (job : TableScript.Job n) (ok : binary job) :
    ClauseCosts.width (rows (TableScript.emit widthThree job).script)=jobWidth widthThree job := by
  cases job with
  | clause row => exact PrefixClauses.emit_width widthThree row
  | supports pairs =>
    let r := TableSupports.supports pairs
    have selectors : r.literals.length=pairs.length := (TableSupports.support_shape pairs).1
    change ClauseCosts.width (rows (prepend r.program (PrefixClauses.emit widthThree r.literals).script))=_
    rw [prepend_width,show ClauseCosts.width (Program.rows r.program)=_ from support_group_width pairs ok,
      PrefixClauses.emit_width,selectors]
    cases pairs <;> simp [jobWidth,cap]

theorem compile_width {n : Nat} (widthThree : Bool) (jobs : List (TableScript.Job n))
    (ok : ∀ job∈jobs,binary job) :
    ClauseCosts.width (rows (TableScript.compile widthThree jobs).script)=
      (jobs.map (jobWidth widthThree)).foldr Nat.max 0 := by
  match jobs with
  | [] => rw [TableScript.compile]; rfl
  | head::tail =>
    let first := TableScript.emit widthThree head
    let next := tail.map (TableScript.lift (program first.script))
    have binaryNext : ∀ job∈next,binary job := by
      intro x mem
      obtain ⟨original,originalMem,rfl⟩ := List.mem_map.mp mem
      exact lift_binary _ _ (ok original (List.mem_cons_of_mem _ originalMem))
    have rest := compile_width widthThree next binaryNext
    rw [TableScript.compile]
    change ClauseCosts.width (rows (concat first.script (TableScript.compile widthThree next).script))=_
    rw [concat_width,emit_width widthThree head (ok head List.mem_cons_self),rest]
    simp [next,List.map_map,Function.comp_def,width_lift]
termination_by jobs.length
decreasing_by simp_all [next]

end NPFormal.PairSupportWidths
