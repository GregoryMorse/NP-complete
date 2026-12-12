import WalkLiveCNF
import NPFormal.TypedCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkWidth
open WalkWords WalkClauseRows WalkLiveCNF GadgetSubstitution GuardedPrograms

theorem tail_short (g : WalkWords.Instance) (cyclic : Bool) (i : Fin g.n) (eligible : eligible g cyclic i) :
    (tailTest g cyclic i eligible).length≤1 := by
  unfold tailTest
  split <;> simp

theorem test_width (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) :
    ∀ row∈tests g cyclic large,row.length≤3 := by
  intro row member
  simp only [tests,List.mem_append] at member
  rcases member with ((((suffix | duplicate) | adjacent) | root) | ending)
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp suffix
    simp
  · obtain ⟨⟨i,j⟩,_,atPos⟩ := List.mem_flatMap.mp duplicate
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp atPos
    simp
  · obtain ⟨i,_,atPos⟩ := List.mem_flatMap.mp adjacent
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp atPos
    simp
  · unfold rootTests at root
    split at root
    · obtain ⟨i,_,found⟩ := List.mem_flatMap.mp root
      obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp found
      simp
    · exact False.elim (List.not_mem_nil root)
  · obtain ⟨i,_,found⟩ := List.mem_flatMap.mp ending
    rcases List.mem_append.mp found with reversal | closure
    · obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp reversal
      simpa only [List.length_append,List.length_cons,List.length_nil] using
        Nat.add_le_add_left (tail_short g cyclic i.val i.property) 2
    · unfold closing at closure
      split at closure
      · obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp closure
        simpa only [List.length_append,List.length_cons,List.length_nil] using
          Nat.add_le_add_left (tail_short g cyclic i.val i.property) 2
      · exact False.elim (List.not_mem_nil closure)

theorem assertion_width (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) :
    ClauseCosts.width (assertions g cyclic large)≤3 := by
  apply (ClauseCosts.width_le _ _).mpr
  intro r found
  obtain ⟨row,member,rfl⟩ := List.mem_map.mp found
  rw [List.length_map]
  exact test_width g cyclic large row member

theorem domain_width (rows : List Nat) : (VariableOneHot.totalCost (fun _ => true) rows).width≤3 := by
  induction rows with
  | nil => decide
  | cons d rest ih =>
    change max (min 3 d) (VariableOneHot.totalCost (fun _ => true) rest).width≤3
    exact Nat.max_le.mpr ⟨Nat.min_le_left _ _,ih⟩

theorem narrow (g : WalkWords.Instance) (cyclic compact : Bool) (large : 2≤g.n) :
    ∀ row∈(output g cyclic true compact large).clauses,row.length≤3 := by
  have size := VariableOneHot.sequence_cost (counter true compact) (WalkDomains.exactlyOneRows g cyclic)
  have narrowDomains : ClauseCosts.width (rows (domains g cyclic true compact).script)≤3 := by
    rw [domains,size.2.2.2]
    exact domain_width _
  apply (ClauseCosts.width_le _ _).mp
  unfold ClauseCosts.width at narrowDomains ⊢
  rw [clause_tape,List.foldr_append]
  have bound := Nat.max_le.mpr ⟨narrowDomains,assertion_width g cyclic large⟩
  change (List.foldr max (ClauseCosts.width (assertions g cyclic large))
    ((rows (domains g cyclic true compact).script).map List.length))≤3
  have fold_max (xs : List Nat) (k : Nat) : xs.foldr max k=max (xs.foldr max 0) k := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons,ih,Nat.max_assoc]
  rw [fold_max]
  exact bound

def three (cyclic compact : Bool) : ParsimoniousReduction (liveProblem cyclic) NumericRoutes.threeSatProblem where
  map g := ⟨(reduction cyclic true compact).map g,narrow g.graph cyclic compact g.order⟩
  witnesses g := (reduction cyclic true compact).witnesses g

end NPFormal.WalkWidth
