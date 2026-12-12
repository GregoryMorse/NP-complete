import PartitionOneHotCNF
import PartitionBinaryMinima
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionOneHotCompare
open CliquePartitionWords PartitionBinaryCNF

theorem positive_rows (counter : Nat → Bool) (arities : List Nat) (unit : 1∈arities) :
    0<(VariableOneHot.totalCost counter arities).clauses := by
  induction arities with
  | nil => cases unit
  | cons d rest ih =>
    change 0<(VariableOneHot.blockCost counter d).clauses+(VariableOneHot.totalCost counter rest).clauses
    rcases List.mem_cons.mp unit with same | tail
    · subst d
      have h : (VariableOneHot.blockCost counter 1).clauses=1 := by
        unfold VariableOneHot.blockCost
        split <;> decide
      omega
    · have h := ih tail
      omega

theorem unit_row (n : Nat) (live : 0<n) (k : Nat) (palette : 0<k) :
    1∈(PartitionOneHotDomains.rows n k).map List.length := by
  let first : Fin n := ⟨0,live⟩
  have size : OneHotTables.lengths (PartitionOneHotDomains.table n k) first=1 := by
    change (List.range (min (first.val+1) k)).length=1
    rw [List.length_range]
    exact Nat.min_eq_left palette
  unfold PartitionOneHotDomains.rows
  rw [List.map_ofFn]
  apply List.mem_ofFn.mpr
  exact ⟨first,List.length_ofFn.trans size⟩

theorem live_has_clause (p : CliquePartitionWords.Instance) (narrow compact : Bool)
    (sign : 0≤p.bound) (live : 0<p.graph.n) (positive : 0<cap p) :
    0<(PartitionOneHotCNF.live p narrow compact sign).target.clauses.length := by
  have size := (PartitionOneHotCNF.live_costs p (cap p) narrow compact).2.1
  have base := positive_rows (PartitionOneHotCNF.counter narrow compact) _
    (unit_row p.graph.n live (cap p) positive)
  let r := PartitionOneHotCNF.script p (cap p) narrow compact
  have count := (FiniteCNF.formula_parameters r.dimension (GuardedPrograms.rows r.script)).2.1
  have enough : 0<(GuardedPrograms.rows r.script).length := by
    change 0<(GuardedPrograms.rows (PartitionOneHotCNF.script p (cap p) narrow compact).script).length
    omega
  exact Nat.lt_of_lt_of_eq enough count.symm

/-- The binary reference strictly improves the clause coordinate of either
    one-hot realization on complete two-block inputs at both SAT widths. -/
theorem binary_dominates (p : CliquePartitionWords.Instance) (narrow compact : Bool)
    (sign : 0≤p.bound) (two : cap p=2) (complete : PartitionBinaryPlan.nonedges p.graph=[])
    (hasEdge : edges p.graph≠[]) :
    let b := (build p narrow).target
    let a := (PartitionOneHotCNF.build p narrow compact).target
    b.n≤a.n ∧ b.clauses.length<a.clauses.length ∧
    (b.clauses.map List.length).sum≤(a.clauses.map List.length).sum ∧
    ClauseCosts.width b.clauses≤ClauseCosts.width a.clauses := by
  have enough : 2≤p.graph.n := two ▸ Nat.min_le_left _ _
  have live : 0<p.graph.n := by omega
  have positive : 0<cap p := by omega
  have nonempty : p.graph.n≠0 := by omega
  have h : (PartitionOneHotCNF.build p narrow compact).target=(PartitionOneHotCNF.live p narrow compact sign).target := by
    simp [PartitionOneHotCNF.build,Int.not_lt.mpr sign,nonempty,two,hasEdge]
  have least := PartitionBinaryMinima.exact_minimum p sign two complete _
    (PartitionOneHotCNF.build p narrow compact).witnesses
  dsimp only
  rw [PartitionBinaryMinima.two_blocks_attains p sign two complete narrow]
  refine ⟨least,?_,Nat.zero_le _,Nat.zero_le _⟩
  rw [h]
  exact live_has_clause p narrow compact sign live positive

end NPFormal.PartitionOneHotCompare
