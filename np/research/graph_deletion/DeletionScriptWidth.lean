import DeletionGateGrowth
import DeletionInlinePrefix
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionScriptWidth
open DeletionLogic GadgetSubstitution
open DeletionGateGrowth (inspection transport_apply)

def Narrow {n : Nat} (s : State n) : Prop :=
  ClauseCosts.width (GuardedPrograms.rows s.script)≤3

theorem init_small (n : Nat) : Narrow (init n) := by
  simp [Narrow,init,GuardedPrograms.rows,FunctionalBlocks.Program.rows,FunctionalBlocks.frame,
    BooleanCells.falseValue,BooleanCells.falseRows,ClauseCosts.width,substitute]

theorem add_small {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) (small : Narrow s) :
    Narrow (add s op a b) := by
  change ClauseCosts.width (FunctionalBlocks.frame (op.cell a b) (GuardedPrograms.rows s.script))≤3
  rw [FunctionalBlocks.frame,ClauseCosts.width_append,ClauseCosts.width_substitute,Nat.max_le]
  refine ⟨small,?_⟩
  cases op <;> simp [Gate.cell,BooleanCells.conj,BooleanCells.disj,BooleanCells.xor,
    BooleanCells.andRows,BooleanCells.orRows,BooleanCells.xorRows,ClauseCosts.width]

theorem memo_small {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) (small : Narrow s) :
    Narrow (memo s op a b).state := by
  unfold memo
  dsimp only
  refine inspection _ (fun r : Result s _ => Narrow r.state) _ _ ?_ ?_
  · intro _
    simp only [transport_apply]
    exact add_small s op _ _ small
  · intro _
    intro _
    simp only [transport_apply]
    exact small

theorem calculate_small {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) (small : Narrow s) :
    Narrow (calculate s op a b).state := by
  unfold calculate
  refine inspection _ (fun r : Result s _ => Narrow r.state) _ _ ?_ ?_
  · intro _
    simp only [transport_apply]
    exact memo_small s op a b small
  · intro _
    intro _
    simp only [transport_apply]
    exact small

theorem constrain_small {n : Nat} (s : State n) (rows : Formula (Fin s.N)) (small : Narrow s)
    (fit : ∀ r∈rows,r.length≤3) : Narrow (constrain s rows) := by
  change ClauseCosts.width (GuardedPrograms.rows s.script++rows)≤3
  rw [ClauseCosts.width_append,Nat.max_le]
  exact ⟨small,(ClauseCosts.width_le _ _).mpr fit⟩

theorem exclude_small {n : Nat} (s : State n) (a b : Wire s.N) (small : Narrow s) :
    Narrow (excludeBoth s a b) := by
  apply constrain_small s _ small
  intro row
  unfold guardRows
  split
  · simp
  · split
    · split <;> intro h <;> simp only [List.mem_singleton] at h <;> subst row <;> simp
    · split <;> intro h <;> simp only [List.mem_singleton] at h <;> subst row <;> simp

theorem prefix_small {n : Nat} (s : State n) (a b : Wire s.N) (small : Narrow s) :
    Narrow (DeletionInlinePrefix.prefixGate s a b).state := by
  exact add_small s .disj a b small

theorem plain_small {n : Nat} (s : State n) (row : List (Wire s.N)) (small : Narrow s) (fit : row.length≤3) :
    Narrow (DeletionInlinePrefix.plainRow s row).state :=
  constrain_small s [row] small (by simpa using fit)

theorem narrow_one {n : Nat} (s : State n) (row : List (Wire s.N)) (small : Narrow s) :
    Narrow (DeletionInlinePrefix.narrowRow s row).state := by
  match row with
  | [] => rw [DeletionInlinePrefix.narrowRow]; exact plain_small s [] small (by simp)
  | [a] => rw [DeletionInlinePrefix.narrowRow]; exact plain_small s [a] small (by simp)
  | [a,b] => rw [DeletionInlinePrefix.narrowRow]; exact plain_small s [a,b] small (by simp)
  | [a,b,c] => rw [DeletionInlinePrefix.narrowRow]; exact plain_small s [a,b,c] small (by simp)
  | a::b::c::d::rest =>
    let g := DeletionInlinePrefix.prefixGate s a b
    let tail := (c::d::rest).map g.kept.wire
    rw [DeletionInlinePrefix.narrowRow]
    exact narrow_one g.state (g.bit::tail) (prefix_small s a b small)
termination_by row.length
decreasing_by simp [tail]

theorem narrow_all {n : Nat} (s : State n) (rows : Formula (Fin s.N)) (small : Narrow s) :
    Narrow (DeletionInlinePrefix.narrowRows s rows).state := by
  match rows with
  | [] => rw [DeletionInlinePrefix.narrowRows]; exact small
  | row::rest =>
    let p := DeletionInlinePrefix.narrowRow s row
    rw [DeletionInlinePrefix.narrowRows]
    exact narrow_all p.state (DeletionInlinePrefix.carryRows p.keeps rest) (narrow_one s row small)
termination_by rows.length
decreasing_by simp [DeletionInlinePrefix.carryRows]

end NPFormal.DeletionScriptWidth
