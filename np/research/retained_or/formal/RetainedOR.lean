import HelperCapacity
import NPFormal.FiniteCNFSlices
import NPFormal.OrdinaryCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RetainedOR
open GadgetSubstitution RetainedCores

def Projection {k h : Nat} (rows : Formula (Fin (k+h))) : Prop :=
  ∀ ports : Fin k → Bool,
    (∃ helpers : Fin h → Bool,evaluate .cnf rows (Fin.addCases ports helpers)=true) ↔
      ∃ i,ports i=true

theorem zero_hot {k h : Nat} (rows : Formula (Fin (k+h))) (projection : Projection (k:=k) (h:=h) rows) :
    ZeroHot (FiniteCNFSlices.split rows) := by
  constructor
  · intro helpers
    cases result : MinimalCores.accepts zeroHolds (FiniteCNFSlices.split rows) helpers with
    | false => rfl
    | true =>
      change evaluate .cnf (FiniteCNFSlices.split rows) (Sum.elim (fun _ => false) helpers)=true at result
      rw [FiniteCNFSlices.split_truth] at result
      obtain ⟨_,bad⟩ := (projection (fun _ => false)).mp ⟨helpers,result⟩
      contradiction
  · intro port
    obtain ⟨helpers,lifts⟩ := (projection (fun i => i==port)).mpr ⟨port,by simp⟩
    refine ⟨helpers,?_⟩
    change evaluate .cnf (FiniteCNFSlices.split rows) (Sum.elim (fun i => i==port) helpers)=true
    rw [FiniteCNFSlices.split_truth]
    exact lifts

theorem arbitrary_cnf_bounds {k h : Nat} (large : 4≤k) (rows : Formula (Fin (k+h)))
    (projection : Projection (k:=k) (h:=h) rows) (width : ∀ row∈rows,row.length≤3) :
    k≤2*(h*h)+2*h ∧ k-2≤rows.length ∧ 3*k-6≤MinimalCNFSize.occurrences rows ∧
      (rows.length=k-2 → k-3≤h) := by
  let split := FiniteCNFSlices.split (b:=k) (h:=h) rows
  have ports := zero_hot rows projection
  have narrow : ∀ row∈split,row.length≤3 := by
    apply (ClauseCosts.width_le _ _).mp
    unfold split FiniteCNFSlices.split
    rw [ClauseCosts.width_substitute]
    exact (ClauseCosts.width_le _ _).mpr width
  have counts := FiniteCNFSlices.split_parameters (b:=k) (h:=h) rows
  have items := HelperCapacity.width_three large split ports narrow
  have costs := RetainedORSize.decision_minima large split ports narrow
  have rowCount : split.length=rows.length := counts.1
  have occurrences : MinimalCNFSize.occurrences split=MinimalCNFSize.occurrences rows := by
    unfold MinimalCNFSize.occurrences
    rw [counts.2]
  exact ⟨items,rowCount ▸ costs.1,occurrences ▸ costs.2,fun equal =>
    RetainedORSize.helper_at_decision_minima large split ports narrow (rowCount.trans equal)⟩

theorem projection_from_fibers {k h : Nat} (rows : Formula (Fin (k+h))) (factor : Nat)
    (positive : 0<factor)
    (fiber : ∀ ports : Fin k → Bool,
      WitnessEquiv {helpers : Fin h → Bool // evaluate .cnf rows (Fin.addCases ports helpers)=true}
        ({_i : Unit // ∃ j,ports j=true} × Fin factor)) :
    Projection (k:=k) (h:=h) rows := by
  intro ports
  constructor
  · rintro ⟨helper,valid⟩
    exact ((fiber ports).encode ⟨helper,valid⟩).1.property
  · intro good
    let lift := (fiber ports).decode (⟨(),good⟩,⟨0,positive⟩)
    exact ⟨lift.val,lift.property⟩

end NPFormal.RetainedOR
