import DeletionFanScanInventory
import DeletionBitmapCoverGuard
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanScanGuard
open TightCoverBudget DeletionFan DeletionFanParser DeletionFanScanShape
open DeletionGreedyCliques (owner)

def resultCheck {m : Nat} (raw : Edges m) (budget : Nat) : Bool :=
  scanCheck raw budget && DeletionBitmapCoverGuard.check (proposedFan raw) budget

theorem result_check_agrees {m : Nat} (raw : Edges m) (loopless : ∀ v : Fin m, (v,v) ∉ raw)
    (budget : Nat) : resultCheck raw budget = checked raw budget (some (owner (base raw))) := by
  by_cases empty : base raw = []
  · simp [resultCheck,scanCheck,eligible,checked,empty]
  · have guard : DeletionBitmapCoverGuard.check (proposedFan raw) budget =
        DeletionCoverGuard.check (proposedFan raw) budget (some (owner (base raw))) :=
      DeletionBitmapCoverGuard.check_agrees (proposedFan raw) budget empty
    rw [resultCheck,scanCheck,guard,← shape_check_agrees raw loopless]
    simp only [eligible,checked,DeletionProductionViews.fanCheck,Bool.and_assoc] <;> rfl

/-- Reuse the raw witness equivalence with the executable scan and bitmap
    guard as its certificate producer. All raw slots stay in the word. -/
def scanWitnesses {m : Nat} (raw : Edges m) (loopless : ∀ v : Fin m, (v,v) ∉ raw)
    (budget : Nat) (accepted : resultCheck raw budget = true) (mode : Mode) :
    WitnessEquiv (DeletionFanRaw.RawWords raw mode budget)
      {w // covers (base raw) (fun i => w ((coreLabels raw).get i)) ∧ selectedCount w ≤ budget} :=
  witnesses raw budget (some (owner (base raw))) ((result_check_agrees raw loopless budget) ▸ accepted) mode

end NPFormal.DeletionFanScanGuard
