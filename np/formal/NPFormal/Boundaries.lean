import NPFormal.CoverChecker
import NPFormal.EncodingBounds
namespace NPFormal.Boundaries
open CoverChecker

def toy : Kills := fun c u => c == u

theorem split_refutation : check toy (fun _ => 0) [0,1] 1 0 [0,1]
    (.split 0 .exhausted (.missing 0)) = true := by decide

theorem forged_capacity_rejected : check toy (fun _ => 0) [0,1] 1 0 [0,1]
    (.capacity 0) = false := by decide

theorem forged_missing_rejected : check toy (fun _ => 0) [0,1] 1 0 [0,1]
    (.missing 0) = false := by decide

theorem empty_rows_not_refuted : check toy (fun _ => 0) [] 0 0 [] .exhausted = false := by decide

theorem weighted_missing : check toy (fun _ => 2) [0] 1 1 [0] (.missing 0) = true := by decide

theorem affordable_missing_rejected : check toy (fun _ => 2) [0] 1 2 [0] (.missing 0) = false := by decide

theorem repeated_rows_guard : check toy (fun _ => 0) [0] 1 0 [0,0] (.capacity 1) = false := by decide

theorem zero_budget_nonempty : check toy (fun _ => 0) [0] 0 0 [0] .exhausted = true := by decide

end NPFormal.Boundaries
