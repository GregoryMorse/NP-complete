import WidthGraphs
import SatILP
import SatCircuitCompiler
import MaxSatBridge
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.WitnessWidth

def cnf : Space :=
  ⟨satProblem,fun p => p.n,fun _ => WitnessEquiv.refl _⟩
def three : Space :=
  ⟨NumericRoutes.threeSatProblem,fun p => p.val.n,fun _ => WitnessEquiv.refl _⟩
def pb : Space :=
  ⟨PseudoBooleanBridge.problem,fun p => p.base.n,fun _ => WitnessEquiv.refl _⟩
def circuit : Space :=
  ⟨BooleanCircuitModel.problem,fun p => p.inputs,fun _ => WitnessEquiv.refl _⟩
def soft : Space :=
  ⟨MaxSatBridge.maxsatProblem,fun p => p.tape.n,fun _ => WitnessEquiv.refl _⟩
def weighted : Space :=
  ⟨MaxSatBridge.weightedProblem,fun p => p.tape.n,fun _ => WitnessEquiv.refl _⟩
def sum : Space :=
  ⟨NumericILP.sumProblem,fun p => p.n,fun _ => WitnessEquiv.refl _⟩
def bag : Space :=
  ⟨NumericILP.knapsackProblem,fun p => p.n,fun _ => WitnessEquiv.refl _⟩

def includeThree : Plan three cnf 0 :=
  Plan.exact TypedCNF.inclusion (fun _ => Nat.le_refl _)
def cnfILP : Plan cnf ilp 0 :=
  Plan.exact SatILP.sat (fun _ => Nat.le_refl _)
def threeILP : Plan three ilp 0 :=
  Plan.exact SatILP.three (fun _ => Nat.le_refl _)
def cnfPB : Plan cnf pb 0 :=
  Plan.exact ClausalPseudoBoolean.sat (fun _ => Nat.le_refl _)
def threePB : Plan three pb 0 :=
  Plan.exact ClausalPseudoBoolean.three (fun _ => Nat.le_refl _)
def pbILP : Plan pb ilp 0 :=
  Plan.exact PseudoBooleanBridge.toILP (fun _ => Nat.le_refl _)
def ilpPB : Plan ilp pb 0 :=
  Plan.exact PseudoBooleanBridge.fromILP (fun _ => Nat.le_refl _)
def cnfMax : Plan cnf soft 0 :=
  Plan.exact MaxSatBridge.sat (fun _ => Nat.le_refl _)
def threeMax : Plan three soft 0 :=
  Plan.exact MaxSatBridge.three (fun _ => Nat.le_refl _)
def cnfWeighted : Plan cnf weighted 0 :=
  Plan.exact MaxSatBridge.weightedSat (fun _ => Nat.le_refl _)
def threeWeighted : Plan three weighted 0 :=
  Plan.exact MaxSatBridge.weightedThree (fun _ => Nat.le_refl _)
def sumILP : Plan sum ilp 0 :=
  Plan.exact NumericILP.sumReduction (fun _ => Nat.le_refl _)
def bagILP : Plan bag ilp 0 :=
  Plan.exact NumericILP.knapsackReduction (fun _ => Nat.le_refl _)
def sumBag : Plan sum bag 0 :=
  Plan.exact NumericILP.sumToKnapsackReduction (fun _ => Nat.le_refl _)

theorem input_bound (p : CNF) : (SatCircuitCompiler.output p).inputs≤p.n := by
  unfold SatCircuitCompiler.output
  split
  · exact Nat.zero_le _
  · split <;> exact Nat.le_refl _

def cnfCircuit : Plan cnf circuit 0 := Plan.exact SatCircuitCompiler.reduction input_bound
def threeCircuit : Plan three circuit 0 := Plan.exact SatCircuitCompiler.three (fun p => input_bound p.val)

theorem three_full : three.Saturated := by
  apply Space.saturate three (fun n => ⟨⟨n,[]⟩,by simp⟩) (fun _ => rfl)
  intro n w
  exact (PalomarBridge.satisfied_iff_all ⟨n,[]⟩ w).mpr rfl

theorem cnf_full : cnf.Saturated := includeThree.inherit_full three_full
theorem pb_full : pb.Saturated := ilpPB.inherit_full ilp_full

def zeros (n : Nat) : NumericILP.SumInstance :=
  ⟨n,fun _ => 0,0,1,1,by decide,by decide,fun _ => by decide,by decide⟩

theorem sum_full : sum.Saturated := by
  apply Space.saturate _ zeros (fun _ => rfl)
  intro n w
  change NumericILP.sumTruth (zeros n) w=true
  simp [NumericILP.sumTruth,zeros,LinearPairs.naturalValue,List.map_const',List.sum_replicate_nat]

theorem bag_full : bag.Saturated := sumBag.inherit_full sum_full

end NPFormal.WitnessWidth
