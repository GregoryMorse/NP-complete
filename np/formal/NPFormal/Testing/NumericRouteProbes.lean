import NPFormal.Numeric.NumericRoutes
import NPFormal.Numeric.PartitionPayloadAttainment
import Lean.Data.Json
set_option autoImplicit false

namespace NPFormal.NumericRouteProbes
open Lean NumericILP NumericRoutes ReductionRoute

structure View (P : Problem) where
  width : P.Instance → Nat
  accepts : (p : P.Instance) → (Fin (width p) → Bool) → Bool
  models : (p : P.Instance) → WitnessEquiv (Solutions P p) {w // accepts p w=true}
  data : P.Instance → Json
  samples : List P.Instance

def dataCNF (p : CNF) : Json :=
  Json.mkObj [("n",toJson p.n),("clauses",toJson (p.clauses.map (List.map (fun l =>
    let v := Int.ofNat (l.index.val+1)
    if l.positive then v else -v))))]

def cnfModels (p : CNF) :
    WitnessEquiv (Solutions satProblem p) {w // SatSubsetSum.satTruth p w=true} :=
  (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (PalomarBridge.satisfied_iff_all p)

def choiceCNF : CNF := ⟨2,[[⟨0,true⟩,⟨1,false⟩]]⟩

def sat : View satProblem where
  width p := p.n
  accepts := SatSubsetSum.satTruth
  models := cnfModels
  data := dataCNF
  samples := [⟨0,[]⟩,⟨0,[[]]⟩,choiceCNF]

def three : View threeSatProblem where
  width p := p.val.n
  accepts p := SatSubsetSum.satTruth p.val
  models p := cnfModels p.val
  data p := dataCNF p.val
  samples := [⟨⟨0,[]⟩,by simp⟩,⟨⟨0,[[]]⟩,by simp⟩,⟨choiceCNF,by
    intro row member
    change row ∈ [[(⟨0,true⟩ : Literal 2),⟨1,false⟩]] at member
    rw [List.mem_singleton.mp member]
    decide⟩]

def sum : View sumProblem where
  width p := p.n
  accepts := sumTruth
  models p := WitnessEquiv.refl (Solutions sumProblem p)
  data p := Json.mkObj [("items",toJson ((List.finRange p.n).map p.items)),
    ("target",toJson p.target),("bits",toJson [p.itemBits,p.targetBits])]
  samples := [SumFields.pack Fin.elim0 0,SumFields.pack Fin.elim0 1,
    SumFields.pack (fun i : Fin 2 => i.val) 1]

def partition : View PartitionSum.problem where
  width p := p.n
  accepts p := PartitionCore.truth p.items
  models p := WitnessEquiv.refl (Solutions PartitionSum.problem p)
  data p := Json.mkObj [("items",toJson ((List.finRange p.n).map p.items)),("bits",toJson p.itemBits)]
  samples := [PartitionPayload.decisionTrue,
    ⟨1,fun _ => 1,1,by decide,by decide,by decide⟩,
    ⟨4,fun _ => 1,1,by decide,by decide,by decide⟩]

def knapsack : View knapsackProblem where
  width p := p.n
  accepts := knapsackTruth
  models p := WitnessEquiv.refl (Solutions knapsackProblem p)
  data p := Json.mkObj [("weights",toJson ((List.finRange p.n).map p.weights)),
    ("profits",toJson ((List.finRange p.n).map p.profits)),("capacity",toJson p.capacity),
    ("goal",toJson p.goal),("bits",toJson [p.weightBits,p.profitBits,p.capacityBits,p.goalBits])]
  samples := [sumToKnapsack (SumFields.pack Fin.elim0 0),sumToKnapsack (SumFields.pack Fin.elim0 1),
    sumToKnapsack (SumFields.pack (fun i : Fin 2 => i.val) 1)]

def ilp : View BinaryILP.problem where
  width p := p.n
  accepts := ILPCountBounds.truth
  models p := WitnessEquiv.refl (Solutions BinaryILP.problem p)
  data p := Json.mkObj [("n",toJson p.n),
    ("matrix",toJson (p.rows.map (fun r => (List.finRange p.n).map r.coefficient))),
    ("rhs",toJson (p.rows.map BinaryILP.Row.rhs)),("bits",toJson [p.coefficientBits,p.rhsBits])]
  samples := [BinaryILP.trueInstance,BinaryILP.falseInstance,BinaryILP.pack 2 [⟨fun _ => 1,1⟩]]

private def rows {n m : Nat} (accepts : (Fin n → Bool) → Bool)
    (map : {w // accepts w=true} → Fin m → Bool) (samples : List (Fin (2^n))) :
    List (List Nat) :=
  samples.map (fun u =>
    let w := (BitCodes.equivalence n).decode u
    if h : accepts w=true then [u.val,BitCodes.encode m (map ⟨w,h⟩)] else [u.val])

def probe {P Q : Problem} (identifier : String) (route : Route P Q)
    (one : ∀ p,(factorTrace route p).prod=1) (source : View P) (target : View Q)
    (p : P.Instance) : Json :=
  let q := evaluate route p
  let e := ((source.models p).symm.trans (exactWitnesses route p (one p))).trans (target.models q)
  let sourceRows := rows (source.accepts p) (fun w => (e.encode w).val) (List.finRange _)
  let targetRows := if target.width q≤8 then
    rows (target.accepts q) (fun w => (e.decode w).val) (List.finRange _) else []
  Json.mkObj [("route",toJson identifier),("source",source.data p),("target",target.data q),
    ("factors",toJson (factorTrace route p)),("source_rows",toJson sourceRows),
    ("target_rows",toJson targetRows)]

def probes {P Q : Problem} (identifier : String) (route : Route P Q)
    (one : ∀ p,(factorTrace route p).prod=1) (source : View P) (target : View Q) : List Json :=
  source.samples.map (probe identifier route one source target)

end NPFormal.NumericRouteProbes
