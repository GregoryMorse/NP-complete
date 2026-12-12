import DeletionSignedRoutes
import NumericPrefixPortfolio
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionMixedPortfolio
open DeletionSignedRoutes (Request View requests)
open DeletionSignedCNF (SignedSource)
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind)
open DeletionFallbackCNF (Clean target)
open NumericPrefixPortfolio

def flatten {W : Type} : (narrow : Bool) → DeletionFallbackSelector.Candidate W (target narrow) → CheckedPrefix W
  | false, data => ⟨data.output,data.witnesses⟩
  | true, data => ⟨data.output.val,data.witnesses⟩

def prepare {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Int) (view : View kind es k) (r : Request) : CheckedPrefix (SignedSource kind es k) :=
  let prefer := fun _ : Unit => if r.useCover then view () else none
  let built := DeletionSignedCNF.compile kind es shape k prefer r.budget r.graph r.narrow
  flatten r.narrow built.candidate

def menu : List (Plan Request) := plans requests

theorem menu_size : menu.length=96 := rfl

theorem menu_member (r : Plan Request) : r∈menu :=
  (mem_plans requests r).mpr (DeletionSignedRoutes.request_member r.1)

def efficient {R W : Type} {Q : Problem} (keys : List R) (prepare : R → CheckedPrefix W)
    (suffix : Suffix Q) (mixedOnly : Bool) : List (Plan R) :=
  if mixedOnly then mixedFrontier keys prepare suffix else frontier keys prepare suffix

theorem exact_pareto {n : Nat} {Q : Problem} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Int) (view : View kind es k) (suffix : Suffix Q) (r : Plan Request) :
    r ∈ efficient requests (prepare kind es shape k view) suffix false ↔
      ∀ a : Plan Request,
        FiniteRouteFrontier.strict suffix.metrics (complete (prepare kind es shape k view) suffix a).instanceData
          (complete (prepare kind es shape k view) suffix r).instanceData=false := by
  simpa only [efficient,ite_false,Bool.false_eq_true,DeletionSignedRoutes.request_member,true_and,true_implies] using
    (frontier_spec requests (prepare kind es shape k view) suffix r)

theorem mixed_pareto_vectors {n : Nat} {Q : Problem} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Int) (view : View kind es k) (suffix : Suffix Q) (v : List Nat) :
    (∃ r ∈ efficient requests (prepare kind es shape k view) suffix false,
        suffix.metrics.map (fun f => f (complete (prepare kind es shape k view) suffix r).instanceData)=v) ↔
      (∃ r ∈ efficient requests (prepare kind es shape k view) suffix true,
        suffix.metrics.map (fun f => f (complete (prepare kind es shape k view) suffix r).instanceData)=v) :=
  mixed_frontier_costs requests (prepare kind es shape k view) suffix v

def rawKeys {R W : Type} (keys : List R) (prepare : R → CheckedPrefix W)
    (divisor : Option Nat) : List R :=
  rawPrefixes keys (fun r => (prepare r).formula) divisor

theorem raw_divisor_domain {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es)
    (k : Int) (view : View kind es k) (divisor : Option Nat) (r : Plan Request) :
    r ∈ plans (rawKeys requests (prepare kind es shape k view) divisor) ↔
      allowed divisor
        (PartitionOrientation.factor (complete (prepare kind es shape k view) partition r).instanceData.n)=true := by
  change _ ↔ allowed divisor ((SatMixedRoutes.rawRoute r.2).factor (prepare kind es shape k view r.1).formula)=true
  simpa only [rawKeys,DeletionSignedRoutes.request_member,true_and] using
    (raw_members requests (fun key => (prepare kind es shape k view key).formula) divisor r)

end NPFormal.DeletionMixedPortfolio
