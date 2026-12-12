import PartitionNumericCube
import NumericPrefixPortfolio
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionMixedPortfolio
open CliquePartitionWords (Instance problem)
open NumericPrefixPortfolio
open PartitionBinaryCNF (cap)

abbrev Key := PartitionNumericFrontier.Recipe

def head (p : Instance) (r : Key) : CheckedPrefix (Solutions problem p) :=
  fromTyped (PartitionNumericFrontier.cnfPrefix r) p

def choices : List (Plan Key) := plans PartitionNumericFrontier.recipes

theorem choice_count : choices.length=16 := rfl

theorem choice_member (r : Plan Key) : r∈choices :=
  (mem_plans PartitionNumericFrontier.recipes r).mpr (PartitionNumericFrontier.recipes_complete r.1)

def atEndpoint {Q : Problem} (p : Instance) (tail : Suffix Q) :
    Plan Key → Candidate (Solutions problem p) Q :=
  complete (head p) tail

def efficient {Q : Problem} (p : Instance) (tail : Suffix Q) : List (Plan Key) :=
  frontier PartitionNumericFrontier.recipes (head p) tail

def efficientMixed {Q : Problem} (p : Instance) (tail : Suffix Q) : List (Plan Key) :=
  mixedFrontier PartitionNumericFrontier.recipes (head p) tail

theorem efficient_spec {Q : Problem} (p : Instance) (tail : Suffix Q) (r : Plan Key) :
    r ∈ efficient p tail ↔
      ∀ a : Plan Key, FiniteRouteFrontier.strict tail.metrics (atEndpoint p tail a).instanceData
        (atEndpoint p tail r).instanceData=false := by
  have h := frontier_spec PartitionNumericFrontier.recipes (head p) tail r
  simpa only [efficient,atEndpoint,PartitionNumericFrontier.recipes_complete,true_and,true_implies] using h

theorem efficient_mixed_costs {Q : Problem} (p : Instance) (tail : Suffix Q) (v : List Nat) :
    (∃ r ∈ efficient p tail,tail.metrics.map (fun metric => metric (atEndpoint p tail r).instanceData)=v) ↔
      (∃ r ∈ efficientMixed p tail,tail.metrics.map (fun metric => metric (atEndpoint p tail r).instanceData)=v) :=
  mixed_frontier_costs PartitionNumericFrontier.recipes (head p) tail v

theorem efficient_mixed_covers {Q : Problem} (p : Instance) (tail : Suffix Q) (r : Plan Key) :
    ∃ choice ∈ efficientMixed p tail,FiniteRouteFrontier.weak tail.metrics
      (atEndpoint p tail choice).instanceData (atEndpoint p tail r).instanceData=true :=
  mixed_frontier_covers PartitionNumericFrontier.recipes (head p) tail r
    (PartitionNumericFrontier.recipes_complete r.1)

def allowedHeads (p : Instance) (requested : Option Nat) : List Key :=
  rawPrefixes PartitionNumericFrontier.recipes (fun k => (head p k).formula) requested

def efficientRaw (p : Instance) (requested : Option Nat) : List (Plan Key) :=
  frontier (allowedHeads p requested) (head p) partition

def efficientMixedRaw (p : Instance) (requested : Option Nat) : List (Plan Key) :=
  mixedFrontier (allowedHeads p requested) (head p) partition

theorem raw_domain (p : Instance) (requested : Option Nat) (r : Plan Key) :
    r∈plans (allowedHeads p requested) ↔
      allowed requested (PartitionOrientation.factor (atEndpoint p partition r).instanceData.n)=true := by
  change r∈plans (allowedHeads p requested) ↔
    allowed requested ((SatMixedRoutes.rawRoute r.2).factor (head p r.1).formula)=true
  simpa only [allowedHeads,PartitionNumericFrontier.recipes_complete,true_and] using
    (raw_members PartitionNumericFrontier.recipes (fun k => (head p k).formula) requested r)

theorem efficient_raw_spec (p : Instance) (requested : Option Nat) (r : Plan Key) :
    r ∈ efficientRaw p requested ↔
      allowed requested (PartitionOrientation.factor (atEndpoint p partition r).instanceData.n)=true ∧
      ∀ a : Plan Key, allowed requested (PartitionOrientation.factor (atEndpoint p partition a).instanceData.n)=true →
        FiniteRouteFrontier.strict partition.metrics (atEndpoint p partition a).instanceData
          (atEndpoint p partition r).instanceData=false := by
  simp only [efficientRaw,frontier,best_eq,FiniteRouteFrontier.after_nondominated,raw_domain,atEndpoint]

theorem efficient_raw_costs (p : Instance) (requested : Option Nat) (v : List Nat) :
    (∃ r ∈ efficientRaw p requested,
      partition.metrics.map (fun metric => metric (atEndpoint p partition r).instanceData)=v) ↔
      (∃ r ∈ efficientMixedRaw p requested,
        partition.metrics.map (fun metric => metric (atEndpoint p partition r).instanceData)=v) :=
  mixed_frontier_costs (allowedHeads p requested) (head p) partition v

theorem two_block_item_gap {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (r : Plan Key) :
    p.graph.n-1 < (atEndpoint p subsetSum r).instanceData.n := by
  have nfit : 2≤p.graph.n := two ▸ Nat.min_le_left _ _
  let pre := PartitionNumericFrontier.cnfPrefix r.1
  have base := PartitionBinaryMinima.exact_minimum p sign two complete (pre.map p) (pre.witnesses p)
  rcases r with ⟨key,recipe⟩
  cases recipe
  · change p.graph.n-1 < (pre.map p).n*2 + SatSubsetSum.m (pre.map p)*SatSubsetSum.q (pre.map p)
    omega
  · change p.graph.n-1 < SatMixedSum.size (pre.map p)
    have size := SatMixedSum.size_formula (pre.map p)
    omega

private theorem strict_of_first {T : Type} (metric : T → Nat) (others : List (T → Nat))
    (a b : T) (good : FiniteRouteFrontier.weak (metric::others) a b=true) (first : metric a<metric b) :
    FiniteRouteFrontier.strict (metric::others) a b=true := by
  simp only [FiniteRouteFrontier.strict,good,Bool.true_and,Bool.not_eq_true']
  cases reverse : FiniteRouteFrontier.weak (metric::others) b a with
  | false => rfl
  | true =>
    have bound : metric b≤metric a :=
      of_decide_eq_true (List.all_eq_true.mp reverse metric List.mem_cons_self)
    omega

theorem cube_beats_sum {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (r : Plan Key) :
    FiniteRouteFrontier.strict subsetSum.metrics (PartitionNumericCube.zeroSum (p.graph.n-1))
      (atEndpoint p subsetSum r).instanceData=true := by
  let c := atEndpoint p subsetSum r
  have weak := PartitionNumericCube.exact_sum_minimum sign two complete c.instanceData c.codecs
  exact strict_of_first (fun (t : NumericILP.SumInstance) => t.n) _ _ _ weak
    (two_block_item_gap sign two complete r)

theorem cube_beats_knapsack {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (r : Plan Key) :
    FiniteRouteFrontier.strict knapsack.metrics
      (NumericILP.sumToKnapsack (PartitionNumericCube.zeroSum (p.graph.n-1)))
      (atEndpoint p knapsack r).instanceData=true := by
  let c := atEndpoint p knapsack r
  have weak := PartitionNumericCube.exact_sack_minimum sign two complete c.instanceData c.codecs
  exact strict_of_first (fun (t : NumericILP.KnapsackInstance) => t.n) _ _ _ weak
    (two_block_item_gap sign two complete r)

end NPFormal.PartitionMixedPortfolio
