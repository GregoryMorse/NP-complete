import SatMixedPrefix
import DominatingRouteMenu
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NumericPrefixPortfolio
open FiniteRouteFrontier
open SatMixedRoutes (Recipe)

abbrev Plan (R : Type) := R × Recipe

def plans {R : Type} (prefixes : List R) : List (Plan R) :=
  prefixes.flatMap (fun x => [(x,.uniform),(x,.mixed)])

def mixedPlans {R : Type} (prefixes : List R) : List (Plan R) :=
  prefixes.map (fun x => (x,.mixed))

theorem mem_plans {R : Type} (prefixes : List R) (r : Plan R) :
    r ∈ plans prefixes ↔ r.1∈prefixes := by
  obtain ⟨key,recipe⟩ := r
  constructor
  · intro h
    obtain ⟨x,found,belongs⟩ := List.mem_flatMap.mp h
    have same : key=x := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at belongs
      rcases belongs with same|same <;> exact congrArg Prod.fst same
    exact same ▸ found
  · intro h
    exact List.mem_flatMap.mpr ⟨key,h,by cases recipe <;> simp⟩

theorem contains_mixed {R : Type} (prefixes : List R) (a : Plan R) (ha : a ∈ mixedPlans prefixes) :
    a ∈ plans prefixes := by
  obtain ⟨key,found,rfl⟩ := List.mem_map.mp ha
  exact (mem_plans prefixes _).mpr found

theorem replace_uniform {R Y : Type} (prefixes : List R) (metrics : List (Y → Nat))
    (emit : Plan R → Y) (dominates : ∀ a,weak metrics (emit (a,.mixed)) (emit (a,.uniform))=true)
    (a : Plan R) (ha : a∈plans prefixes) :
    ∃ b ∈ mixedPlans prefixes,weak metrics (emit b) (emit a)=true := by
  obtain ⟨key,recipe⟩ := a
  refine ⟨(key,.mixed),List.mem_map.mpr ⟨key,(mem_plans prefixes _).mp ha,rfl⟩,?_⟩
  cases recipe
  · exact dominates key
  · exact weak_refl metrics _

/-- Candidate tapes are emitted before comparisons, and shared across them. -/
def best {R Y : Type} (metrics : List (Y → Nat)) (emit : R → Y) (menu : List R) : List R :=
  let completed := menu.map (fun r => (r,emit r))
  (after metrics Prod.snd completed).map Prod.fst

theorem best_eq {R Y : Type} (metrics : List (Y → Nat)) (emit : R → Y) (menu : List R) :
    best metrics emit menu=after metrics emit menu := by
  simp [best,after,frontier,strict,weak,List.filter_map,List.map_map,List.any_map,Function.comp_def]

theorem mixed_same_vectors {R Y : Type} (prefixes : List R) (metrics : List (Y → Nat))
    (emit : Plan R → Y) (dominates : ∀ a,weak metrics (emit (a,.mixed)) (emit (a,.uniform))=true)
    (v : List Nat) :
    (∃ r ∈ best metrics emit (plans prefixes),metrics.map (fun f => f (emit r))=v) ↔
      (∃ r ∈ best metrics emit (mixedPlans prefixes),metrics.map (fun f => f (emit r))=v) := by
  simp only [best_eq]
  exact DominatingRouteMenu.same_frontier_costs metrics emit _ _ (contains_mixed prefixes)
    (replace_uniform prefixes metrics emit dominates) v

theorem mixed_covers {R Y : Type} (prefixes : List R) (metrics : List (Y → Nat))
    (emit : Plan R → Y) (dominates : ∀ a,weak metrics (emit (a,.mixed)) (emit (a,.uniform))=true)
    (a : Plan R) (ha : a.1∈prefixes) :
    ∃ r ∈ best metrics emit (mixedPlans prefixes),weak metrics (emit r) (emit a)=true := by
  rw [best_eq]
  exact DominatingRouteMenu.reduced_covers metrics emit _ _
    (replace_uniform prefixes metrics emit dominates) a ((mem_plans prefixes a).mpr ha)

theorem mixed_members {R Y : Type} (prefixes : List R) (metrics : List (Y → Nat))
    (emit : Plan R → Y) (dominates : ∀ a,weak metrics (emit (a,.mixed)) (emit (a,.uniform))=true)
    (a : Plan R) : a∈best metrics emit (mixedPlans prefixes) ↔
      a∈mixedPlans prefixes ∧ a∈best metrics emit (plans prefixes) := by
  simp only [best_eq]
  exact DominatingRouteMenu.reduced_iff metrics emit _ _ (contains_mixed prefixes)
    (replace_uniform prefixes metrics emit dominates) a

/-- Abstract over prefix discovery. This type also permits prefixes checked
    dynamically on just the given source instance. -/
structure CheckedPrefix (W : Type) where
  formula : CNF
  codecs : WitnessEquiv W (Solutions satProblem formula)

structure Candidate (W : Type) (Q : Problem) where
  instanceData : Q.Instance
  codecs : WitnessEquiv W (Solutions Q instanceData)

def fromTyped {P : Problem} (route : ParsimoniousReduction P satProblem) (p : P.Instance) :
    CheckedPrefix (Solutions P p) :=
  ⟨route.map p,route.witnesses p⟩

def withSuffix {W : Type} {Q : Problem} (p : CheckedPrefix W) (tail : ParsimoniousReduction satProblem Q) :
    Candidate W Q :=
  ⟨tail.map p.formula,p.codecs.trans (tail.witnesses p.formula)⟩

def oriented {W : Type} (c : Candidate W PartitionSum.problem) :
    WitnessEquiv (W × Fin (PartitionOrientation.factor c.instanceData.n))
      (Solutions PartitionOrientation.problem c.instanceData) :=
  (c.codecs.product (WitnessEquiv.refl _)).trans (PartitionOrientation.witnesses c.instanceData.items)

theorem oriented_count {W : Type} (c : Candidate W PartitionSum.problem) (original : Enumeration W) :
    CountCubes.count (PartitionCore.raw c.instanceData.items)=
      original.values.length*PartitionOrientation.factor c.instanceData.n := by
  have h := PartitionCore.count_of_equiv (PartitionCore.raw c.instanceData.items)
    (oriented c) (original.product (finEnumeration _))
  simpa only [Enumeration.product_length,finEnumeration,List.length_finRange] using h

theorem oriented_recovers {W : Type} (c : Candidate W PartitionSum.problem) (original : Enumeration W) :
    CountCubes.count (PartitionCore.raw c.instanceData.items)/PartitionOrientation.factor c.instanceData.n=
      original.values.length := by
  rw [oriented_count c original]
  exact Nat.mul_div_cancel _ (PartitionOrientation.factor_positive _)

theorem partition_empty_iff (s : NumericILP.SumInstance) :
    (PartitionPolicy.output s).n=0 ↔ s.n=0 ∧ s.target=0 := by
  rw [(PartitionVectors.parameters s).1]
  unfold PartitionVectors.vector
  split
  · rename_i special
    change 7=0 ↔ _
    have h := special.1
    omega
  · unfold PartitionVectors.baseVector
    split
    · rename_i large
      change 1=0 ↔ _
      constructor
      · omega
      · rintro ⟨_,h⟩
        omega
    · split
      · rename_i empty
        exact ⟨fun _ => empty,fun _ => rfl⟩
      · rename_i notEmpty
        change PartitionVectors.expandedN s=0 ↔ _
        unfold PartitionVectors.expandedN PartitionVectors.shapeN
        split
        · omega
        · split <;> omega

theorem factor_same (p : CNF) :
    (SatMixedRoutes.rawRoute .mixed).factor p=(SatMixedRoutes.rawRoute .uniform).factor p := by
  change PartitionOrientation.factor ((SatMixedRoutes.toPartition .mixed).map p).n=
    PartitionOrientation.factor ((SatMixedRoutes.toPartition .uniform).map p).n
  rw [SatMixedRoutes.partition_map,SatMixedRoutes.partition_map,SatMixedRoutes.mix_map,SatMixedRoutes.uniform_map]
  by_cases vars : 0<p.n
  · by_cases clauses : p.clauses=[]
    · rw [(PartitionVectors.parameters _).1,(PartitionVectors.parameters _).1,
        SatMixedPartitionBoundaries.no_clause_vectors p clauses]
    · have a : (PartitionPolicy.output (SatMixedSum.output p)).n≠0 := by
        intro empty
        have h : SatMixedSum.size p=0 := ((partition_empty_iff _).mp empty).1
        rw [SatMixedSum.size_formula] at h
        omega
      have b : (PartitionPolicy.output (SatSubsetSum.output p)).n≠0 := by
        intro empty
        have h : SatSubsetSum.size p=0 := ((partition_empty_iff _).mp empty).1
        unfold SatSubsetSum.size at h
        omega
      simp [PartitionOrientation.factor,a,b]
  · rw [(PartitionVectors.parameters _).1,(PartitionVectors.parameters _).1,
      SatMixedPartitionBoundaries.no_var_vectors p (by omega)]

def allowed (requested : Option Nat) (actual : Nat) : Bool :=
  match requested with
  | none => true
  | some d => actual == d

def rawPrefixes {R : Type} (prefixes : List R) (formula : R → CNF) (requested : Option Nat) : List R :=
  prefixes.filter (fun key => allowed requested ((SatMixedRoutes.rawRoute .mixed).factor (formula key)))

theorem raw_members {R : Type} (prefixes : List R) (formula : R → CNF) (requested : Option Nat) (r : Plan R) :
    r ∈ plans (rawPrefixes prefixes formula requested) ↔
      r.1 ∈ prefixes ∧ allowed requested ((SatMixedRoutes.rawRoute r.2).factor (formula r.1))=true := by
  rw [mem_plans,rawPrefixes,List.mem_filter]
  obtain ⟨key,recipe⟩ := r
  cases recipe
  · rw [factor_same]
  · rfl

structure Suffix (Q : Problem) where
  route : Recipe → ParsimoniousReduction satProblem Q
  metrics : List (Q.Instance → Nat)
  dominates : ∀ p,weak metrics ((route .mixed).map p) ((route .uniform).map p)=true

def subsetSum : Suffix NumericILP.sumProblem :=
  ⟨SatMixedRoutes.subsetSum,SatMixedRoutes.sumMetrics,SatMixedRoutes.sum_order⟩

def knapsack : Suffix NumericILP.knapsackProblem :=
  ⟨SatMixedRoutes.toKnapsack,SatMixedRoutes.sackMetrics,SatMixedRoutes.sack_order⟩

def partition : Suffix PartitionSum.problem :=
  ⟨SatMixedRoutes.toPartition,SatMixedRoutes.partMetrics,SatMixedPartitionBoundaries.partition_order_all⟩

def complete {R W : Type} {Q : Problem} (head : R → CheckedPrefix W) (tail : Suffix Q)
    (r : Plan R) : Candidate W Q :=
  withSuffix (head r.1) (tail.route r.2)

def frontier {R W : Type} {Q : Problem} (prefixes : List R) (head : R → CheckedPrefix W)
    (tail : Suffix Q) : List (Plan R) :=
  best tail.metrics (fun r => (complete head tail r).instanceData) (plans prefixes)

def mixedFrontier {R W : Type} {Q : Problem} (prefixes : List R) (head : R → CheckedPrefix W)
    (tail : Suffix Q) : List (Plan R) :=
  best tail.metrics (fun r => (complete head tail r).instanceData) (mixedPlans prefixes)

theorem frontier_spec {R W : Type} {Q : Problem} (prefixes : List R) (head : R → CheckedPrefix W)
    (tail : Suffix Q) (r : Plan R) :
    r ∈ frontier prefixes head tail ↔ r.1∈prefixes ∧ ∀ a : Plan R, a.1∈prefixes →
      strict tail.metrics (complete head tail a).instanceData (complete head tail r).instanceData=false := by
  simp only [frontier,best_eq,after_nondominated,mem_plans]

theorem mixed_frontier_costs {R W : Type} {Q : Problem} (prefixes : List R) (head : R → CheckedPrefix W)
    (tail : Suffix Q) (cost : List Nat) :
    (∃ r ∈ frontier prefixes head tail,tail.metrics.map (fun f => f (complete head tail r).instanceData)=cost) ↔
      (∃ r ∈ mixedFrontier prefixes head tail,
        tail.metrics.map (fun f => f (complete head tail r).instanceData)=cost) :=
  mixed_same_vectors prefixes tail.metrics (fun r => (complete head tail r).instanceData)
    (fun key => tail.dominates (head key).formula) cost

theorem mixed_frontier_covers {R W : Type} {Q : Problem} (prefixes : List R) (head : R → CheckedPrefix W)
    (tail : Suffix Q) (r : Plan R) (present : r.1∈prefixes) :
    ∃ choice ∈ mixedFrontier prefixes head tail,
      weak tail.metrics (complete head tail choice).instanceData (complete head tail r).instanceData=true :=
  mixed_covers prefixes tail.metrics (fun r => (complete head tail r).instanceData)
    (fun key => tail.dominates (head key).formula) r present

end NPFormal.NumericPrefixPortfolio
