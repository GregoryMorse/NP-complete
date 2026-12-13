import SupportForest
import SupportTag
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open TableLabels
open ClauseTables (measure)

variable (p : Instance)
structure Alternative where
  domain : Fin p.n → List Nat
  unique : ∀ i,(domain i).Nodup
  tests : Tests p
  localScope : ∀ i,∀ t∈tests i,t.scope ⊆ scope p i
  simple : ∀ i,∀ t∈tests i,t.scope.Nodup

namespace Alternative
variable {p} (a : Alternative p)

def instanceOf : Instance :=
  ⟨p.n,a.domain,a.unique,(indices p).flatMap a.tests⟩

def same := ∀ w : Fin p.n → Nat,problem.valid p w ↔ problem.valid a.instanceOf w

theorem size : measure a.instanceOf=bill p a.domain a.tests := rfl

theorem keyLaw (i : Ix p) (t : Table p.n) (ht : t∈a.tests i) (w : Fin p.n → Nat) :
    key p i (word p w i) t.scope=t.scope.map w := by
  apply List.map_congr_left
  intro v hv
  rw [lookup p w i v (a.localScope i t ht hv)]
  rfl

variable (norm : HiddenTableLayout.Normalized p) (well : WellTyped p)
    (seed : Solutions problem p) (forest : Forest p) (equiv : a.same)
include norm well seed forest equiv

theorem containsValues (v : Fin p.n) : dom p (live p) v ⊆ a.domain v := by
  intro b hb
  obtain ⟨x,eq⟩ := valuesComplete p norm well seed forest v b hb
  rw [← eq]
  exact ((equiv x.val).mp x.property).1 v

theorem containsRows (i : Ix p) (x : List Nat) (hx : x∈live p i) :
    ∀ t∈a.tests i,check p i x t := by
  intro t ht
  obtain ⟨w,eq⟩ := complete p norm well seed forest i x hx
  rw [← eq,check,a.keyLaw i t ht w.val]
  exact ((equiv w.val).mp w.property).2 t
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,ht⟩)

/-- Complete assignment equivalence forces the local separation test.
    Splice a forbidden tuple at the root and support every other block.
    No test assigned to another block can be the reason it is rejected. -/
theorem separates (i : Ix p) : Faithful p i (a.tests i) := by
  refine ⟨a.localScope i,a.containsRows norm well seed forest equiv i,?_⟩
  intro x hx bad accepts
  obtain ⟨xs,g,all'⟩ := forest i
  obtain ⟨w,h,eq,mapped⟩ := extend p norm well seed i x hx g
  have candidate : problem.valid a.instanceOf w := by
    refine ⟨fun v => a.containsValues norm well seed forest equiv v (h v),?_⟩
    intro t ht
    obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp ht
    change t.scope.map w∈t.tuples
    have acceptWord : check p j (word p w j) t := by
      by_cases root : j=i
      · subst j
        rw [eq]
        exact accepts t mem
      exact a.containsRows norm well seed forest equiv j _ (mapped j (all' j root)) t mem
    unfold check at acceptWord
    rw [a.keyLaw j t mem w] at acceptWord
    exact acceptWord
  apply bad
  rw [← eq]
  exact ((equiv w).mpr candidate).2 _ (List.get_mem p.tables i)

theorem minimumCost (ad : ∀ i,Admissible p i (a.tests i)) :
    (measure (output p)).le (measure a.instanceOf) :=
  minimum p norm _ (a.containsValues norm well seed forest equiv) _
    (a.separates norm well seed forest equiv) ad

theorem binaryCost (binary : TableEndpoints.Binary p) :
    (measure (output p)).le (measure a.instanceOf) :=
  a.minimumCost norm well seed forest equiv (fun i =>
    binaryScopes p i (binary (tab p i) (List.get_mem p.tables i)) _
      (a.simple i) (a.separates norm well seed forest equiv i))

theorem divisionCost (binary : TableEndpoints.Binary p)
    (b : Instance) (x y : Solutions problem b) (ne : x≠y) :
    (measure (extra (output p))).le (together (measure a.instanceOf) (measure b)) :=
  strictMinimum p norm _ (a.containsValues norm well seed forest equiv) _
    (a.separates norm well seed forest equiv)
    (fun i => binaryScopes p i (binary (tab p i) (List.get_mem p.tables i)) _
      (a.simple i) (a.separates norm well seed forest equiv i)) b x y ne
end Alternative

end TableSupport
