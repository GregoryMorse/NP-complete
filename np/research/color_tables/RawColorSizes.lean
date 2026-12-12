import RawColorCNF
import NPFormal.FinitePairCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RawColorSizes
open RawColorWords RawColorCNF RawColorGates
open CircuitCosts (Cost zero orCost)

theorem complete_iff_count (p : Instance) :
    Complete p.graph ↔ (edges p).length=p.graph.n*(p.graph.n-1)/2 := by
  rw [←FinitePairCounts.pairs_length]
  constructor
  · intro full
    change ((PermutationMatrix.pairs p.graph.n).filter _).length=_
    apply congrArg List.length
    apply List.filter_eq_self.mpr
    rintro ⟨a,b⟩ inPairs
    exact full a b ((PermutationMatrix.mem_pairs _ a b).mp inPairs)
  · intro equal a b close
    have same : edges p=PermutationMatrix.pairs p.graph.n := List.filter_sublist.eq_of_length equal
    have member : (a,b)∈edges p := same ▸ (PermutationMatrix.mem_pairs _ a b).mpr close
    exact ((mem_edges p a b).mp member).2

def zeroDigits (k : Nat) : Nat :=
  ((List.finRange (bits k)).filter (fun i => !(k-1).testBit i.val)).length

theorem counted_zeros {A B : Type} (ix : List A) (f : A → B) (d : A → Bool) :
    ConstantComparison.zeros (ix.map (fun i => (f i,d i)))=(ix.filter (fun i => !d i)).length := by
  induction ix with
  | nil => rfl
  | cons i ix ih =>
    cases h : d i <;> simp [ConstantComparison.zeros,ih,h,Nat.add_comm]

theorem domain_zeros (p : Instance) (v : Fin p.graph.n) :
    ConstantComparison.zeros (domainPairs p v)=zeroDigits p.palette := by
  rw [domainPairs,counted_zeros,List.filter_reverse,List.length_reverse,zeroDigits]

def domainCost (k : Nat) : Cost :=
  ⟨bits k-1,3*(bits k-1)+zeroDigits k,7*(bits k-1)+2*zeroDigits k⟩

theorem domain_cost (p : Instance) (v : Fin p.graph.n) (narrow : Bool) :
    (domainJob p v).cost narrow=domainCost p.palette := by
  have size : (domainPairs p v).length=bits p.palette := by simp [domainPairs]
  simp only [domainJob,Job.cost,compareCost,domainCost,domain_zeros,size]

theorem edge_cost (p : Instance) (ab : Fin p.graph.n × Fin p.graph.n) (narrow : Bool) :
    (edgeJob p ab).cost narrow=edgeCost narrow (bits p.palette) := by
  simp [edgeJob,Job.cost]

def times (n : Nat) (c : Cost) : Cost :=
  ⟨n*c.helpers,n*c.clauses,n*c.occurrences⟩

theorem total_map {A : Type} {n : Nat} (narrow : Bool) (xs : List A) (job : A → Job n) (c : Cost)
    (cost : ∀ a,(job a).cost narrow=c) : total narrow (xs.map job)=times xs.length c := by
  induction xs with
  | nil => simp [total,times,zero]
  | cons a xs ih =>
    simp [total,cost,ih,times,TableScript.Cost.add,Nat.succ_mul,Nat.add_comm]

theorem total_append {n : Nat} (narrow : Bool) (left right : List (Job n)) :
    total narrow (left++right)=(total narrow left).add (total narrow right) := by
  induction left with
  | nil => simp [total,zero,TableScript.Cost.add]
  | cons a xs ih => simp [total,ih,TableScript.Cost.add,Nat.add_assoc]

def domainCount (p : Instance) : Nat := if useDomain p then p.graph.n else 0

theorem job_cost (p : Instance) (narrow : Bool) :
    total narrow (jobs p)=(times (domainCount p) (domainCost p.palette)).add
      (times (edges p).length (edgeCost narrow (bits p.palette))) := by
  rw [jobs,total_append,total_map narrow _ _ _ (fun ab => edge_cost p ab narrow)]
  cases h : useDomain p
  · simp [domainCount,h,total,times,zero]
  · simp [domainCount,h,total_map narrow _ _ _ (fun v => domain_cost p v narrow)]

def splits (narrow : Bool) (k : Nat) : Nat := if narrow then bits k-2 else 0

theorem live_parameters (p : Instance) (narrow : Bool) (positive : 0<p.palette) :
    let f := (live p narrow positive).target
    let b := bits p.palette
    let s := splits narrow p.palette
    let z := zeroDigits p.palette
    let d := domainCount p
    let e := (edges p).length
    f.n=dimension p+1+d*(b-1)+e*(b+1+s) ∧
      f.clauses.length=1+d*(3*(b-1)+z)+e*(5*b+2+3*s) ∧
      (f.clauses.map List.length).sum=1+d*(7*(b-1)+2*z)+e*(15*b+2+6*s) := by
  have reduction := live_shape p narrow positive
  dsimp only at reduction ⊢
  rw [job_cost] at reduction
  have vars (b s : Nat) : b+(1+s)=b+1+s := by omega
  have clauses (b s : Nat) : 4*b+(1+b+3*s)+1=5*b+2+3*s := by omega
  have lits (b s : Nat) : 12*b+(1+3*b+6*s)+1=15*b+2+6*s := by omega
  simp only [CircuitCosts.falseCost,TableScript.Cost.add,times,dimension,domainCost,edgeCost,xorCost,orCost,
    Nat.add_zero,vars,clauses,lits] at reduction
  simp only [splits,dimension]
  obtain ⟨n,m,l⟩ := reduction
  exact ⟨by omega,by omega,by omega⟩

end NPFormal.RawColorSizes
