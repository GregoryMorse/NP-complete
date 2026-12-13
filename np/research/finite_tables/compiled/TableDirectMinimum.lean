import TableCompiler
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

open CanonicalColumns FiniteRegions

variable {d : Nat}

def projection (t : Table d) (x : Fin d → Bool) := t.scope.map fun i => boolCode (x i)
def Realizes (ts : List (Table d)) :=
  ∀ x : Fin d → Bool,(∀ t∈ts,projection t x∈t.tuples) ↔ ∃ i,x i=true

/-- Some constraint must reject zero. It must see all ports, since flipping
    any single omitted bit would otherwise be undetectable. -/
theorem fullScope (ts : List (Table d)) (h : Realizes ts) :
    ∃ t∈ts,(∀ i,i∈t.scope) ∧ d≤t.scope.length ∧ 2^d-1≤t.tuples.length := by
  classical
  let zero := fun _ : Fin d => false
  have bad : ∃ t∈ts,projection t zero∉t.tuples := by
    apply Classical.byContradiction
    intro no
    obtain ⟨i,hi⟩ := (h zero).mp (fun t seen =>
      Classical.byContradiction fun reject => no ⟨t,seen,reject⟩)
    contradiction
  obtain ⟨t,seen,reject⟩ := bad
  have allPorts (i : Fin d) : i∈t.scope := by
    apply Classical.byContradiction
    intro missing
    let flip := FirstTrueStar.singleton i
    have same : projection t zero=projection t flip := by
      apply List.map_congr_left
      intro j hj
      have ne : j≠i := by intro e; subst j; contradiction
      simp [zero,flip,FirstTrueStar.singleton,beq_eq_false_iff_ne.mpr ne]
    exact reject (same.symm ▸ (h flip).mpr ⟨i,by simp [flip,FirstTrueStar.singleton]⟩ t seen)
  have size := (List.nodup_finRange d).length_le_of_subset (l₂:=t.scope) (fun i _ => allPorts i)
  rw [List.length_finRange] at size
  refine ⟨t,seen,allPorts,size,?_⟩
  let xs := (columns d).values.filter (· != zero)
  have len : (xs.map (projection t)).length=2^d-1 := by
    rw [List.length_map,show xs=_ from (List.Nodup.erase_eq_filter (columns d).nodup zero).symm,
      List.length_erase_of_mem ((columns d).complete zero),columns_length]
  have inject : Function.Injective (projection t) := by
    intro x y eq
    funext i
    exact boolCode_injective (List.map_inj_left.mp eq i (allPorts i))
  rw [← len]
  apply List.Nodup.length_le_of_subset (((columns d).nodup.filter _).map _
    (fun _ _ ne eq => ne (inject eq)))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  apply (h x).mpr _ t seen
  apply Classical.byContradiction
  intro no
  exact (bne_iff_ne.mp (List.mem_filter.mp hx).2)
    (funext fun i => Bool.eq_false_iff.mpr (fun hi => no ⟨i,hi⟩))

theorem forced (ts : List (Table d)) (h : Realizes ts) {c : Nat} (cap : ∀ t∈ts,t.scope.length≤c) :
    d≤c := by
  obtain ⟨t,seen,_,size,_⟩ := fullScope ts h
  exact Nat.le_trans size (cap t seen)

theorem oneCost {A : Type} (xs : List A) (f : A → Nat) (a : A) (seen : a∈xs) :
    f a≤mass xs f := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp seen with h|h
    · subst x; omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem directMinimum (ts : List (Table d)) (h : Realizes ts) :
    1≤ts.length ∧ d≤mass ts (fun t => t.scope.length) ∧
    2^d-1≤mass ts (fun t => t.tuples.length) ∧
    d*(2^d-1)≤mass ts (fun t => t.scope.length*t.tuples.length) := by
  obtain ⟨t,seen,_,scope,rows⟩ := fullScope ts h
  refine ⟨List.length_pos_of_mem seen,Nat.le_trans scope (oneCost ts (fun a => a.scope.length) t seen),
    Nat.le_trans rows (oneCost ts (fun a => a.tuples.length) t seen),
    Nat.le_trans (Nat.mul_le_mul scope rows) (oneCost ts (fun a => a.scope.length*a.tuples.length) t seen)⟩

variable {p : CNF} {c : Nat} (r : Rival p c)

abbrev Narrow (p : CNF) := (s : List (Literal p.n)) → List (Table s.length)

noncomputable def combined (b : Nat) (f : Narrow p) : Size :=
  let fixed := small p c
  let d := sum (width p c)
  let tuples := sum fun i => (entries (r i)).length
  ⟨p.n+b+(large p c).length,2*(p.n+b)+sum (fun i => (r i).labels),
   mass fixed (fun s => (f s).length)+d,
   mass fixed (fun s => mass (f s) (fun t => t.scope.length))+2*d,
   mass fixed (fun s => mass (f s) (fun t => t.tuples.length))+tuples,
   mass fixed (fun s => mass (f s) (fun t => t.scope.length*t.tuples.length))+2*tuples⟩

variable (f : Narrow p) (law : ∀ s∈small p c,Realizes (f s))
include law

theorem combine (b : Nat) (v : Size) (part : v.le (competitor r b)) :
    v.le (combined r b f) := by
  have count := mass_le (small p c) (fun _ => 1) (fun s => (f s).length)
    (fun s hs => (directMinimum _ (law s hs)).1)
  rw [mass_const,Nat.one_mul] at count
  have scopes := mass_le (small p c) List.length (fun s => mass (f s) (fun t => t.scope.length))
    (fun s hs => (directMinimum _ (law s hs)).2.1)
  have rows := mass_le (small p c) (fun s => 2^s.length-1)
    (fun s => mass (f s) (fun t => t.tuples.length))
    (fun s hs => (directMinimum _ (law s hs)).2.2.1)
  have cells := mass_le (small p c) (fun s => s.length*(2^s.length-1))
    (fun s => mass (f s) (fun t => t.scope.length*t.tuples.length))
    (fun s hs => (directMinimum _ (law s hs)).2.2.2)
  simp only [Size.le,combined,competitor,shape,mass] at *
  omega

theorem minimum (ok : Supports r) (b : Nat) :
    (measure (baseline p c 0).emit).le (combined r b f) :=
  combine r f law b _ (baseMinimum r ok (Nat.zero_le _))

theorem strictMinimum (ok : Supports r) (b : Nat) (strict : 0<b ∨ Multiple r) :
    ∃ choice : Bool,(measure (tagged p c choice).emit).le (combined r b f) := by
  obtain ⟨choice,part⟩ := frontier r ok b strict
  exact ⟨choice,combine r f law b _ part⟩

end ClauseTables
