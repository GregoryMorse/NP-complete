import SupportLocal
import TableDirectMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open TableLabels
open ClauseTables (measure Size oneCost)

variable (p : Instance)

abbrev Tests := Ix p → List (Table p.n)

def terms (s : Data p) : Tests p := fun i =>
  if active p s i then [relation p s i] else []

theorem concatenated (s : Data p) : (emit p s).tables=(indices p).flatMap (terms p s) := by
  change (((indices p).filter (active p s)).map (relation p s))=(indices p).flatMap (terms p s)
  induction indices p with
  | nil => rfl
  | cons i xs ih => cases h : active p s i <;> simp [terms,h,ih]

theorem realize (norm : HiddenTableLayout.Normalized p)
    (s : Data p) (path : History p s) (i : Ix p) :
    Faithful p i (terms p s i) ∧ Admissible p i (terms p s i) := by
  have nd := (norm _ (List.get_mem p.tables i)).2.1
  unfold terms
  cases h : active p s i with
  | false =>
    have all' : full (base p (live p)) (tab p i)=true := by
      cases eq : full (base p (live p)) (tab p i)
      · have kept := active_mono p norm (s:=live p) (Network.least _ path) i (by
          unfold active; exact congrArg Bool.not eq)
        rw [h] at kept
        contradiction
      rfl
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨⟨by simp,by simp,?_⟩,Or.inr (by simp)⟩
    exact fun x hx bad => (bad ((full_iff (base p (live p)) (tab p i) nd).mp all' x hx)).elim
  | true =>
    simp only [ite_true,List.forall_mem_singleton]
    have same : (relation p s i).scope ⊆ scope p i := fun _ h => h
    refine ⟨⟨fun _ ht => List.mem_singleton.mp ht ▸ same,?_,?_⟩,
      Or.inr (by simp [relation])⟩
    · intro x hx t ht
      obtain rfl := List.mem_singleton.mp ht
      change key p i x (scope p i)∈s i
      rw [restore p i norm x ((norm _ (List.get_mem p.tables i)).2.2 x
        (contained p _ (computed p) i hx))]
      exact Network.least _ path i hx
    · intro x hx bad all'
      have hit : key p i x (scope p i)∈s i := all' _ (List.mem_singleton.mpr rfl)
      rw [restore p i norm x hx.shape] at hit
      exact bad (contained p _ path i hit)

theorem localMinimum (norm : HiddenTableLayout.Normalized p) (i : Ix p)
    (act : active p (live p) i=true) (ts : List (Table p.n))
    (ok : Faithful p i ts) (ad : Admissible p i ts) :
    ∃ t∈ts,(scope p i).length≤t.scope.length ∧ (live p i).length≤t.tuples.length := by
  obtain ⟨t,mem,sub⟩ := forced p i norm act ts ok ad
  have n := norm _ (List.get_mem p.tables i)
  refine ⟨t,mem,n.1.length_le_of_subset sub,?_⟩
  let f := fun x => key p i x t.scope
  have simple' : ((live p i).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (simple p norm i).imp_of_mem
    intro x y hx hy ne eq
    have same : key p i x (scope p i)=key p i y (scope p i) :=
      List.map_congr_left (fun v hv => List.map_inj_left.mp eq v (sub hv))
    rw [restore p i norm x (n.2.2 x (contained p _ (computed p) i hx)),
        restore p i norm y (n.2.2 y (contained p _ (computed p) i hy))] at same
    exact ne same
  have lower := simple'.length_le_of_subset (l₂:=t.tuples) (by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ok.2.1 x hx t mem)
  simpa only [List.length_map] using lower

def price {n : Nat} (f : Nat → Nat → Nat) (t : Table n) := f t.scope.length t.tuples.length

theorem charge (norm : HiddenTableLayout.Normalized p) (ts : Tests p)
    (ok : ∀ i,Faithful p i (ts i)) (ad : ∀ i,Admissible p i (ts i))
    (f : Nat → Nat → Nat) (mono : ∀ a b x y,a≤x → b≤y → f a b≤f x y) :
    mass (output p).tables (price f) ≤ mass ((indices p).flatMap ts) (price f) := by
  change mass (emit p (live p)).tables (price f)≤_
  rw [concatenated]
  change mass ((indices p).flatMap (terms p (live p))) (price f)≤mass ((indices p).flatMap ts) (price f)
  unfold mass
  rw [ClauseTables.flatten,ClauseTables.flatten]
  apply mass_le
  intro i _
  cases h : active p (live p) i with
  | false => simp [terms,h]
  | true =>
    obtain ⟨t,mem,s,r⟩ := localMinimum p norm i h (ts i) (ok i) (ad i)
    simp only [terms,h,ite_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.le_trans (mono _ _ _ _ s r) (oneCost (ts i) (price f) t mem)

def bill (d : Fin p.n → List Nat) (ts : Tests p) : Size :=
  let tests := (indices p).flatMap ts
  ⟨p.n,mass (List.finRange p.n) (fun v => (d v).length),tests.length,
    mass tests (price fun k _ => k),mass tests (price fun _ r => r),mass tests (price Nat.mul)⟩

theorem attained (s : Data p) :
    measure (emit p s)=bill p (dom p s) (terms p s) := by
  unfold ClauseTables.measure bill
  rw [← concatenated]
  rfl

theorem minimum (norm : HiddenTableLayout.Normalized p) (d : Fin p.n → List Nat)
    (kept : ∀ i,dom p (live p) i ⊆ d i)
    (ts : Tests p) (ok : ∀ i,Faithful p i (ts i)) (ad : ∀ i,Admissible p i (ts i)) :
    (measure (output p)).le (bill p d ts) := by
  have count := charge p norm ts ok ad (fun _ _ => 1) (by simp)
  have size {n : Nat} (xs : List (Table n)) : mass xs (price fun _ _ => 1)=xs.length := by
    exact (mass_const xs 1).trans (Nat.one_mul _)
  rw [size,size] at count
  exact ⟨Nat.le_refl _,mass_le (List.finRange p.n) (fun i => (dom p (live p) i).length)
    (fun i => (d i).length) (fun i _ => List.Nodup.length_le_of_subset ((p.domain_unique i).filter _) (kept i)),
    count,charge p norm ts ok ad (fun k _ => k) (fun _ _ _ _ h _ => h),
    charge p norm ts ok ad (fun _ r => r) (fun _ _ _ _ _ h => h),
    charge p norm ts ok ad Nat.mul (fun _ _ _ _ => Nat.mul_le_mul)⟩

theorem binaryMinimum (norm : HiddenTableLayout.Normalized p) (cap : TableEndpoints.Binary p)
    (s : Data p) (path : History p s) (ts : Tests p) (ok : ∀ i,Faithful p i (ts i))
    (distinct : ∀ i,∀ t∈ts i,t.scope.Nodup) :
    (measure (output p)).le (bill p (dom p s) ts) :=
  minimum p norm _ (dom_mono p (Network.least _ path)) ts ok (fun i =>
    binaryScopes p i (cap (tab p i) (List.get_mem p.tables i)) (ts i) (distinct i) (ok i))

theorem scheduleMinimum (norm : HiddenTableLayout.Normalized p) (s : Data p)
    (path : History p s) : (measure (output p)).le (measure (emit p s)) := by
  rw [attained p s]
  exact minimum p norm _ (dom_mono p (Network.least _ path)) _
    (fun i => (realize p norm s path i).1) (fun i => (realize p norm s path i).2)

end TableSupport
