import SupportMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open TableLabels

variable (p : Instance)
abbrev Domain (w : Fin p.n → Nat) := ∀ v,w v∈dom p (live p) v

def overlay (w : Fin p.n → Nat) (i : Ix p) (x : List Nat) (v : Fin p.n) :=
  if v∈scope p i then (read p i x v).getD 0 else w v

theorem overWord (norm : HiddenTableLayout.Normalized p) (w : Fin p.n → Nat)
    (i : Ix p) (x : List Nat) (len : x.length=(scope p i).length) :
    word p (overlay p w i x) i=x := by
  apply Eq.trans _ (restore p i norm x len)
  apply List.map_congr_left
  intro v hv
  simp only [overlay,ite_eq_left hv]

theorem overDomain (w : Fin p.n → Nat) (h : Domain p w)
    (i : Ix p) (x : List Nat) (legal : Legal (base p (live p)) (tab p i) x) :
    Domain p (overlay p w i x) := by
  intro v
  by_cases hv : v∈scope p i
  · let j : Fin (scope p i).length := ⟨_,List.idxOf_lt_length_of_mem hv⟩
    have eq : (scope p i).get j=v := List.getElem_idxOf j.isLt
    have lt : j.val<x.length := legal.shape.symm ▸ j.isLt
    have val : x[j.val]∈dom p (live p) ((scope p i).get j) := legal.member j
    rw [eq] at val
    rw [overlay,ite_eq_left hv,read,List.getElem?_eq_getElem lt]
    exact val
  · simpa only [overlay,ite_eq_right hv] using h v

def Shared (j : Ix p) (xs : List (Ix p)) (v : Fin p.n) :=
  v∈scope p j ∧ ∃ k∈xs,v∈scope p k

def Thin (j : Ix p) (xs : List (Ix p)) :=
  ∀ a b,Shared p j xs a → Shared p j xs b → a=b

/-- Starting at a chosen root, each next constraint meets the union of
    earlier scopes in at most one variable. Disconnected components fit. -/
inductive Growth (i : Ix p) : List (Ix p) → Prop
  | root : Growth i []
  | add {xs} (j : Ix p) : Growth i xs → j≠i → Thin p j (i::xs) → Growth i (j::xs)

def Forest := ∀ i,∃ xs,Growth p i xs ∧ ∀ j,j≠i → j∈xs

variable (norm : HiddenTableLayout.Normalized p) (well : WellTyped p)
    (seed : Solutions problem p)
include seed

theorem compatibleRow (w : Fin p.n → Nat) (ok : Domain p w) (j : Ix p)
    (xs : List (Ix p)) (thin : Thin p j xs) :
    ∃ x∈live p j,∀ v,Shared p j xs v → read p j x v=some (w v) := by
  classical
  by_cases touch : ∃ v,Shared p j xs v
  · obtain ⟨v,h⟩ := touch
    obtain ⟨x,hx,eq⟩ := ((present p (live p) _ _).mp (ok v)).2 j h.1
    exact ⟨x,hx,fun a ha => by rw [thin a v ha h]; exact eq⟩
  · exact ⟨_,preserve p seed.val seed.property.2 _ (computed p) j,
      fun v hv => (touch ⟨v,hv⟩).elim⟩

include norm well

theorem extend (i : Ix p) (x : List Nat) (legal : Legal (base p (live p)) (tab p i) x)
    {xs : List (Ix p)} (g : Growth p i xs) :
    ∃ w,Domain p w ∧ word p w i=x ∧ ∀ j∈xs,word p w j∈live p j := by
  induction g with
  | root =>
    have initial := keep_domains p seed.val seed.property _ (computed p)
    exact ⟨_,overDomain p _ initial i x legal,overWord p norm _ i x legal.shape,by simp⟩
  | @add xs j _ _ thin ih =>
    obtain ⟨w,ok,eq,rest⟩ := ih
    obtain ⟨y,mem,matchOld⟩ := compatibleRow p seed w ok j (i::xs) thin
    have same (k : Ix p) (hk : k∈i::xs) : word p (overlay p w j y) k=word p w k := by
      apply List.map_congr_left
      intro v hv
      by_cases hj : v∈scope p j
      · rw [overlay,ite_eq_left hj,matchOld v ⟨hj,k,hk,hv⟩]
        rfl
      · exact ite_eq_right hj
    have valid := liveLegal p norm well j y mem
    refine ⟨_,overDomain p w ok j y valid,(same i (by simp)).trans eq,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|prior
    · rw [overWord p norm w _ y valid.shape]; exact mem
    · rw [same _ (List.mem_cons_of_mem _ prior)]
      exact rest _ prior

variable (forest : Forest p)
include forest

theorem complete (i : Ix p) (x : List Nat) (mem : x∈live p i) :
    ∃ w : Solutions problem p,word p w.val i=x := by
  obtain ⟨xs,g,all'⟩ := forest i
  obtain ⟨w,h,eq,other⟩ := extend p norm well seed i x (liveLegal p norm well i x mem) g
  refine ⟨⟨w,fun v => (List.mem_filter.mp (h v)).1,?_⟩,eq⟩
  intro t ht
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
  apply contained p _ (computed p) j
  change word p w j∈_
  by_cases same : j=i
  · subst j; rw [eq]; exact mem
  exact other j (all' j same)

theorem valuesComplete (v : Fin p.n) (a : Nat) (ha : a∈dom p (live p) v) :
    ∃ w : Solutions problem p,w.val v=a := by
  by_cases incident : ∃ i,v∈scope p i
  · obtain ⟨i,hv⟩ := incident
    obtain ⟨x,hx,hit⟩ := ((present p _ _ _).mp ha).2 i hv
    obtain ⟨w,eq⟩ := complete p norm well seed forest i x hx
    rw [← eq,lookup p w.val _ _ hv] at hit
    exact ⟨w,Option.some.inj hit⟩
  · let w := fun u => if u=v then a else seed.val u
    refine ⟨⟨w,?_,?_⟩,by simp [w]⟩
    · intro u
      by_cases eq : u=v
      · subst u; simpa [w] using (List.mem_filter.mp ha).1
      · simpa [w,eq] using seed.property.1 u
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
      have same : word p w i=word p seed.val i := by
        apply List.map_congr_left
        intro u hu
        exact ite_eq_right (fun (eq : u=v) => incident ⟨i,eq ▸ hu⟩)
      change word p w i∈_
      rw [same]
      exact seed.property.2 _ (List.get_mem p.tables i)

end TableSupport
