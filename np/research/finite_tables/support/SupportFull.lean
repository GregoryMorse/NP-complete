import SupportTables
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open TableLabels Network

/-- Count a table's satisfying rows inside a smaller domain product.
    The code never enumerates the product. -/
def fits (p : Instance) (t : Table p.n) (r : List Nat) : Bool :=
  r.length==t.scope.length && (List.finRange t.scope.length).all fun j =>
    match r[j.val]? with
    | some a => (p.domain (t.scope.get j)).contains a
    | none => false

theorem fits_iff (p : Instance) (t : Table p.n) (r : List Nat) :
    fits p t r=true ↔ Legal p t r := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · rintro ⟨len,good⟩
    refine ⟨len,fun j => ?_⟩
    have h := good j
    rw [List.getElem?_eq_getElem (show j.val<r.length by rw [len]; exact j.isLt)] at h
    exact List.contains_iff_mem.mp h
  · intro h
    refine ⟨h.shape,fun j => ?_⟩
    rw [List.getElem?_eq_getElem (show j.val<r.length by rw [h.shape]; exact j.isLt)]
    exact List.contains_iff_mem.mpr (h.member j)

theorem row_injective (p : Instance) (t : Table p.n) : Function.Injective (values p t) := by
  intro x y same
  funext j
  apply Fin.ext
  have eq := congrArg (fun r : List Nat => r[j.val]?) same
  have get (a : Columns p t) :
      (values p t a)[j.val]?=some ((p.domain (t.scope.get j)).get (a j)) := by
    have lt : j.val<(values p t a).length := by simp [values]
    rw [List.getElem?_eq_getElem lt]
    simp [values]
  rw [get,get] at eq
  have e := congrArg (p.domain (t.scope.get j)).idxOf (Option.some.inj eq)
  have f (i : Fin (p.domain (t.scope.get j)).length) :
      (p.domain (t.scope.get j)).idxOf ((p.domain (t.scope.get j)).get i)=i.val :=
    (p.domain_unique _).idxOf_getElem _ _
  exact (f _).symm.trans (e.trans (f _))

def full (p : Instance) (t : Table p.n) : Bool :=
  (t.tuples.filter (fits p t)).length==combinations p t

theorem full_iff (p : Instance) (t : Table p.n) (nd : t.tuples.Nodup) :
    full p t=true ↔ ∀ r,Legal p t r → r∈t.tuples := by
  let xs := t.tuples.filter (fits p t)
  have uniq : xs.Nodup := nd.filter _
  have sub : xs ⊆ rowUniverse p t := fun r mem =>
    legal_in_universe p t r ((fits_iff _ _ _).mp (List.mem_filter.mp mem).2)
  rw [full,beq_iff_eq,← row_universe_length]
  constructor
  · intro len r legal
    by_cases h : r∈t.tuples
    · exact h
    have added : (r::xs).Nodup := List.nodup_cons.mpr
      ⟨fun hit => h (List.mem_filter.mp hit).1,uniq⟩
    have bound := added.length_le_of_subset (l₂:=rowUniverse p t) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|seen
      · exact legal_in_universe p t _ legal
      exact sub seen)
    rw [List.length_cons] at bound
    change xs.length=_ at len
    omega
  · intro covers
    have unique : (rowUniverse p t).Nodup :=
      (rowCodes p t).nodup.map _ (fun _ _ ne eq => ne (row_injective p t eq))
    refine Nat.le_antisymm (uniq.length_le_of_subset sub) (unique.length_le_of_subset ?_)
    intro r hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    have ok := values_legal p t w
    exact List.mem_filter.mpr ⟨covers _ ok,(fits_iff _ _ _).mpr ok⟩

variable (p : Instance)

def base (s : Data p) : Instance :=
  ⟨p.n,dom p s,fun v => (p.domain_unique v).filter _,[]⟩

/-- Detect vacuity against the original relation. Extra holes from a
    semijoin are explained by other constraints and never force retention. -/
def active (s : Data p) (i : Ix p) := !full (base p s) (tab p i)

theorem active_mono (norm : HiddenTableLayout.Normalized p) {s t : Data p}
    (sub : Incl s t) (i : Ix p) (act : active p s i=true) : active p t i=true := by
  have nd := (norm _ (List.get_mem p.tables i)).2.1
  cases no : active p t i
  case true => rfl
  have all' : full (base p t) (tab p i)=true := by simpa [active] using no
  have also : full (base p s) (tab p i)=true := by
    apply (full_iff (base p s) (tab p i) nd).mpr
    intro r good
    exact (full_iff (base p t) (tab p i) nd).mp all' r
      ⟨good.shape,fun j => dom_mono p sub _ (good.member j)⟩
  unfold active at act
  rw [also] at act
  contradiction

end TableSupport
