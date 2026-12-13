import SupportFull
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open TableLabels Network
variable (p : Instance)

def retain (s : Data p) := (indices p).filter (active p s)
def relation (s : Data p) (i : Ix p) : Table p.n := ⟨scope p i,s i⟩
def emit (s : Data p) : Instance :=
  {base p s with tables := (retain p s).map (relation p s)}

abbrev output := emit p (live p)

theorem semantics (norm : HiddenTableLayout.Normalized p) (s : Data p)
    (h : History p s) (w : Fin p.n → Nat) :
    problem.valid p w ↔ problem.valid (emit p s) w := by
  constructor
  · intro ok
    refine ⟨keep_domains p w ok s h,?_⟩
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact preserve p w ok.2 s h i
  · rintro ⟨domains,tables⟩
    refine ⟨fun i => (List.mem_filter.mp (domains i)).1,?_⟩
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    change word p w i∈start p i
    cases act : active p s i with
    | true =>
      have mem : i∈retain p s := List.mem_filter.mpr ⟨List.mem_finRange i,act⟩
      exact contained p s h i (tables _ (List.mem_map.mpr ⟨i,mem,rfl⟩))
    | false =>
      have all' : full (base p s) (tab p i)=true := by simpa [active] using act
      exact (full_iff (base p s) (tab p i) (norm _ ht).2.1).mp all' _
        (projected_legal (base p s) (tab p i) ⟨w,domains⟩)

theorem normalized (norm : HiddenTableLayout.Normalized p) :
    HiddenTableLayout.Normalized (output p) := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  have original := norm _ (List.get_mem p.tables i)
  exact ⟨original.1,simple p norm i,fun x mem =>
    original.2.2 x (contained p _ (computed p) i mem)⟩

theorem liveLegal (norm : HiddenTableLayout.Normalized p) (well : WellTyped p)
    (i : Ix p) (x : List Nat) (hx : x∈live p i) :
    Legal (base p (live p)) (tab p i) x := by
  have original := List.get_mem p.tables i
  have legal : Legal p (tab p i) x := well _ original x (contained p _ (computed p) i hx)
  refine ⟨legal.shape,fun j => ?_⟩
  let v := (scope p i).get j
  have reads : read p i x v=some (x[j.val]'(legal.shape.symm ▸ j.isLt)) := by
    have nd : (scope p i).Nodup := (norm _ original).1
    have eq : (scope p i).idxOf v=j.val := nd.idxOf_getElem _ _
    rw [read,eq,List.getElem?_eq_getElem (show j.val<x.length from legal.shape.symm ▸ j.isLt)]
  apply (present p (live p) v _).mpr
  refine ⟨legal.member j,fun k seen => ?_⟩
  obtain ⟨y,hy,agree⟩ := supported p i x hx k
  exact ⟨y,hy,(agree v (List.get_mem _ j) seen).symm.trans reads⟩

theorem typed (norm : HiddenTableLayout.Normalized p) (well : WellTyped p) :
    WellTyped (output p) := by
  intro t ht x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  have h := liveLegal p norm well i x hx
  exact ⟨h.shape,h.member⟩

theorem binary (cap : TableEndpoints.Binary p) : TableEndpoints.Binary (output p) := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact cap (tab p i) (List.get_mem p.tables i)

def exactMap (norm : HiddenTableLayout.Normalized p) :
    WitnessEquiv (Solutions problem p) (Solutions problem (output p)) :=
  (WitnessEquiv.refl _).restrict _ _ (semantics p norm _ (computed p))

def finite : ParsimoniousReduction CSPCNF.finiteProblem CSPCNF.finiteProblem where
  map x := ⟨⟨output x.val.val,normalized _ x.val.property⟩,typed _ x.val.property x.property⟩
  witnesses x := exactMap _ x.val.property

def bounded : ParsimoniousReduction CSPCNF.binaryProblem CSPCNF.binaryProblem where
  map x := ⟨⟨⟨output x.val.val.val,normalized _ x.val.val.property⟩,binary _ x.val.property⟩,
    typed _ x.val.val.property x.property⟩
  witnesses x := exactMap _ x.val.val.property

end TableSupport
