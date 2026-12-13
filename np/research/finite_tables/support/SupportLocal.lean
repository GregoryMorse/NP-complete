import SupportEmit
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open TableLabels
variable (p : Instance) (i : Ix p)

/-- A competitor can reorder columns. Even repeated columns are charged. -/
def key (x : List Nat) (cols : List (Fin p.n)) :=
  cols.map fun v => (read p i x v).getD 0

def check (x : List Nat) (t : Table p.n) := key p i x t.scope∈t.tuples

/-- Only boundary words are prescribed. This also admits conjunctions
    that reject unsupported tuples still present in the input table. -/
def Faithful (ts : List (Table p.n)) : Prop :=
  (∀ t∈ts,t.scope ⊆ scope p i) ∧
  (∀ x∈live p i,∀ t∈ts,check p i x t) ∧
  ∀ x,Legal (base p (live p)) (tab p i) x → x∉start p i → ¬∀ t∈ts,check p i x t

def Missing (x : List Nat) := Legal (base p (live p)) (tab p i) x ∧ x∉start p i

theorem missing (norm : HiddenTableLayout.Normalized p) (h : active p (live p) i=true) :
    ∃ x,Missing p i x := by
  apply Classical.byContradiction
  intro no
  have full' : full (base p (live p)) (tab p i)=true := by
    refine (full_iff (base p (live p)) (tab p i) (norm _ (List.get_mem p.tables i)).2.1).mpr ?_
    intro x hx
    exact Classical.byContradiction fun miss => no ⟨x,hx,miss⟩
  unfold active at h
  rw [full'] at h
  contradiction

theorem restore (norm : HiddenTableLayout.Normalized p) (x : List Nat)
    (len : x.length=(scope p i).length) : key p i x (scope p i)=x := by
  have nd : (scope p i).Nodup := (norm _ (List.get_mem p.tables i)).1
  unfold key
  apply List.ext_getElem ((List.length_map _).trans len.symm)
  intro k a b
  have lt : k<(scope p i).length := by omega
  simp only [List.getElem_map,read,nd.idxOf_getElem k lt,List.getElem?_eq_getElem b]
  rfl

theorem supportedValue (v : Fin p.n) (hv : v∈scope p i) (x : List Nat)
    (ok : Legal (base p (live p)) (tab p i) x) :
    ∃ y∈live p i,read p i y v=read p i x v := by
  let j : Fin (scope p i).length := ⟨_,List.idxOf_lt_length_of_mem hv⟩
  have atV : (scope p i).get j=v := List.getElem_idxOf j.isLt
  have lt : j.val<x.length := ok.shape.symm ▸ j.isLt
  have val : x[j.val]∈dom p (live p) ((scope p i).get j) := ok.member j
  rw [atV] at val
  obtain ⟨y,mem,eq⟩ := ((present p (live p) _ _).mp val).2 i hv
  exact ⟨y,mem,eq.trans (List.getElem?_eq_getElem lt).symm⟩

theorem rejection (ts : List (Table p.n)) (faith : Faithful p i ts)
    (x : List Nat) (h : Missing p i x) : ∃ t∈ts,¬check p i x t := by
  apply Classical.byContradiction
  intro no
  exact faith.2.2 x h.1 h.2 (fun t seen => Classical.byContradiction fun fail => no ⟨t,seen,fail⟩)

/-- For higher arities a missing word with all proper projections
    supported rules out even intersections of arbitrary subscopes. -/
def Exposed := ∃ x,Missing p i x ∧ ∀ v∈scope p i,
  ∃ y∈live p i,∀ u∈scope p i,u≠v → read p i x u=read p i y u

def Admissible (ts : List (Table p.n)) := Exposed p i ∨
  ∀ t∈ts,t.scope.length≤1 ∨ scope p i ⊆ t.scope

theorem binaryScopes (cap : (scope p i).length≤2) (ts : List (Table p.n))
    (distinct : ∀ t∈ts,t.scope.Nodup) (faith : Faithful p i ts) : Admissible p i ts := by
  right
  intro t ht
  by_cases short : t.scope.length≤1
  · exact Or.inl short
  right
  intro v hv
  apply Classical.byContradiction
  intro no
  have count := (List.nodup_cons.mpr ⟨no,distinct _ ht⟩).length_le_of_subset (l₂:=scope p i)
    (fun a ha => (List.mem_cons.mp ha).elim (fun e => e.symm ▸ hv) (fun seen => faith.1 _ ht seen))
  rw [List.length_cons] at count
  omega

theorem forced (norm : HiddenTableLayout.Normalized p) (act : active p (live p) i=true)
    (ts : List (Table p.n)) (faith : Faithful p i ts) (ad : Admissible p i ts) :
    ∃ t∈ts,scope p i ⊆ t.scope := by
  rcases ad with ⟨x,h,proper⟩|only
  · obtain ⟨t,mem,fail⟩ := rejection p i ts faith x h
    refine ⟨t,mem,fun v hv => ?_⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨y,hy,same⟩ := proper v hv
    have eq : key p i x t.scope=key p i y t.scope := by
      apply List.map_congr_left
      intro u hu
      rw [same u (faith.1 t mem hu) (by intro eq; subst v; contradiction)]
    apply fail
    rw [check,eq]
    exact faith.2.1 y hy t mem
  · obtain ⟨x,h⟩ := missing p i norm act
    obtain ⟨t,mem,fail⟩ := rejection p i ts faith x h
    refine ⟨t,mem,?_⟩
    rcases only _ mem with short|allCols
    · intro v hv
      have chosen : ∃ v,v∈scope p i ∧ ∀ u∈t.scope,u=v := by
        cases eq : t.scope with
        | nil => exact ⟨v,hv,by simp⟩
        | cons a xs =>
          have here : a∈t.scope := by simp [eq]
          rw [eq,List.length_cons] at short
          have nil : xs=[] := List.eq_nil_of_length_eq_zero (by omega)
          exact ⟨a,faith.1 t mem here,by simp [nil]⟩
      obtain ⟨u,seen,one⟩ := chosen
      obtain ⟨y,hy,same⟩ := supportedValue p i u seen x h.1
      have eq : key p i y t.scope=key p i x t.scope := by
        apply List.map_congr_left
        intro a ha
        rw [one a ha,same]
      apply False.elim
      apply fail
      rw [check,← eq]
      exact faith.2.1 y hy t mem
    exact allCols

end TableSupport
