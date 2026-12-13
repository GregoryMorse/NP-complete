import SupportCore
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open Network TableLabels

abbrev Ix (p : Instance) := Fin p.tables.length
abbrev Data (p : Instance) := Rows (Ix p) (List Nat)
abbrev tab (p : Instance) (i : Ix p) := p.tables.get i
abbrev start (p : Instance) : Data p := fun i => (tab p i).tuples
abbrev scope (p : Instance) (i : Ix p) := (tab p i).scope
abbrev indices (p : Instance) := List.finRange p.tables.length

variable (p : Instance)

def read (i : Ix p) (x : List Nat) (v : Fin p.n) := x[(scope p i).idxOf v]?

def net : Net (Ix p) (List Nat) where
  indices := finEnumeration _
  compatible i x j y := (scope p i).all fun v =>
    !(scope p j).contains v || read p i x v==read p j y v

theorem agrees (i j : Ix p) (x y : List Nat) :
    (net p).compatible i x j y=true ↔
      ∀ v∈scope p i,v∈scope p j → read p i x v=read p j y v := by
  simp only [net,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    List.contains_iff_mem,Classical.or_iff_not_imp_left,Bool.not_eq_false]

def live := core (net p) (start p)
abbrev History (s : Data p) := Trace (net p) (start p) s

theorem computed : History p (live p) := reachable (net p) _ _

theorem contained (s : Data p) (h : History p s) : Incl s (start p) := upper (net p) h

theorem supported (i : Ix p) (x : List Nat) (hx : x∈live p i) (j : Ix p) :
    ∃ y∈live p j,∀ v∈scope p i,v∈scope p j → read p i x v=read p j y v := by
  have eq : next (net p) (live p)=live p := fixed _ _ _ (Nat.le_refl _)
  have h : x∈next (net p) (live p) i := eq.symm ▸ hx
  obtain ⟨y,mem,ok⟩ := ((step _ _ _ _).mp h).2 j
  exact ⟨y,mem,(agrees p _ _ _ _).mp ok⟩

theorem simple (norm : HiddenTableLayout.Normalized p) (i : Ix p) : (live p i).Nodup := by
  suffices ∀ fuel (s : Data p),(s i).Nodup → (settle (net p) s fuel i).Nodup from
    this _ _ (norm _ (List.get_mem p.tables i)).2.1
  intro fuel
  induction fuel with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro s h
    rw [settle]
    split
    · exact ih _ (h.filter _)
    · exact h

def word (w : Fin p.n → Nat) (i : Ix p) := (scope p i).map w
theorem lookup (w : Fin p.n → Nat) (i : Ix p) (v : Fin p.n) (hv : v∈scope p i) :
    read p i (word p w i) v=some (w v) := by
  have lt := List.idxOf_lt_length_of_mem hv
  rw [read,word,List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

theorem preserve (w : Fin p.n → Nat) (ok : InTables p w) (s : Data p) (h : History p s) :
    ∀ i,word p w i∈s i := by
  let k := fun i => [word p w i]
  have sub : Incl k (start p) := by
    intro i a ha
    rw [List.mem_singleton.mp ha]
    exact ok _ (List.get_mem p.tables i)
  have safe : Incl k (next (net p) k) := by
    intro i a ha
    apply (step _ _ _ _).mpr
    refine ⟨ha,fun j => ⟨word p w j,List.mem_singleton.mpr rfl,?_⟩⟩
    rw [List.mem_singleton.mp ha,agrees]
    intro v hv h'
    rw [lookup p w i v hv,lookup p w j v h']
  exact fun i => keep _ h sub safe i (List.mem_singleton.mpr rfl)

def allowed (s : Data p) (v : Fin p.n) (a : Nat) : Bool :=
  (indices p).all fun i => !(scope p i).contains v ||
    (s i).any (fun x => read p i x v==some a)

def dom (s : Data p) (v : Fin p.n) := (p.domain v).filter (allowed p s v)

theorem present (s : Data p) (v : Fin p.n) (a : Nat) :
    a∈dom p s v ↔ a∈p.domain v ∧ ∀ i,v∈scope p i → ∃ x∈s i,read p i x v=some a := by
  simp only [dom,allowed,indices,List.mem_filter,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.or_eq_true,Bool.not_eq_true',List.contains_iff_mem,List.any_eq_true,
    beq_iff_eq,Classical.or_iff_not_imp_left,Bool.not_eq_false]

theorem dom_mono {s t : Data p} (h : Incl s t) (v : Fin p.n) : dom p s v ⊆ dom p t v := by
  intro a ha
  obtain ⟨inD,ok⟩ := (present p s v a).mp ha
  refine (present p t v a).mpr ⟨inD,fun i hi => ?_⟩
  obtain ⟨x,seen,eq⟩ := ok i hi
  exact ⟨x,h i seen,eq⟩

theorem keep_domains (w : Fin p.n → Nat) (ok : problem.valid p w) (s : Data p) (h : History p s) :
    ∀ i,w i∈dom p s i :=
  fun i => (present p s i _).mpr ⟨ok.1 _,fun j hj =>
    ⟨_,preserve p w ok.2 s h j,lookup p w j _ hj⟩⟩

end TableSupport
