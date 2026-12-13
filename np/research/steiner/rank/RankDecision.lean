import RankBound
import NPFormal.CountContracts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverRank
open NPFormal SteinerBridge FiniteRegions

variable {p : Cover}
def easyPenalty (u d : Nat) := if d≤1 ∨ d=u then 0 else d

def first {n : Nat} (f : Fin n → Bool) := (List.finRange n).find? f

theorem found {n : Nat} {f : Fin n → Bool} (live : ∃ i,f i=true) :
    ∃ i,first f=some i ∧ f i=true := by
  cases h : first f with
  | none =>
    obtain ⟨i,hi⟩ := live
    have := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp [hi] at this
  | some i => exact ⟨i,rfl,List.find?_some h⟩

def full (p : Cover) (i : Fin p.rows) := decide (rowSize p i=p.elements)
def contains (p : Cover) (e : Fin p.elements) (r : Fin p.rows) := p.has r e

def chooseFull (p : Cover) (r : Fin p.rows) := first (full p)==some r
def chooseUnits (p : Cover) (r : Fin p.rows) :=
  (List.finRange p.elements).any (fun e => first (contains p e)==some r)

theorem fullValid (eq : rank p=p.elements) : IndexedExactCover.valid p (chooseFull p) := by
  intro e
  have pos : 0<rank p := by have := e.isLt; omega
  obtain ⟨r,h⟩ := maximal p pos
  obtain ⟨i,chosen,hi⟩ := found (f:=full p) ⟨r,decide_eq_true (h.trans eq)⟩
  have all : ∀ a,p.has i a=true := by
    have k : rowSize p i=p.elements := of_decide_eq_true hi
    rw [rowSize,card_mass] at k
    intro a
    have := mass_tight (List.finRange p.elements) (fun v => indicator (p.has i v)) 1
      (by intro v _; unfold indicator; split <;> omega)
      (by simpa using k) a (List.mem_finRange _)
    simpa [indicator] using this
  apply (IndexedExactCover.exact_column _).mpr
  refine ⟨⟨i,by simp [IndexedExactCover.column,all,chooseFull,chosen]⟩,?_⟩
  intro a b x y
  simp [IndexedExactCover.column,chooseFull,chosen] at x y
  exact x.2.symm.trans y.2

theorem supported {w : Edge p → Bool} (h : connected w) (e : Fin p.elements) :
    ∃ i,contains p e i=true := by
  cases h.1 e with
  | @toElement r _ _ on => exact ⟨r,incidence_present on⟩

theorem singleton {r : Fin p.rows} (tiny : rank p≤1) {i j : Fin p.elements}
    (hi : p.has r i=true) (hj : p.has r j=true) : i=j := by
  have eq := Nat.le_antisymm (Nat.le_trans (sizeLe p r) tiny) (row_mem_positive hi)
  exact ((IndexedExactCover.exact_column (p.has r)).mp eq).2 i j hi hj

theorem unitsValid (tiny : rank p≤1) {w : Edge p → Bool} (h : connected w) :
    IndexedExactCover.valid p (chooseUnits p) := by
  intro e
  obtain ⟨i,choice,present⟩ := found (supported h e)
  have forced (r : Fin p.rows) (hit : IndexedExactCover.column p (chooseUnits p) e r=true) :
      r=i := by
    obtain ⟨here,active⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨a,_,seen⟩ := List.any_eq_true.mp active
    have q : first (contains p a)=some r := eq_of_beq seen
    have same := singleton tiny here (show contains p a r=true from List.find?_some q)
    subst a
    exact Option.some.inj (q.symm.trans choice)
  apply (IndexedExactCover.exact_column _).mpr
  exact ⟨⟨i,Bool.and_eq_true_iff.mpr ⟨present,List.any_eq_true.mpr ⟨e,List.mem_finRange e,by simp [choice]⟩⟩⟩,
    fun a b ha hb => (forced a ha).trans (forced b hb).symm⟩

def project (p : Cover) (w : Edge p → Bool) : Fin p.rows → Bool :=
  if rank p=p.elements then chooseFull p else if rank p≤1 then chooseUnits p else decode w

def cheap (p : Cover) := image p (easyPenalty p.elements (rank p))

theorem projectValid (p : Cover) (w : Edge p → Bool) (ok : accepts (cheap p) w) :
    IndexedExactCover.valid p (project p w) := by
  unfold project
  split
  · next h => exact fullValid h
  · next h =>
    split
    · next q => exact unitsValid q ok.1.1
    · next q =>
      exact (backward p _ (by simp [easyPenalty,h,q]) w ok).1

def decision : DecisionReduction IndexedExactCover.problem problem where
  map := cheap
  correct p := ⟨fun ⟨x⟩ => ⟨⟨_,forward p _ _ x.property⟩⟩,
    fun ⟨w⟩ => ⟨⟨_,projectValid p w.val w.property⟩⟩⟩

end CoverRank
