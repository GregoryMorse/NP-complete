import SteinerBridge
import NPFormal.UnsignedFields
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverRank
open NPFormal SteinerBridge FiniteRegions
abbrev Cover := IndexedExactCover.Instance

open UnsignedFields (maximum)

def rank (p : Cover) := maximum ((List.finRange p.rows).map (rowSize p))

theorem maxBound (xs : List Nat) (k : Nat) :
    maximum xs≤k ↔ ∀ x∈xs,x≤k := by
  induction xs with
  | nil => simp [maximum]
  | cons x xs ih => simp [maximum,Nat.max_le,ih]

theorem rankBound (p : Cover) (k : Nat) : rank p≤k ↔ ∀ r,rowSize p r≤k := by
  simp [rank,maxBound]

theorem sizeLe (p : Cover) (r : Fin p.rows) : rowSize p r≤rank p :=
  (rankBound p _).mp (Nat.le_refl _) r

theorem rankLe (p : Cover) : rank p≤p.elements := (rankBound _ _).mpr (rowSize_le p)

theorem maximal (p : Cover) (pos : 0<rank p) : ∃ r,rowSize p r=rank p := by
  apply Classical.byContradiction
  intro no
  have bound : rank p≤rank p-1 := (rankBound p _).mpr (by
    intro i
    have := sizeLe p i
    have ne : rowSize p i≠rank p := fun h => no ⟨i,h⟩
    omega)
  omega

variable {p : Cover}
def degree (w : Edge p → Bool) (r : Fin p.rows) := card (List.finRange p.elements) (incidence w r)

theorem total (w : Edge p → Bool) : incidenceCount w=mass (List.finRange p.rows) (degree w) := by
  unfold incidenceCount elementDegree degree
  simp only [card_mass]
  rw [mass_swap]

theorem degreeLe (w : Edge p → Bool) (r : Fin p.rows) : degree w r≤rowSize p r := by
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro e mem
  exact List.mem_filter.mpr ⟨List.mem_finRange e,incidence_present (List.mem_filter.mp mem).2⟩

theorem localCharge (w : Edge p → Bool) (c : Nat) (large : rank p≤c) (r : Fin p.rows) :
    degree w r + c*indicator (w (.root r)) ≤
      (if w (.root r) then rowSize p r else 0)+c*indicator (active w r) := by
  have le := degreeLe w r
  have sz := sizeLe p r
  cases h : w (.root r)
  · cases e : active w r
    · have off : ∀ i,incidence w r i=false := by
        intro i
        cases b : incidence w r i
        · rfl
        · have on : active w r=true := Bool.or_eq_true_iff.mpr (.inr
            (List.any_eq_true.mpr ⟨i,List.mem_finRange _,b⟩))
          rw [on] at e
          contradiction
      simp [indicator,degree,card,show incidence w r=(fun _ => false) from funext off]
    · simp [indicator]; omega
  · simp [active,h,indicator,le]

theorem charge (w : Edge p → Bool) (c : Nat) (large : rank p≤c) :
    incidenceCount w + c*card (List.finRange p.rows) (fun r => w (.root r)) ≤
    rootCost w + c*card (List.finRange p.rows) (active w) := by
  rw [total,rootCost,card_mass,card_mass,← mass_mul,← mass_mul,← mass_add,← mass_add]
  exact mass_le _ _ _ (fun r _ => localCharge w c large r)

/-- Each incidence beyond the terminal count forces one additional active
row with no root hook. Its entire degree is bounded by the rank. -/
theorem tight (w : Edge p → Bool) (c : Nat) (large : rank p≤c) (forest : tree w)
    (budget : rootCost w+incidenceCount w*c≤p.elements*(c+1)) :
    incidenceCount w=p.elements ∧ rootCost w≤p.elements := by
  have rows := congrArg (fun k => c*k) forest.2
  simp only [Nat.mul_add] at rows
  rw [Nat.mul_comm (incidenceCount w),Nat.mul_add,Nat.mul_one,Nat.mul_comm p.elements] at budget
  have le := charge w c large
  have lower := mass_le (List.finRange p.elements) (fun _ => 1)
    (elementDegree w) (fun i _ => degree_positive (forest.1.1 i))
  rw [mass_const,Nat.one_mul,List.length_finRange] at lower
  change p.elements≤incidenceCount w at lower
  have eq : incidenceCount w=p.elements := by omega
  rw [eq] at budget
  exact ⟨eq,by omega⟩

def net (p : Cover) (c b : Nat) : Network := ⟨p,c,b⟩

def cap (u d c : Nat) := if d=0 then 0 else u*(c+1)

def image (p : Cover) (c : Nat) := net p c (cap p.elements (rank p) c)

theorem forward (p : Cover) (c : Nat) (x : Fin p.rows → Bool)
    (good : IndexedExactCover.valid p x) : accepts (image p c) (encode p x) := by
  have old := encode_accepts p c x good
  have eq : cap p.elements (rank p) c=p.elements*(c+1) := by
    unfold cap
    split
    · next z =>
      by_cases empty : p.elements=0
      · simp [empty]
      let e : Fin p.elements := ⟨0,by omega⟩
      obtain ⟨r,h⟩ := ((IndexedExactCover.exact_column _).mp (good e)).1
      have pos := row_mem_positive (Bool.and_eq_true_iff.mp h).1
      have := sizeLe p r
      omega
    · rfl
  unfold image
  rw [eq]
  exact old

theorem backward (p : Cover) (c : Nat) (large : rank p≤c) (w : Edge p → Bool)
    (ok : accepts (image p c) w) :
    IndexedExactCover.valid p (decode w) ∧ encode p (decode w)=w := by
  have budget : rootCost w+incidenceCount w*c≤cap p.elements (rank p) c := ok.2
  have le : cap p.elements (rank p) c≤p.elements*(c+1) := by unfold cap; split <;> omega
  obtain ⟨eq,root⟩ := tight w c large ok.1 (Nat.le_trans budget le)
  exact exact_of_tight ok.1.1 (Nat.le_of_eq eq) root

def exactReduction : ParsimoniousReduction IndexedExactCover.problem problem where
  map p := image p (rank p)
  witnesses p := {
    encode := fun x => ⟨encode p x.val,forward p _ _ x.property⟩
    decode := fun y => ⟨decode y.val,(backward p _ (Nat.le_refl _) _ y.property).1⟩
    decode_encode := fun _ => rfl
    encode_decode := fun y => Subtype.ext (backward p _ (Nat.le_refl _) _ y.property).2 }

end CoverRank
