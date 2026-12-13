import TileElements
import NPFormal.ExactCover.TableExactCover
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal IndexedExactCover FiniteRegions
abbrev Cols := List (List Nat)
abbrev Bits := Nat → Bool
def clean (k : Nat) (cols : Cols) :=
  ∀ c∈cols,c.Nodup ∧ ∀ i∈c,i<k

def matrix (k : Nat) (cs : Cols) : Instance :=
  ⟨cs.length,k,fun i j => (cs.get j).contains i.val⟩

def expand {k : Nat} (w : Mask k) : Bits := fun i => if h : i<k then w ⟨i,h⟩ else false

def accepts (cs : Cols) (w : Bits) : Prop :=
  ∀ c∈cs,(c.map (fun i => bit (w i))).sum=1

theorem support {k : Nat} (c : List Nat) (h : c.Nodup) (bound : ∀ i∈c,i<k) :
    (((List.finRange k).filter (fun i => c.contains i.val)).map Fin.val).Perm c := by
  apply (List.perm_ext_iff_of_nodup _ h).mpr
  · intro j
    simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,List.contains_iff_mem]
    exact ⟨fun ⟨i,mem,eq⟩ => eq ▸ mem,fun mem => ⟨⟨j,bound j mem⟩,mem,rfl⟩⟩
  exact ((List.nodup_finRange k).filter _).map _ (fun _ _ h e => h (Fin.ext e))

theorem filtered {α : Type} (xs : List α) (f g : α → Bool) :
    (xs.filter (fun i => f i && g i)).length=((xs.filter f).map (fun i => bit (g i))).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : f i <;> cases t : g i <;> simp [h,t,bit,ih,Nat.add_comm] at * <;> omega

theorem actual (k : Nat) (cs : Cols) (good : clean k cs) (w : Mask k) :
    valid (matrix k cs) w ↔ accepts cs (expand w) := by
  have law (j : Fin cs.length) :
      hits (matrix k cs) w j=((cs.get j).map (fun i => bit (expand w i))).sum := by
    obtain ⟨nd,inside⟩ := good _ (List.get_mem cs j)
    have h := SelectedSums.permutation_mass ((support _ nd inside).map (fun i => bit (expand w i)))
    change ((List.finRange k).filter (fun i => (cs.get j).contains i.val && w i)).length=_
    rw [filtered]
    simpa [List.map_map,Function.comp_def,expand] using h
  constructor
  · intro h c mem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    rw [← law]
    exact h j
  · intro h j
    exact (law j).trans (h _ (List.get_mem cs j))

theorem entries (k : Nat) (cs : Cols) (good : clean k cs) :
    incidences (matrix k cs)=mass cs List.length := by
  have h (j : Fin cs.length) :
      ((List.finRange k).filter (fun i => (cs.get j).contains i.val)).length=(cs.get j).length := by
    obtain ⟨nd,inside⟩ := good _ (List.get_mem cs j)
    simpa using (support _ nd inside).length_eq
  change mass (List.finRange cs.length) (fun j => ((List.finRange k).filter (fun i => (cs.get j).contains i.val)).length)=_
  rw [mass_congr _ _ (fun j => (cs.get j).length) h]
  unfold mass
  have read : List.ofFn cs.get=cs := List.ofFn_getElem
  rw [List.finRange,List.map_ofFn]
  change (List.ofFn (List.length ∘ cs.get)).sum=_
  rw [← List.map_ofFn,read]

theorem appendOK (cs ds : Cols) (w : Bits) :
    accepts (cs++ds) w ↔ accepts cs w ∧ accepts ds w := by
  simp [accepts,or_imp,forall_and]

theorem appendGood (k : Nat) (cs ds : Cols) :
    clean k (cs++ds) ↔ clean k cs ∧ clean k ds := by
  simp [clean,or_imp,forall_and]; grind

def fits (w : Bits) (j : Nat) : List Bool → Prop
  | [] => True
  | b::bs => w j=b ∧ fits w (j+1) bs

theorem fits_iff (w : Bits) (j : Nat) (bs : List Bool) :
    fits w j bs ↔ ∀ i : Fin bs.length,w (j+i.val)=bs.get i := by
  induction bs generalizing j with
  | nil => simp [fits]
  | cons b bs ih =>
    rw [fits,ih]
    constructor
    · rintro ⟨first,tail⟩ i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail i
    · intro h
      exact ⟨by simpa using h 0,fun i => by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h i.succ⟩

theorem fits_append (w : Bits) (j : Nat) (bs ds : List Bool) :
    fits w j (bs++ds) ↔ fits w j bs ∧ fits w (j+bs.length) ds := by
  induction bs generalizing j with
  | nil => simp [fits]
  | cons b bs ih => simp [fits,ih,and_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end CoverTiles
