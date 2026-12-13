import WidthPinned
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeWidth
open NPFormal FiniteRegions

variable {n : Nat} {W : Type}

/-- An abstract private alphabet may have exactly the nonconstant words.
Realizing this alphabet by unconstrained Boolean helpers would have a cost. -/
def alphabet (n : Nat) : List (Bits n) :=
  (CanonicalColumns.columns n).values.filter fun x =>
    (List.finRange n).any (fun i => (List.finRange n).any fun j => x i != x j)

theorem member (x : Bits n) : x∈alphabet n ↔ Mixed x := by
  simp [alphabet,Mixed,List.any_eq_true,
    (CanonicalColumns.columns n).complete]

def read (i : Fin n) : Triple n (Bits n) :=
  (.port i false,.hidden (fun w => !(w i)),.hidden (fun w => !(w i)))

def identityRows (n : Nat) := (List.finRange n).map read

theorem size (n : Nat) : (identityRows n).length=n := by simp [identityRows]

theorem points (x w : Bits n) : accepts (identityRows n) x w=true ↔ w=x := by
  have law (i : Fin n) : eval x w (read i)=true ↔ w i=x i := by
    simp only [eval,read,value,nae]
    cases w i <;> cases x i <;> decide
  simp only [accepts,identityRows,List.all_map,List.all_eq_true,Function.comp_def,law]
  exact ⟨fun h => funext (fun i => h i (List.mem_finRange i)),fun h _ _ => by rw [h]⟩

theorem sharpSound (x w : Bits n) (mem : w∈alphabet n) (pass : accepts (identityRows n) x w=true) :
    Mixed x := (points x w).mp pass ▸ (member w).mp mem

theorem sharpCount (x : Bits n) (yes : Mixed x) :
    card (alphabet n) (accepts (identityRows n) x)=1 := by
  let ys := (alphabet n).filter (accepts (identityRows n) x)
  have unique : ys.Nodup := ((CanonicalColumns.columns n).nodup.filter _).filter _
  have small : ys ⊆ [x] := by
    intro w m
    exact List.mem_singleton.mpr ((points x w).mp (List.mem_filter.mp m).2)
  have up : ys.length≤1 := unique.length_le_of_subset small
  have lo : 0<ys.length := List.length_pos_of_mem (a:=x)
    (List.mem_filter.mpr ⟨(member x).mpr yes,(points x x).mpr rfl⟩)
  exact Nat.le_antisymm up lo

end NaeWidth
