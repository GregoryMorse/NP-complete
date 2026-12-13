import ShiftBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace ColorPath
open NPFormal
open PaletteOR (Color bit)

namespace Cell

variable {A : Type}

/-- Moving only one of the three terminals to an illegal value must hit
    an auxiliary edge. The other legal rows rule out terminal-only repairs. -/
theorem incident (es : List (Edge A)) (ok : Implements es) (w : V A → Color)
    (legal : Valid es w) :
    (∃ i, w .prior ≠ w (.aux i)) ∧ (∃ i, w .input ≠ w (.aux i)) ∧
    (∃ i, w .out ≠ w (.aux i)) := by
  obtain ⟨g,hg⟩ := (ok false false 1).mpr rfl
  obtain ⟨j,hj⟩ := (ok false true 2).mpr rfl
  obtain ⟨t,ht⟩ := (ok true false 2).mpr rfl
  have wrong (a b : Bool) (c : Color) (bad : c≠state (a || b)) (f : A → Color) :
      ∃ e∈es, value (state a) (bit b) c f e.1 = value (state a) (bit b) c f e.2 := by
    apply Classical.byContradiction
    intro no
    apply bad
    exact (ok a b c).mp ⟨f,fun e h eq => no ⟨e,h,eq⟩⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨⟨u,v⟩,mem,e⟩ := wrong true false 1 (by decide) g
    have old := hg _ mem
    have alt := ht _ mem
    have ne := legal _ mem
    cases u <;> cases v <;> simp [value,state,bit] at old alt e ne <;>
      first | contradiction | exact ⟨_,ne⟩ | exact ⟨_,Ne.symm ne⟩ | omega
  · obtain ⟨⟨u,v⟩,mem,e⟩ := wrong false false 2 (by decide) j
    have old := hj _ mem
    have alt := hg _ mem
    have ne := legal _ mem
    cases u <;> cases v <;> simp [value,state,bit] at old alt e ne <;>
      first | contradiction | exact ⟨_,ne⟩ | exact ⟨_,Ne.symm ne⟩ | omega
  · obtain ⟨⟨u,v⟩,mem,e⟩ := wrong false false 2 (by decide) g
    have old := hg _ mem
    have alt := hj _ mem
    have ne := legal _ mem
    cases u <;> cases v <;> simp [value,state,bit] at old alt e ne <;>
      first | contradiction | exact ⟨_,ne⟩ | exact ⟨_,Ne.symm ne⟩ | omega

theorem needsHelper {n : Nat} (es : List (Edge (Fin n))) (ok : Implements es) : 1≤n := by
  obtain ⟨_,hg⟩ := (ok false false 1).mpr rfl
  obtain ⟨i,_⟩ := (incident es ok _ hg).1
  have h := i.isLt
  omega

theorem unique {n : Nat} (es : List (Edge (Fin n))) (ok : Implements es)
    (small : n≤1) (a b : Bool) (f : Fin n → Color)
    (h : Valid es (value (state a) (bit b) (state (a || b)) f)) :
    f=fun _ => middle a b := by
  obtain ⟨⟨i,x⟩,⟨j,y⟩,⟨k,z⟩⟩ := incident es ok _ h
  have only : ∀ (c d : Bool) (m : Color),
      state c≠m → bit d≠m → state (c || d)≠m → m=middle c d := by decide
  funext u
  rw [show i=u by omega] at x
  rw [show j=u by omega] at y
  rw [show k=u by omega] at z
  exact only a b (f u) x y z

def design : List (Edge (Fin 1)) :=
  [(.prior,.aux 0),(.input,.aux 0),(.input,.out),(.pin 0,.out),(.aux 0,.out)]

theorem realizes : Implements design := by
  intro a b y
  simp only [design,Valid,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,value]
  constructor
  · rintro ⟨f,h⟩
    exact ((transition a b _ y).mp h).2
  · rintro rfl
    exact ⟨fun _ => middle a b,(transition a b _ _).mpr ⟨rfl,rfl⟩⟩

theorem attained : Implements design ∧ design.length=5 := ⟨realizes,rfl⟩

end Cell
end ColorPath
