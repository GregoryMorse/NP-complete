import PaletteOR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace NPFormal.PaletteFullCell
open PaletteOR

def outputRail : Edge := (2,5)

def completeEdges : List Edge := outputRail::edges

def supplied (e : Edge) : Bool := domainEdge e && (e != outputRail)

theorem admissible : ∀ i j : Fin 9,i.val<j.val → supplied (i,j)=false →
    (∀ a b,canon a b i≠canon a b j) → (i,j)∈completeEdges := by decide +kernel

theorem edge_loss : ∀ i : Fin completeEdges.length,
    ∃ (a b : Bool) (z x y t : Color),z≠bit (a || b) ∧
      respects (completeEdges.erase (completeEdges.get i)) (word (bit a) (bit b) z x y t) := by decide +kernel

theorem attainable (a b : Bool) (w : Fin 4 → Color) :
    respects completeEdges (word (bit a) (bit b) (w 0) (w 1) (w 2) (w 3)) ↔ w=fresh a b := by
  rw [← full_cell]
  simp only [completeEdges,respects,List.forall_mem_cons,outputRail]
  exact and_congr ne_comm Iff.rfl

theorem fixed_word_minimum (es : List Edge) (ordered : ∀ e∈es,e.1.val<e.2.val)
    (excluded : ∀ e∈es,supplied e=false) (complete : ∀ a b,respects es (canon a b))
    (sound : ∀ (a b : Bool) (z x y t : Color),respects es (word (bit a) (bit b) z x y t) → z=bit (a || b)) :
    10≤es.length := by
  have only (e : Edge) (h : e∈es) : e∈completeEdges :=
    admissible e.1 e.2 (ordered e h) (excluded e h) (fun a b => complete a b e h)
  have all : ∀ e∈completeEdges,e∈es := by
    intro e member
    by_cases there : e∈es
    · exact there
    · exfalso
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
      obtain ⟨a,b,z,x,y,t,bad,passes⟩ := edge_loss i
      apply bad (sound a b z x y t ?_)
      intro f present
      have different : f≠completeEdges.get i := fun same => there (same ▸ present)
      exact passes f ((List.mem_erase_of_ne different).mpr (only f present))
  exact List.Nodup.length_le_of_subset (by decide : completeEdges.Nodup) all

end NPFormal.PaletteFullCell
