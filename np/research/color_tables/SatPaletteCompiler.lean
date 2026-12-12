import PaletteTrim
import NPFormal.Numeric.NumericRoutes
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatPaletteCompiler
open PaletteLayout

def impossibleEdges : List (PaletteLayout.Edge 4) :=
  [⟨0,3,by decide⟩,⟨1,3,by decide⟩,⟨2,3,by decide⟩]

def impossible : ColorTableBridge.Precolored := PaletteTrim.output impossibleEdges

theorem impossible_raw (w : Fin 4 → PaletteOR.Color) (h : accepted (by decide) impossibleEdges w) : False := by
  have zero := h.2 _ (by simp [impossibleEdges] : (⟨0,3,by decide⟩ : PaletteLayout.Edge 4)∈impossibleEdges)
  have one := h.2 _ (by simp [impossibleEdges] : (⟨1,3,by decide⟩ : PaletteLayout.Edge 4)∈impossibleEdges)
  have two := h.2 _ (by simp [impossibleEdges] : (⟨2,3,by decide⟩ : PaletteLayout.Edge 4)∈impossibleEdges)
  change w 0≠w 3 at zero
  change w 1≠w 3 at one
  change w 2≠w 3 at two
  have a : w 0=0 := h.1 0
  have b : w 1=1 := h.1 1
  have c : w 2=2 := h.1 2
  rw [a] at zero
  rw [b] at one
  rw [c] at two
  have split : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
  rcases split (w 3) with e|e|e
  · exact zero e.symm
  · exact one e.symm
  · exact two e.symm

theorem impossible_no_model (w : Solutions ColorTableBridge.precoloredProblem impossible) : False :=
  let word := (PaletteTrim.witnesses impossibleEdges (by decide)).decode w
  impossible_raw word.val word.property

theorem empty_no_model (p : CNF) (contains : []∈p.clauses) (w : Solutions satProblem p) : False := by
  have clauses := (PalomarBridge.satisfied_iff_all p w.val).mp w.property
  have row := List.all_eq_true.mp clauses [] contains
  contradiction

def live (p : CNF) : ColorTableBridge.Precolored := PaletteTrim.output (PaletteTape.plan p).edges

def output (p : CNF) : ColorTableBridge.Precolored := if []∈p.clauses then impossible else live p

def liveCodec (p : CNF) (noEmpty : []∉p.clauses) :
    WitnessEquiv (Solutions satProblem p) {w // accepted (PaletteTape.plan p).pins (PaletteTape.plan p).edges w} :=
  let q := PaletteTape.plan p
  { encode w := ⟨q.word w.val,word_accepted q w.val ((PaletteTape.valid p noEmpty w.val).mp w.property)⟩
    decode w := ⟨q.project w.val,(PaletteTape.valid p noEmpty _).mpr ((q.exact w.val).mp w.property).1⟩
    decode_encode w := Subtype.ext (q.projects w.val)
    encode_decode w := Subtype.ext ((q.exact w.val).mp w.property).2 }

def witnesses (p : CNF) : WitnessEquiv (Solutions satProblem p) (Solutions ColorTableBridge.precoloredProblem (output p)) := by
  unfold output
  split
  · exact FiniteResolution.empty (empty_no_model p ‹[]∈p.clauses›) impossible_no_model
  · exact (liveCodec p ‹[]∉p.clauses›).trans (PaletteTrim.witnesses (PaletteTape.plan p).edges (PaletteTape.plan p).pins)

def sat : ParsimoniousReduction satProblem ColorTableBridge.precoloredProblem := ⟨output,witnesses⟩

def three : ParsimoniousReduction NumericRoutes.threeSatProblem ColorTableBridge.precoloredProblem :=
  ⟨fun p => output p.val,fun p => witnesses p.val⟩

end NPFormal.SatPaletteCompiler
