import MatchingPartitions
import PartitionNormalize
import PalettePermutations
import NPFormal.TypedCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatCliquePartitions
open CliquePartitionWords

def listed (g : ColorTableBridge.Graph) : SymmetricGraphs.Instance where
  n := g.n
  adjacent a b := if a.val<b.val then g.edges.contains (a,b) else g.edges.contains (b,a)
  symmetric a b := by
    by_cases same : a=b
    · subst b
      rfl
    · have diff : a.val≠b.val := fun h => same (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne diff with forward | backward
      · simp only [ite_eq_left forward,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt forward))]
      · simp only [ite_eq_left backward,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt backward))]

theorem proper_listed (g : ColorTableBridge.Graph) (w : Word g.n) :
    ColorTableBridge.proper g w ↔ Proper (listed g) w := by
  constructor
  · intro ok a b order edge
    have present : (a,b) ∈ g.edges := by simpa only [listed,ite_eq_left order,List.contains_iff_mem] using edge
    exact ok (a,b) present
  · intro ok ⟨a,b⟩ present
    have ord := g.forward (a,b) present
    exact ok a b ord (by
      change (if a.val<b.val then g.edges.contains (a,b) else g.edges.contains (b,a))=true
      rw [ite_eq_left ord]
      exact List.contains_iff_mem.mpr present)

theorem color_growth {n : Nat} (w : Fin n → Fin 3) :
    PalettePermutations.growth w ↔ Growth (fun i => (w i).val) := by
  constructor
  · intro grows i c low
    let c' : Fin 3 := ⟨c,Nat.lt_trans low (w i).isLt⟩
    obtain ⟨j,prior,eq⟩ := grows i c' low
    exact ⟨j,prior,congrArg Fin.val eq⟩
  · intro grows i c low
    obtain ⟨j,prior,eq⟩ := grows i c.val low
    exact ⟨j,prior,Fin.ext eq⟩

def listedColoring (g : ColorTableBridge.Graph) : Coloring := ⟨listed g,3⟩

def paletteView : ParsimoniousReduction PalettePermutations.normalizedProblem colorProblem where
  map := listedColoring
  witnesses g := {
    encode w := ⟨fun i => (w.val i).val,fun i => (w.val i).isLt,
      (color_growth w.val).mp w.property.2,(proper_listed g _).mp w.property.1⟩
    decode w := by
      let word : Fin g.n → Fin 3 := fun i => ⟨w.val i,w.property.1 i⟩
      exact ⟨word,(proper_listed g w.val).mpr w.property.2.2,(color_growth word).mpr w.property.2.1⟩
    decode_encode w := Subtype.ext (funext fun _ => Fin.ext rfl)
    encode_decode _ := rfl }

def threeComplement (g : ColorTableBridge.Graph) : CliquePartitionWords.Instance :=
  complemented (listed g) 3

def paletteComplement : ParsimoniousReduction PalettePermutations.normalizedProblem problem where
  map := threeComplement
  witnesses g := (paletteView.witnesses g).trans
    ((WitnessEquiv.refl _).restrict _ _ (complemented_valid (listed g) 3))

def fromThreeColoring : ParsimoniousReduction PalettePermutations.normalizedProblem problem :=
  paletteView.trans fromColoring

theorem emptyClause {f : CNF} (h : [] ∈ f.clauses) (w : Solutions satProblem f) : False :=
  SatPaletteCompiler.empty_no_model f h w

def allWords (f : CNF) (empty : f.clauses=[]) : WitnessEquiv (Solutions satProblem f) (Fin f.n → Bool) where
  encode w := w.val
  decode w := ⟨w,(PalomarBridge.satisfied_iff_all f w).mpr (by rw [empty]; rfl)⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def useMatching (matchFree : Bool) (f : CNF) : Prop :=
  f.clauses=[] ∧ (f.n=0 ∨ matchFree=true)

instance (matchFree : Bool) (f : CNF) : Decidable (useMatching matchFree f) := by
  unfold useMatching
  infer_instance

def emit (matchFree : Bool) (f : CNF) : CliquePartitionWords.Instance :=
  if [] ∈ f.clauses then rejected
  else if useMatching matchFree f then MatchingPartitions.target f.n
  else threeComplement (PalettePermutations.normalizedSat.map f)

def emitWitnesses (matchFree : Bool) (f : CNF) :
    WitnessEquiv (Solutions satProblem f) (Solutions problem (emit matchFree f)) := by
  unfold emit
  by_cases bad : []∈f.clauses
  · simp only [ite_eq_left bad]
    exact FiniteResolution.empty (emptyClause bad) (negative_empty rejected (by decide))
  · by_cases free : useMatching matchFree f
    · simp only [ite_eq_right bad,ite_eq_left free]
      exact (allWords f free.1).trans (MatchingPartitions.witnesses f.n)
    · simp only [ite_eq_right bad,ite_eq_right free]
      exact (PalettePermutations.normalizedSat.witnesses f).trans
        (paletteComplement.witnesses (PalettePermutations.normalizedSat.map f))

def prepared (matchFree : Bool) : ParsimoniousReduction satProblem problem :=
  ⟨emit matchFree,emitWitnesses matchFree⟩

def sat (matchFree : Bool) : ParsimoniousReduction satProblem problem :=
  PartitionNormalize.normalize.trans (prepared matchFree)

def three (matchFree : Bool) : ParsimoniousReduction NumericRoutes.threeSatProblem problem :=
  TypedCNF.inclusion.trans (sat matchFree)

end NPFormal.SatCliquePartitions
