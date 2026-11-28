import NPFormal.SubsetChecked
import NPFormal.ILPCountBounds
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.SubsetOR
open SubsetDuality SubsetRows SubsetKernels SubsetPolaritySelection VertexSubsets

def source (n : Nat) : Instance := ⟨⟨n,fun _ _ => false,fun _ _ => rfl⟩,1⟩
def raw (n : Nat) := rowOutput .independent (source n) true

theorem conflicts_empty (n : Nat) : conflicts .independent (source n)=[] := by
  simp [conflicts,conflictGraph,toggleGraph,isClique,source,FiniteGraphCounts.edges]

theorem valid_iff (n : Nat) (w : Fin n → Bool) : valid .independent (source n) w ↔ ORFamily.source n w=true := by
  have independent : VertexSubsets.independent (source n).graph w := by
    intro u v _ edge
    simp [source] at edge
  change (1≤(card w : Int) ∧ VertexSubsets.independent (source n).graph w) ↔ _
  rw [and_iff_left independent]
  change _ ↔ (List.finRange n).any w=true
  rw [FiniteRegions.any_positive]
  change 1≤(card w : Int) ↔ 0<card w
  omega

def sourceWitnesses (n : Nat) : WitnessEquiv (Solutions (problem .independent) (source n))
    {w : Fin n → Bool // ORFamily.source n w=true} where
  encode w := ⟨w.val,(valid_iff n w.val).mp w.property⟩
  decode w := ⟨w.val,(valid_iff n w.val).mpr w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def productionWitnesses (n : Nat) : WitnessEquiv {w : Fin n → Bool // ORFamily.source n w=true}
    (Solutions BinaryILP.problem (SubsetChecked.production .independent (source n) .payload)) :=
  (sourceWitnesses n).symm.trans ((SubsetChecked.reduction .independent .payload).witnesses (source n))

theorem production_count (n : Nat) : ILPCountBounds.models
    (SubsetChecked.production .independent (source n) .payload)=2^n-1 := by
  classical
  let target := SubsetChecked.production .independent (source n) .payload
  letI : BEq (Solutions BinaryILP.problem target) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions BinaryILP.problem target) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  let e : WitnessEquiv {w : Fin n → Bool // ORFamily.source n w=true} (Solutions BinaryILP.problem target) :=
    productionWitnesses n
  have counted := witness_count_eq e
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (ORFamily.source n))
    (ILPCountBounds.modelEnumeration target)
  have rawCount : CountCubes.count (ORFamily.source n)=ILPCountBounds.models target := by
    simpa only [FiniteModels.filterEnumeration_length,ILPCountBounds.modelEnumeration_length,CountCubes.count] using counted
  exact rawCount.symm.trans (ORFamily.source_count n)

theorem raw_rows (n : Nat) : (raw n).rows=[⟨fun _ => -1,-1⟩] := by
  unfold raw rowOutput rows edgeRows
  rw [conflicts_empty]
  rfl

theorem raw_parameters (n : Nat) : (raw n).n=n ∧ (raw n).rows.length=1 ∧
    (raw n).coefficientBits=1 ∧ (raw n).rhsBits=1 ∧ BinaryILP.payload (raw n)=n+1 := by
  have rows := raw_rows n
  have a : (raw n).coefficientBits=1 := by
    change SignedWidths.fieldWidth (BinaryILP.coefficientData n (raw n).rows)=1
    rw [rows]
    change SignedWidths.fieldWidth (((List.finRange n).map (fun _ => (-1 : Int)))++[])=1
    rw [List.append_nil,List.map_const',List.length_finRange,SignedWidths.field_replicate,SignedWidths.minus_one_width]
    split <;> rfl
  have b : (raw n).rhsBits=1 := by
    change SignedWidths.fieldWidth (BinaryILP.rhsData (raw n).rows)=1
    rw [rows]
    simp [BinaryILP.rhsData,SignedWidths.field_singleton,SignedWidths.minus_one_width]
  refine ⟨rfl,by rw [rows];rfl,a,b,?_⟩
  unfold BinaryILP.payload
  rw [rows,a,b]
  change n*1*1+1*1=n+1
  omega

theorem regular (n : Nat) (large : 2≤n) : Regular .independent (source n) := by
  constructor
  · change decide ((n : Int)<1)=false
    have absent : ¬(n : Int)<1 := by omega
    simp only [absent,decide_false]
  · change decide ((1 : Int)=(n : Int))=false
    have absent : (1 : Int)≠(n : Int) := by omega
    simp only [absent,decide_false]

theorem production_eq_raw (n : Nat) (large : 2≤n) :
    SubsetChecked.production .independent (source n) .payload=raw n := by
  have none := conflicts_empty n
  have skip : ¬SubsetChecked.Eligible .independent (source n) .payload := by
    intro h
    exact h.2.2.2.1 none
  unfold SubsetChecked.production
  rw [SubsetChecked.fallback _ _ _ _ skip]
  rw [SubsetPolaritySelection.payload_empty .independent (source n) (regular n large)
    (by simp [keepCard,isCover,source]) none]
  change SubsetFieldWidths.emitted .independent (source n) true (fun _ => false)=raw n
  exact SubsetFieldWidths.zero_output .independent (source n) true

theorem production_dense_optimal (n : Nat) (large : 2≤n) (p : BinaryILP.Instance) (q : Nat)
    (positive : 0<q) (count : ILPCountBounds.models p=(2^n-1)*q) :
    let target := SubsetChecked.production .independent (source n) .payload
    target.n≤p.n ∧ target.rows.length≤p.rows.length ∧ target.coefficientBits≤p.coefficientBits ∧
      target.rhsBits≤p.rhsBits ∧ BinaryILP.payload target≤BinaryILP.payload p := by
  dsimp only
  rw [production_eq_raw n large]
  have fields := raw_parameters n
  have lower := ILPCountBounds.vector_lower p n q large positive count
  rw [fields.2.1,fields.2.2.1,fields.2.2.2.1,fields.2.2.2.2,fields.1]
  exact lower

end NPFormal.SubsetOR
