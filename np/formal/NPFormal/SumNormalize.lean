import NPFormal.UnsignedFields
import NPFormal.NumericILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SumNormalize
open NumericILP

def itemData (p : SumInstance) : List Nat := (List.finRange p.n).map p.items

def newTarget (p : SumInstance) : Nat := if p.n=0 ∧ p.target≠0 then 1 else p.target

def output (p : SumInstance) : SumInstance where
  n := p.n
  items := p.items
  target := newTarget p
  itemBits := UnsignedFields.field (itemData p)
  targetBits := BinaryWidths.width (newTarget p)
  itemBitsPositive := UnsignedFields.positive _
  targetBitsPositive := BinaryWidths.positive _
  itemsFit i := UnsignedFields.fits _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  targetFits := BinaryWidths.fits _

theorem semantics (p : SumInstance) (w : Fin p.n → Bool) : sumTruth (output p) w=sumTruth p w := by
  by_cases empty : p.n=0
  · rcases p with ⟨n,items,target,bA,bT,hA,hT,fitA,fitT⟩
    change n=0 at empty
    subst n
    by_cases zero : target=0 <;>
      simp [sumTruth,output,newTarget,LinearPairs.naturalValue,zero] <;> omega
  · simp [sumTruth,output,newTarget,empty]

def witnesses (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p) (Solutions sumProblem (output p)) :=
  (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => by
    change sumTruth p w=true ↔ sumTruth (output p) w=true
    rw [semantics])

def reduction : ParsimoniousReduction sumProblem sumProblem where
  map := output
  witnesses := witnesses

theorem count_eq (p : SumInstance) : CountCubes.count (sumTruth (output p))=CountCubes.count (sumTruth p) :=
  congrArg CountCubes.count (funext (semantics p))

theorem target_le (p : SumInstance) : newTarget p≤p.target := by
  unfold newTarget
  split <;> omega

theorem fields_minimum (p : SumInstance) (bA bT : Nat) (positiveA : 0<bA) (positiveT : 0<bT)
    (fitA : ∀ i, p.items i<2^bA) (fitT : newTarget p<2^bT) :
    (output p).itemBits≤bA ∧ (output p).targetBits≤bT := by
  refine ⟨UnsignedFields.minimum (itemData p) bA positiveA ?_,
    BinaryWidths.minimum (newTarget p) bT positiveT fitT⟩
  intro value member
  obtain ⟨i,_,same⟩ := List.mem_map.mp member
  subst value
  exact fitA i

theorem field_dominance (p : SumInstance) :
    (output p).itemBits≤p.itemBits ∧ (output p).targetBits≤p.targetBits :=
  fields_minimum p p.itemBits p.targetBits p.itemBitsPositive p.targetBitsPositive p.itemsFit
    (Nat.lt_of_le_of_lt (target_le p) p.targetFits)

def payload (p : SumInstance) : Nat := p.n*p.itemBits+p.targetBits

theorem payload_dominance (p : SumInstance) : payload (output p)≤payload p := by
  exact Nat.add_le_add (Nat.mul_le_mul_left p.n (field_dominance p).1) (field_dominance p).2

theorem parameters (p : SumInstance) : (output p).n=p.n ∧ (output p).items=p.items ∧
    (output p).target=(if p.n=0 ∧ p.target≠0 then 1 else p.target) ∧
    (output p).itemBits=UnsignedFields.field (itemData p) ∧
    (output p).targetBits=BinaryWidths.width (newTarget p) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem empty_fields (p : SumInstance) (empty : p.n=0) :
    (output p).itemBits=1 ∧ (output p).targetBits=1 ∧ payload (output p)=1 := by
  rcases p with ⟨n,items,target,bA,bT,hA,hT,fitA,fitT⟩
  change n=0 at empty
  subst n
  by_cases zero : target=0 <;>
    simp [output,newTarget,itemData,UnsignedFields.field,payload,zero,BinaryWidths.zero,BinaryWidths.one]

theorem minimum_payload (p : SumInstance) : 1≤payload p := by
  have positive := p.targetBitsPositive
  unfold payload
  omega

theorem empty_payload_optimum (p q : SumInstance) (empty : p.n=0) : payload (output p)≤payload q := by
  rw [(empty_fields p empty).2.2]
  exact minimum_payload q

theorem item_field_formula (p : SumInstance) :
    (output p).itemBits=BinaryWidths.width (UnsignedFields.maximum (itemData p)) :=
  UnsignedFields.field_eq_width_maximum _

theorem idempotent (p : SumInstance) : output (output p)=output p := by
  by_cases empty : p.n=0 <;> by_cases zero : p.target=0 <;>
    simp [output,newTarget,itemData,empty,zero]

end NPFormal.SumNormalize
