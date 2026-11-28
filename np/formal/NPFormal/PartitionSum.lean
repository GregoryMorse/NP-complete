import NPFormal.PartitionCore
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionSum
open PartitionCore

structure Instance where
  n : Nat
  items : Fin n → Nat
  itemBits : Nat
  itemBitsPositive : 0<itemBits
  itemsFit : ∀ i, items i<2^itemBits
  itemsPositive : ∀ i, 0<items i

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.n → Bool
  valid p w := truth p.items w=true

abbrev SumModels (p : NumericILP.SumInstance) :=
  {w : Fin p.n → Bool // NumericILP.sumTruth p w=true}

def emptySum (bits : Nat) (positive : 0<bits) (target : Nat) : NumericILP.SumInstance where
  n := 0
  items := Fin.elim0
  target := target
  itemBits := bits
  targetBits := BinaryWidths.width target
  itemBitsPositive := positive
  targetBitsPositive := BinaryWidths.positive target
  itemsFit i := Fin.elim0 i
  targetFits := BinaryWidths.fits target

def tailSum {n : Nat} (items : Fin (n+1) → Nat) (bits : Nat) (positive : 0<bits)
    (fit : ∀ i, items i<2^bits) : NumericILP.SumInstance where
  n := n
  items i := items i.succ
  target := mass items/2
  itemBits := bits
  targetBits := BinaryWidths.width (mass items/2)
  itemBitsPositive := positive
  targetBitsPositive := BinaryWidths.positive (mass items/2)
  itemsFit i := fit i.succ
  targetFits := BinaryWidths.fits (mass items/2)

/-- Retained pre-packing partition-to-Subset Sum reference constructor. -/
def output : Instance → NumericILP.SumInstance
  | ⟨0,_,bits,positive,_,_⟩ => emptySum bits positive 0
  | ⟨_+1,items,bits,positive,fit,_⟩ =>
    if mass items%2=1 then emptySum bits positive 1 else tailSum items bits positive fit

def witnesses (p : Instance) :
    WitnessEquiv (Solutions problem p) (Solutions NumericILP.sumProblem (output p)) := by
  rcases p with ⟨n,items,bits,positive,fit,itemPositive⟩
  cases n with
  | zero =>
    refine FiniteResolution.singleton ⟨Fin.elim0,by rfl⟩ ?_ ⟨Fin.elim0,by rfl⟩ ?_
    all_goals
      intro w
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
  | succ n =>
    change WitnessEquiv (Model items) (SumModels
      (if mass items%2=1 then emptySum bits positive 1 else tailSum items bits positive fit))
    by_cases odd : mass items%2=1
    · rw [ite_eq_left odd]
      exact FiniteResolution.empty (fun w => odd_rejects items odd w.val w.property)
        (fun w => by
          have good := w.property
          simp [NumericILP.sumProblem,NumericILP.sumTruth,emptySum,LinearPairs.naturalValue] at good)
    · rw [ite_eq_right odd]
      have even : mass items%2=0 := by have := Nat.mod_lt (mass items) (by decide : 0<2);omega
      exact tailWitnesses items even

def reduction : ParsimoniousReduction problem NumericILP.sumProblem where
  map := output
  witnesses := witnesses

theorem count_eq (p : Instance) :
    CountCubes.count (NumericILP.sumTruth (output p))=CountCubes.count (truth p.items) := by
  have counted := count_of_equiv (NumericILP.sumTruth (output p)) (witnesses p)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (truth p.items))
  exact counted.trans (FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (truth p.items))

theorem variables (p : Instance) :
    (output p).n=if p.n=0 ∨ mass p.items%2=1 then 0 else p.n-1 := by
  rcases p with ⟨n,items,bits,positive,fit,itemPositive⟩
  cases n with
  | zero => rfl
  | succ n =>
    by_cases odd : mass items%2=1 <;> simp [output,odd,emptySum,tailSum]

theorem target (p : Instance) :
    (output p).target=if p.n=0 then 0 else if mass p.items%2=1 then 1 else mass p.items/2 := by
  rcases p with ⟨n,items,bits,positive,fit,itemPositive⟩
  cases n with
  | zero => rfl
  | succ n =>
    by_cases odd : mass items%2=1 <;> simp [output,odd,emptySum,tailSum]

theorem fields (p : Instance) : (output p).itemBits=p.itemBits ∧
    (output p).targetBits=BinaryWidths.width (output p).target := by
  rcases p with ⟨n,items,bits,positive,fit,itemPositive⟩
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n =>
    by_cases odd : mass items%2=1 <;> simp [output,odd,emptySum,tailSum]

theorem parameters (p : Instance) :
    (output p).n=(if p.n=0 ∨ mass p.items%2=1 then 0 else p.n-1) ∧
    (output p).target=(if p.n=0 then 0 else if mass p.items%2=1 then 1 else mass p.items/2) ∧
    (output p).itemBits=p.itemBits ∧
    (output p).targetBits=BinaryWidths.width (output p).target :=
  ⟨variables p,target p,(fields p).1,(fields p).2⟩

theorem raw_count_recovery (p : Instance) :
    CountCubes.count (raw p.items)=CountCubes.count (NumericILP.sumTruth (output p))*
      (if p.n=0 then 1 else 2) := by
  rw [count_eq]
  rcases p with ⟨n,items,bits,positive,fit,itemPositive⟩
  cases n with
  | zero =>
    simp only [ite_true,Nat.mul_one]
    exact (empty_counts items).1.trans (empty_counts items).2.symm
  | succ n => simpa only [Nat.succ_ne_zero,ite_false] using raw_count items

theorem even_output {n : Nat} (items : Fin (n+1) → Nat) (bits : Nat) (positive : 0<bits)
    (fit : ∀ i, items i<2^bits) (itemPositive : ∀ i, 0<items i) (even : mass items%2=0) :
    output ⟨n+1,items,bits,positive,fit,itemPositive⟩=tailSum items bits positive fit := by
  simp [output,even]

theorem odd_output {n : Nat} (items : Fin (n+1) → Nat) (bits : Nat) (positive : 0<bits)
    (fit : ∀ i, items i<2^bits) (itemPositive : ∀ i, 0<items i) (odd : mass items%2=1) :
    output ⟨n+1,items,bits,positive,fit,itemPositive⟩=emptySum bits positive 1 := by
  simp [output,odd]

theorem target_field_minimum (p : Instance) (bits : Nat) (positive : 0<bits)
    (fit : (output p).target<2^bits) : (output p).targetBits≤bits := by
  rw [(fields p).2]
  exact BinaryWidths.minimum (output p).target bits positive fit

def payload (p : Instance) : Nat := (output p).n*(output p).itemBits+(output p).targetBits

theorem payload_vector (p : Instance) : payload p=
    (if p.n=0 ∨ mass p.items%2=1 then 0 else p.n-1)*p.itemBits+
      BinaryWidths.width (if p.n=0 then 0 else if mass p.items%2=1 then 1 else mass p.items/2) := by
  simp only [payload,variables,(fields p).1,(fields p).2,target]

theorem bounded_sum {A : Type} (xs : List A) (items : A → Nat) (bound : Nat)
    (fit : ∀ i∈xs, items i≤bound) : (xs.map items).sum≤xs.length*bound := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have head := fit a (by simp)
    have tail := ih (fun i member => fit i (by simp [member]))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      using Nat.add_le_add head tail

theorem cardinal_power (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

theorem mass_field_bound (p : Instance) : mass p.items<2^(p.n+p.itemBits) := by
  have source := bounded_sum (List.finRange p.n) p.items (2^p.itemBits)
    (fun i _ => Nat.le_of_lt (p.itemsFit i))
  simp only [List.length_finRange] at source
  have powerPositive : 0<2^p.itemBits := Nat.two_pow_pos _
  have strict : mass p.items<(p.n+1)*2^p.itemBits := by
    change ((List.finRange p.n).map p.items).sum<(p.n+1)*2^p.itemBits
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have scale := Nat.mul_le_mul_right (2^p.itemBits) (cardinal_power p.n)
  rw [← Nat.pow_add] at scale
  exact Nat.lt_of_lt_of_le strict scale

theorem target_le_mass (p : Instance) : (output p).target≤mass p.items := by
  rw [target]
  split
  · omega
  · split <;> omega

theorem target_width_bound (p : Instance) : (output p).targetBits≤p.n+p.itemBits := by
  rw [(fields p).2]
  exact BinaryWidths.minimum (output p).target (p.n+p.itemBits)
    (by have := p.itemBitsPositive;omega)
    (Nat.lt_of_le_of_lt (target_le_mass p) (mass_field_bound p))

theorem payload_bound (p : Instance) : payload p≤p.n*p.itemBits+(p.n+p.itemBits) := by
  have variablesBound : (output p).n≤p.n := by rw [variables];split <;> omega
  simp only [payload,(fields p).1]
  exact Nat.add_le_add (Nat.mul_le_mul_right p.itemBits variablesBound) (target_width_bound p)

end NPFormal.PartitionSum
