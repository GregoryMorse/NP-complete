import NPFormal.Numeric.AnchorPartition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SingleAnchor
open PartitionCore

def flip (n : Nat) : WitnessEquiv (Fin n → Bool) (Fin n → Bool) :=
  ⟨complement,complement,complement_involutive,complement_involutive⟩

def lowItems {n : Nat} (a : Fin n → Nat) (target : Nat) : Fin (n+1) → Nat :=
  Fin.cases (mass a-2*target) a

def highItems {n : Nat} (a : Fin n → Nat) (target : Nat) : Fin (n+1) → Nat :=
  Fin.cases (2*target-mass a) a

theorem low_mass {n : Nat} (a : Fin n → Nat) (target : Nat) (low : 2*target<mass a) :
    mass (lowItems a target)=2*(mass a-target) := by
  unfold SingleAnchor.lowItems
  rw [AnchorCore.mass_cons]
  omega

theorem high_mass {n : Nat} (a : Fin n → Nat) (target : Nat) (high : mass a<2*target) :
    mass (highItems a target)=2*target := by
  unfold SingleAnchor.highItems
  rw [AnchorCore.mass_cons]
  omega

theorem low_tail {n : Nat} (a : Fin n → Nat) (target : Nat) (low : 2*target<mass a)
    (w : Fin n → Bool) : tailTruth (lowItems a target) w=decide (weight a w=mass a-target) := by
  have half : mass (lowItems a target)/2=mass a-target := by rw [low_mass a target low];omega
  change decide (weight a w=mass (lowItems a target)/2)=_
  rw [half]

theorem high_tail {n : Nat} (a : Fin n → Nat) (target : Nat) (high : mass a<2*target)
    (w : Fin n → Bool) : tailTruth (highItems a target) w=decide (weight a w=target) := by
  have half : mass (highItems a target)/2=target := by rw [high_mass a target high];omega
  change decide (weight a w=mass (highItems a target)/2)=_
  rw [half]

def lowWitnesses {n : Nat} (a : Fin n → Nat) (target : Nat) (low : 2*target<mass a) :
    WitnessEquiv {w : Fin n → Bool // weight a w=target} (Model (lowItems a target)) :=
  ((flip n).restrict (fun w => weight a w=target) (fun w => tailTruth (lowItems a target) w=true)
    (fun w => by
      change weight a w=target ↔ tailTruth (lowItems a target) (complement w)=true
      rw [low_tail a target low]
      simp only [decide_eq_true_eq]
      have balance := complement_weight a w
      omega)).trans
    (tailWitnesses (lowItems a target) (by rw [low_mass a target low];omega)).symm

def highWitnesses {n : Nat} (a : Fin n → Nat) (target : Nat) (high : mass a<2*target) :
    WitnessEquiv {w : Fin n → Bool // weight a w=target} (Model (highItems a target)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict (fun w => weight a w=target)
    (fun w => tailTruth (highItems a target) w=true) (fun w => by
      change weight a w=target ↔ tailTruth (highItems a target) w=true
      rw [high_tail a target high]
      exact ⟨decide_eq_true,of_decide_eq_true⟩)).trans
    (tailWitnesses (highItems a target) (by rw [high_mass a target high];omega)).symm

theorem one_anchor_equation {n : Nat} (a : Fin n → Nat) (anchor : Nat) (w : Fin n → Bool) :
    truth (Fin.cases anchor a) (Fin.cases false w)=true ↔ 2*weight a w=anchor+mass a := by
  rw [truth_iff]
  simp only [Fin.cases_zero,PartitionCore.weight_cons,Fin.cases_succ,
    Bool.false_eq_true,ite_false,Nat.zero_add,AnchorCore.mass_cons,true_and]

theorem identity_anchor_unique {n : Nat} (a : Fin n → Nat) (target anchor : Nat)
    (positive : 0<anchor) (w : Fin n → Bool) (source : weight a w=target)
    (image : truth (Fin.cases anchor a) (Fin.cases false w)=true) :
    mass a<2*target ∧ anchor=2*target-mass a := by
  have equation := (one_anchor_equation a anchor w).mp image
  rw [source] at equation
  omega

theorem complement_anchor_unique {n : Nat} (a : Fin n → Nat) (target anchor : Nat)
    (positive : 0<anchor) (w : Fin n → Bool) (source : weight a w=target)
    (image : truth (Fin.cases anchor a) (Fin.cases false (complement w))=true) :
    2*target<mass a ∧ anchor=mass a-2*target := by
  have equation := (one_anchor_equation a anchor (complement w)).mp image
  have balance := complement_weight a w
  omega

theorem balanced_one_anchor_impossible {n : Nat} (a : Fin n → Nat) (target anchor : Nat)
    (balanced : mass a=2*target) (positive : 0<anchor) (w : Fin n → Bool)
    (source : weight a w=target) :
    truth (Fin.cases anchor a) (Fin.cases false w)≠true ∧
    truth (Fin.cases anchor a) (Fin.cases false (complement w))≠true := by
  constructor
  · intro image
    have wrong := (identity_anchor_unique a target anchor positive w source image).1
    omega
  · intro image
    have wrong := (complement_anchor_unique a target anchor positive w source image).1
    omega

def pack {n : Nat} (a : Fin n → Nat) (positive : ∀ i,0<a i) : PartitionSum.Instance where
  n := n
  items := a
  itemBits := UnsignedFields.field ((List.finRange n).map a)
  itemBitsPositive := UnsignedFields.positive _
  itemsFit i := UnsignedFields.fits _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  itemsPositive := positive

def lowOutput (p : NumericILP.SumInstance) (weights : ∀ i,0<p.items i) (low : 2*p.target<mass p.items) :
    PartitionSum.Instance := pack (lowItems p.items p.target) (fun i => by
  refine Fin.cases ?_ (fun j => weights j) i
  change 0<mass p.items-2*p.target
  omega)

def highOutput (p : NumericILP.SumInstance) (weights : ∀ i,0<p.items i) (high : mass p.items<2*p.target) :
    PartitionSum.Instance := pack (highItems p.items p.target) (fun i => by
  refine Fin.cases ?_ (fun j => weights j) i
  change 0<2*p.target-mass p.items
  omega)

def lowOrdinary (p : NumericILP.SumInstance) (weights : ∀ i,0<p.items i) (low : 2*p.target<mass p.items) :
    WitnessEquiv (Solutions NumericILP.sumProblem p) (Solutions PartitionSum.problem (lowOutput p weights low)) :=
  (AnchorPartition.sourceWitnesses p).trans (lowWitnesses p.items p.target low)

def highOrdinary (p : NumericILP.SumInstance) (weights : ∀ i,0<p.items i) (high : mass p.items<2*p.target) :
    WitnessEquiv (Solutions NumericILP.sumProblem p) (Solutions PartitionSum.problem (highOutput p weights high)) :=
  (AnchorPartition.sourceWitnesses p).trans (highWitnesses p.items p.target high)

theorem packed_cons_parameters {n : Nat} (a : Fin n → Nat) (anchor : Nat)
    (positive : ∀ i,0<Fin.cases anchor a i) :
    (pack (Fin.cases anchor a) positive).n=n+1 ∧
    (pack (Fin.cases anchor a) positive).itemBits=BinaryWidths.width
      (max anchor (UnsignedFields.maximum ((List.finRange n).map a))) := by
  refine ⟨rfl,?_⟩
  change UnsignedFields.field ((List.finRange (n+1)).map (Fin.cases anchor a))=_
  rw [UnsignedFields.field_eq_width_maximum]
  simp [List.finRange_succ,List.map_map,Function.comp_def,UnsignedFields.maximum]

theorem field_minimum {n : Nat} (a : Fin n → Nat) (weights : ∀ i,0<a i) (bits : Nat)
    (positive : 0<bits) (fit : ∀ i,a i<2^bits) : (pack a weights).itemBits≤bits := by
  apply UnsignedFields.minimum _ bits positive
  intro value member
  obtain ⟨i,_,same⟩ := List.mem_map.mp member
  subst value
  exact fit i

theorem low_count (p : NumericILP.SumInstance) (weights : ∀ i,0<p.items i) (low : 2*p.target<mass p.items) :
    CountCubes.count (truth (lowOutput p weights low).items)=CountCubes.count (NumericILP.sumTruth p) := by
  have counted := count_of_equiv (truth (lowOutput p weights low).items) (lowOrdinary p weights low)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (NumericILP.sumTruth p))
  exact counted.trans (FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (NumericILP.sumTruth p))

theorem high_count (p : NumericILP.SumInstance) (weights : ∀ i,0<p.items i) (high : mass p.items<2*p.target) :
    CountCubes.count (truth (highOutput p weights high).items)=CountCubes.count (NumericILP.sumTruth p) := by
  have counted := count_of_equiv (truth (highOutput p weights high).items) (highOrdinary p weights high)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (NumericILP.sumTruth p))
  exact counted.trans (FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (NumericILP.sumTruth p))

theorem low_raw_count (p : NumericILP.SumInstance) (weights : ∀ i,0<p.items i) (low : 2*p.target<mass p.items) :
    CountCubes.count (raw (lowOutput p weights low).items)=CountCubes.count (NumericILP.sumTruth p)*2 :=
  (raw_count (lowItems p.items p.target)).trans (congrArg (fun k => k*2) (low_count p weights low))

theorem high_raw_count (p : NumericILP.SumInstance) (weights : ∀ i,0<p.items i) (high : mass p.items<2*p.target) :
    CountCubes.count (raw (highOutput p weights high).items)=CountCubes.count (NumericILP.sumTruth p)*2 :=
  (raw_count (highItems p.items p.target)).trans (congrArg (fun k => k*2) (high_count p weights high))

theorem anchor_field_dominance {n : Nat} (a : Fin n → Nat) (target anchor : Nat)
    (bounded : anchor≤mass a+1-target ∨ anchor≤target+1) :
    UnsignedFields.field (anchor::((List.finRange n).map a))≤
      UnsignedFields.field (AnchorPartition.data a target 1) := by
  rw [AnchorPartition.data_vector]
  simp only [UnsignedFields.field]
  refine Nat.max_le.mpr ⟨?_,Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  rcases bounded with left | right
  · exact Nat.le_trans (UnsignedFields.width_mono _ _ left) (Nat.le_max_left _ _)
  · exact Nat.le_trans (UnsignedFields.width_mono _ _ right)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem one_anchor_payload_strict {n : Nat} (a : Fin n → Nat) (target anchor : Nat)
    (bounded : anchor≤mass a+1-target ∨ anchor≤target+1) :
    (n+1)*UnsignedFields.field (anchor::((List.finRange n).map a))<
      (n+2)*UnsignedFields.field (AnchorPartition.data a target 1) :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (n+1) (anchor_field_dominance a target anchor bounded))
    (Nat.mul_lt_mul_of_pos_right (by omega) (UnsignedFields.positive _))

theorem low_payload_strict {n : Nat} (a : Fin n → Nat) (target : Nat) :
    (n+1)*UnsignedFields.field ((mass a-2*target)::((List.finRange n).map a))<
      (n+2)*UnsignedFields.field (AnchorPartition.data a target 1) :=
  one_anchor_payload_strict a target _ (Or.inl (by omega))

theorem high_payload_strict {n : Nat} (a : Fin n → Nat) (target : Nat) (feasible : target≤mass a) :
    (n+1)*UnsignedFields.field ((2*target-mass a)::((List.finRange n).map a))<
      (n+2)*UnsignedFields.field (AnchorPartition.data a target 1) :=
  one_anchor_payload_strict a target _ (Or.inr (by omega))

def emptyPartition : PartitionSum.Instance := pack Fin.elim0 (fun i => Fin.elim0 i)

def emptyOrdinary (p : NumericILP.SumInstance) (empty : p.n=0) (zero : p.target=0) :
    WitnessEquiv (Solutions NumericILP.sumProblem p) (Solutions PartitionSum.problem emptyPartition) := by
  rcases p with ⟨n,a,target,bA,bT,hA,hT,fitA,fitT⟩
  change n=0 at empty
  change target=0 at zero
  subst n
  subst target
  refine FiniteResolution.singleton ⟨Fin.elim0,by rfl⟩ ?_ ⟨Fin.elim0,by rfl⟩ ?_
  all_goals
    intro w
    apply Subtype.ext
    funext i
    exact Fin.elim0 i

theorem empty_parameters : emptyPartition.n=0 ∧ emptyPartition.itemBits=1 ∧
    emptyPartition.n*emptyPartition.itemBits=0 := ⟨rfl,rfl,rfl⟩

theorem empty_counts : CountCubes.count (truth emptyPartition.items)=1 ∧
    CountCubes.count (raw emptyPartition.items)=1 :=
  ⟨(PartitionCore.empty_counts _).2,(PartitionCore.empty_counts _).1⟩

theorem empty_format_minimum (q : PartitionSum.Instance) : emptyPartition.n≤q.n ∧
    emptyPartition.itemBits≤q.itemBits ∧ emptyPartition.n*emptyPartition.itemBits≤q.n*q.itemBits := by
  have bits : 1≤q.itemBits := q.itemBitsPositive
  exact ⟨Nat.zero_le _,bits,Nat.zero_le _⟩

end NPFormal.SingleAnchor
