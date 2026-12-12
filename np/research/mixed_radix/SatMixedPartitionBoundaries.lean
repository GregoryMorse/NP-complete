import SatMixedRoutes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatMixedPartitionBoundaries
open SatMixedSum SatMixedSumBounds
open SatSubsetSum (m Digit digitIndex)
open PositionalDigits
open PartitionCore (mass)
open NumericILP (SumInstance)

private theorem no_clause_index (p : CNF) (empty : p.clauses=[]) (j : Fin (m p)) : False := by
  have fits := j.isLt
  change j.val<p.clauses.length at fits
  simp [empty] at fits

def noClauseItems (p : CNF) (empty : p.clauses=[]) :
    WitnessEquiv (Item p) (SatSubsetSum.Item p) where
  encode := widen p
  decode
    | .inl a => .inl a
    | .inr a => False.elim (no_clause_index p empty a.1)
  decode_encode a := by
    cases a with
    | inl a => rfl
    | inr a => exact False.elim (no_clause_index p empty a.1)
  encode_decode a := by
    cases a with
    | inl a => rfl
    | inr a => exact False.elim (no_clause_index p empty a.1)

private theorem no_clause_radix (p : CNF) (empty : p.clauses=[]) (j : Digit p) :
    radix p j=base (SatDigitWitnesses.width p) := by
  cases j with
  | inl j => exact False.elim (no_clause_index p empty j)
  | inr i => simp [radix,SatDigitWitnesses.width,empty,UnsignedFields.maximum,base,cap,slackBits]

private theorem no_clause_target_digit (p : CNF) (empty : p.clauses=[]) (j : Digit p) :
    targetDigit p j=SatSubsetSum.targetDigit p j := by
  cases j with
  | inl j => exact False.elim (no_clause_index p empty j)
  | inr i => rfl

theorem no_clause_items (p : CNF) (empty : p.clauses=[]) :
    (SumNormalize.itemData (output p)).Perm (SumNormalize.itemData (SatSubsetSum.output p)) := by
  let a := output p
  let b := SatSubsetSum.output p
  let e : WitnessEquiv (Fin a.n) (Fin b.n) :=
    ((itemIndex p).symm.trans (noClauseItems p empty)).trans (SatSubsetSum.itemIndex p)
  have preserved (i : Fin a.n) : a.items i=b.items (e.encode i) := by
    change itemValue p ((itemIndex p).decode i)=SatSubsetSum.itemValue p
      ((SatSubsetSum.itemIndex p).decode ((SatSubsetSum.itemIndex p).encode (widen p ((itemIndex p).decode i))))
    rw [(SatSubsetSum.itemIndex p).decode_encode]
    unfold itemValue SatSubsetSum.itemValue
    rw [← MixedRadix.uniform]
    have same : radix p ∘ (digitIndex p).decode=fun _ => base (SatDigitWitnesses.width p) :=
      funext (fun j => no_clause_radix p empty ((digitIndex p).decode j))
    rw [same]
    congr 1
    funext j
    exact digits_agree p ((itemIndex p).decode i) _
  let cols := (finEnumeration a.n).map e
  have perm : cols.values.Perm (List.finRange b.n) :=
    (List.perm_ext_iff_of_nodup cols.nodup (List.nodup_finRange _)).mpr
      (fun _ => ⟨fun _ => List.mem_finRange _,fun _ => cols.complete _⟩)
  have listed := perm.map b.items
  change (List.map b.items ((List.finRange a.n).map e.encode)).Perm (List.map b.items (List.finRange b.n)) at listed
  rw [List.map_map,← (funext preserved : a.items=b.items ∘ e.encode)] at listed
  exact listed

theorem no_clause_target (p : CNF) (empty : p.clauses=[]) : target p=SatSubsetSum.target p := by
  unfold target SatSubsetSum.target
  rw [← MixedRadix.uniform]
  have same : radix p ∘ (digitIndex p).decode=fun _ => base (SatDigitWitnesses.width p) :=
    funext (fun j => no_clause_radix p empty ((digitIndex p).decode j))
  rw [same]
  congr 1
  funext j
  exact no_clause_target_digit p empty _

private theorem maximum_perm {a b : List Nat} (perm : a.Perm b) :
    UnsignedFields.maximum a=UnsignedFields.maximum b := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [UnsignedFields.maximum,ih]
  | swap _ _ _ => simp only [UnsignedFields.maximum,Nat.max_comm,Nat.max_left_comm]
  | trans _ _ left right => exact left.trans right

private def positiveVector (n total target largest : Nat) : Nat × Nat :=
  if total<target then (1,1)
  else if n=0 ∧ target=0 then (0,1)
  else (PartitionVectors.shapeN n total target,PartitionVectors.shapeBits total target largest)

private theorem positive_vector (s : SumInstance) (positive : ∀ i,0<s.items i) :
    PartitionVectors.vector s=positiveVector s.n (mass s.items) s.target
      (UnsignedFields.maximum (SumNormalize.itemData s)) := by
  have zero := PositivePartitionCodec.zero_count s positive
  have tags : ZeroSum.tagMass s=0 := by simp [ZeroSum.tagMass,zero]
  have outside : ¬(s.n=3 ∧ s.target=0 ∧ ∀ i,s.items i=0) := by
    intro h
    let first : Fin s.n := ⟨0,by omega⟩
    exact (Nat.ne_of_gt (positive first)) (h.2.2 first)
  simp [positiveVector,PartitionVectors.vector,PartitionVectors.baseVector,outside,PartitionVectors.expandedN,
    PartitionVectors.expandedBits,PartitionVectors.expandedMaximum,zero,tags]

theorem no_clause_vectors (p : CNF) (empty : p.clauses=[]) :
    PartitionVectors.vector (output p)=PartitionVectors.vector (SatSubsetSum.output p) := by
  let a := output p
  let b := SatSubsetSum.output p
  have perm := no_clause_items p empty
  have dims : a.n=b.n := by simpa [SumNormalize.itemData,a,b] using perm.length_eq
  have t : a.target=b.target := no_clause_target p empty
  have total : mass a.items=mass b.items := SelectedSums.permutation_mass perm
  rw [positive_vector a (fun i => SatMixedPartition.mixed_item_positive p ((itemIndex p).decode i)),
    positive_vector b (fun i => SatMixedPartition.uniform_item_positive p ((SatSubsetSum.itemIndex p).decode i))]
  let left := (a.n,mass a.items,a.target,UnsignedFields.maximum (SumNormalize.itemData a))
  let right := (b.n,mass b.items,b.target,UnsignedFields.maximum (SumNormalize.itemData b))
  have equal : left=right := by
    change (a.n,mass a.items,a.target,UnsignedFields.maximum (SumNormalize.itemData a))=
      (b.n,mass b.items,b.target,UnsignedFields.maximum (SumNormalize.itemData b))
    exact Prod.ext dims (Prod.ext total (Prod.ext t (maximum_perm perm)))
  exact congrArg (fun s : Nat × Nat × Nat × Nat => positiveVector s.1 s.2.1 s.2.2.1 s.2.2.2) equal

theorem rows_empty (p : CNF) (zero : p.n=0) (row : List (Literal p.n)) : row=[] := by
  cases row with
  | nil => rfl
  | cons l _ => exact Fin.elim0 (Fin.cast zero l.index)

theorem no_var_sizes (p : CNF) (zero : p.n=0) : (output p).n=0 ∧ (SatSubsetSum.output p).n=0 := by
  have all : ∀ row∈p.clauses,slackBits (List.length (row : List (Literal p.n)))=0 := by
    intro row _
    rw [rows_empty p zero row]
    change slackBits 0=0
    decide
  have sum : (p.clauses.map (fun row => slackBits row.length)).sum=0 := by
    generalize p.clauses=rows at all ⊢
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      rw [List.map_cons,List.sum_cons,all row List.mem_cons_self,ih (fun r mem => all r (List.mem_cons_of_mem _ mem))]
  have widths : (p.clauses.map List.length).sum=0 := by
    induction p.clauses with
    | nil => rfl
    | cons row rest ih => simp only [List.map_cons,List.sum_cons,rows_empty p zero row,List.length_nil,Nat.zero_add,ih]
  have maximum (xs : List Nat) (zeroes : xs.sum=0) : UnsignedFields.maximum xs=0 := by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.sum_cons] at zeroes
      simp [UnsignedFields.maximum,show x=0 by omega,ih (by omega)]
  have k : SatDigitWitnesses.width p=0 := maximum _ widths
  have q : SatSubsetSum.q p=0 := by change slackBits (SatDigitWitnesses.width p)=0; rw [k]; decide
  change size p=0 ∧ SatSubsetSum.size p=0
  rw [size_formula,SatSubsetSum.size,sum,q,Nat.mul_zero]
  omega

theorem no_var_vectors (p : CNF) (zero : p.n=0) :
    PartitionVectors.vector (output p)=PartitionVectors.vector (SatSubsetSum.output p) := by
  by_cases empty : p.clauses=[]
  · exact no_clause_vectors p empty
  have live : 0<m p := List.length_pos_iff.mpr empty
  let first : Fin (m p) := ⟨0,live⟩
  have tMix : 0<(output p).target := by
    change 0<target p
    apply MixedRadixBounds.positive_digit _ _ (fun j => Nat.zero_lt_of_lt (target_fits p ((digitIndex p).decode j)))
      ((digitIndex p).encode (.inl first))
    simp [targetDigit,Function.comp_def,(digitIndex p).decode_encode,cap,Nat.two_pow_pos]
  have tUni : 0<(SatSubsetSum.output p).target := Nat.lt_of_lt_of_le tMix (target_le p)
  have zeroMass (s : SumInstance) (none : s.n=0) : mass s.items=0 := by
    let xs := (List.finRange s.n).map s.items
    have length : xs.length=0 := by simp [xs,none]
    exact congrArg List.sum (List.length_eq_zero_iff.mp length)
  have sizes := no_var_sizes p zero
  rw [positive_vector _ (fun i => SatMixedPartition.mixed_item_positive p ((itemIndex p).decode i)),
    positive_vector _ (fun i => SatMixedPartition.uniform_item_positive p ((SatSubsetSum.itemIndex p).decode i))]
  simp [positiveVector,zeroMass _ sizes.1,zeroMass _ sizes.2,tMix,tUni]

theorem partition_order_all (p : CNF) :
    FiniteRouteFrontier.weak SatMixedRoutes.partMetrics
      ((SatMixedRoutes.toPartition .mixed).map p) ((SatMixedRoutes.toPartition .uniform).map p)=true := by
  by_cases live : 0<p.n
  · by_cases clauses : 0<m p
    · exact SatMixedRoutes.partition_order p live clauses
    · have empty : p.clauses=[] := List.length_eq_zero_iff.mp (by change ¬0<p.clauses.length at clauses; omega)
      have same := no_clause_vectors p empty
      rw [SatMixedRoutes.partition_map,SatMixedRoutes.partition_map,SatMixedRoutes.mix_map,SatMixedRoutes.uniform_map]
      simp [FiniteRouteFrontier.weak,SatMixedRoutes.partMetrics,(PartitionVectors.parameters _).1,
        (PartitionVectors.parameters _).2,PartitionVectors.payload,same]
  · have same := no_var_vectors p (by omega)
    rw [SatMixedRoutes.partition_map,SatMixedRoutes.partition_map,SatMixedRoutes.mix_map,SatMixedRoutes.uniform_map]
    simp [FiniteRouteFrontier.weak,SatMixedRoutes.partMetrics,(PartitionVectors.parameters _).1,
      (PartitionVectors.parameters _).2,PartitionVectors.payload,same]

end NPFormal.SatMixedPartitionBoundaries
