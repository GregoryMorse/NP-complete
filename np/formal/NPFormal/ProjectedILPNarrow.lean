import NPFormal.ProjectedILP
import NPFormal.NumericILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ProjectedILPNarrow
open BinaryILP ProjectedILP

def rows (h : Nat) : List (ProjectedRow (h+1)) :=
  [⟨1,1,IntegerSums.delta (Fin.last h) (-1),0⟩,⟨-1,-1,fun _ => 0,-1⟩]

theorem private_lhs (h : Nat) (w : Fin (h+1) → Bool) :
    IntegerSums.dot (List.finRange (h+1)) (IntegerSums.delta (Fin.last h) (-1)) w=
      -IntegerSums.bit (w (Fin.last h)) := by
  simpa only [Int.neg_one_mul] using IntegerSums.dot_point (List.finRange (h+1))
    (List.nodup_finRange (h+1)) (Fin.last h) (List.mem_finRange _) (-1) w

theorem fiber_semantics (h : Nat) (w : Fin (h+1) → Bool) (x y : Bool) :
    fiberTruth (rows h) x y w=true ↔ x≠y ∧ w (Fin.last h)=true := by
  cases x <;> cases y <;> cases flag : w (Fin.last h) <;>
    simp [fiberTruth,rows,private_lhs,IntegerSums.dot_constant,IntegerSums.bit,flag]

theorem fiber_boolean (h : Nat) (w : Fin (h+1) → Bool) (x y : Bool) :
    fiberTruth (rows h) x y w=(decide (x≠y) && w (Fin.last h)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact fiber_semantics h w x y

theorem realize_semantics {h : Nat} (rs : List (ProjectedRow h)) (w : Fin h → Bool) (x y : Bool) :
    accepts (realize rs) (Fin.lastCases y (Fin.lastCases x w)) ↔ fiberTruth rs x y w=true := by
  have rowValue (r : ProjectedRow h) : (realizeRow r).lhs (Fin.lastCases y (Fin.lastCases x w))=
      r.first*IntegerSums.bit x+r.second*IntegerSums.bit y+
        IntegerSums.dot (List.finRange h) r.privateCoefficient w := by
    simpa only [matrixRow_realize] using matrixRow_lhs (realizeRow r) w x y
  change ((rs.map realizeRow).all (fun r => decide (r.lhs (Fin.lastCases y (Fin.lastCases x w))≤r.rhs)))=true ↔
    rs.all (fun r => decide (r.first*IntegerSums.bit x+r.second*IntegerSums.bit y+
      IntegerSums.dot (List.finRange h) r.privateCoefficient w≤r.rhs))=true
  have agree (r : ProjectedRow h) :
      decide ((realizeRow r).lhs (Fin.lastCases y (Fin.lastCases x w))≤(realizeRow r).rhs)=
        decide (r.first*IntegerSums.bit x+r.second*IntegerSums.bit y+
          IntegerSums.dot (List.finRange h) r.privateCoefficient w≤r.rhs) := by
    rw [rowValue]
    rfl
  simp only [List.all_map,Function.comp_def,agree]

theorem actual_semantics (h : Nat) (w : Fin (h+1) → Bool) (x y : Bool) :
    accepts (realize (rows h)) (Fin.lastCases y (Fin.lastCases x w)) ↔ x≠y ∧ w (Fin.last h)=true :=
  (realize_semantics (rows h) w x y).trans (fiber_semantics h w x y)

def extension (h : Nat) :
    WitnessEquiv {s : (Bool × Bool) × (Fin h → Bool) // decide (s.1.1≠s.1.2)=true}
      {s : (Bool × Bool) × (Fin (h+1) → Bool) // decide (s.1.1≠s.1.2)=true ∧ s.2 (Fin.last h)=true} where
  encode source := ⟨(source.val.1,Fin.lastCases true source.val.2),⟨source.property,by simp⟩⟩
  decode target := ⟨(target.val.1,fun i => target.val.2 i.castSucc),target.property.1⟩
  decode_encode source := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i;simp
  encode_decode target := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have restored := ILPCountBounds.rebuild h target.val.2
      rw [target.property.2] at restored
      exact restored

def witnesses (h : Nat) :
    WitnessEquiv {s : (Bool × Bool) × (Fin h → Bool) // decide (s.1.1≠s.1.2)=true}
      (Solutions problem (realize (rows h))) :=
  (extension h).trans ((endpointCodec (h+1)).restrict _ _ (fun source => by
    simp only [decide_eq_true_eq]
    exact (actual_semantics h source.2 source.1.1 source.1.2).symm))

theorem ordinary_count (h : Nat) : ILPCountBounds.models (realize (rows h))=2*2^h :=
  (NumericILP.count_of_equiv (realize (rows h)) (witnesses h) (xorEnumeration h)).trans
    (xor_enumeration_length h)

theorem count_true (h : Nat) : CountCubes.count (fun _ : Fin h → Bool => true)=2^h := by
  unfold CountCubes.count
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  exact CanonicalColumns.columns_length h

theorem per_fiber_count (h : Nat) (x y : Bool) :
    fiberCount (rows h) x y=if x≠y then 2^h else 0 := by
  unfold fiberCount
  rw [CountCubes.count_split]
  simp only [fiber_boolean,Fin.lastCases_last,Bool.and_false,Bool.and_true,
    CountCubes.count_false,Nat.zero_add]
  by_cases different : x≠y
  · rw [decide_eq_true different,ite_eq_left different]
    exact count_true h
  · simp [different]

theorem rhs_field (h : Nat) : (realize (rows h)).rhsBits=1 := by
  change SignedWidths.fieldWidth [0,-1]=1
  decide

theorem dimension (h : Nat) : (realize (rows h)).n=h+3 ∧ (realize (rows h)).rows.length=2 :=
  ⟨rfl,rfl⟩

end NPFormal.ProjectedILPNarrow
