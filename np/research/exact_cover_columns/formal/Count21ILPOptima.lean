import Count21Frontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.Count21ILPOptima
open ILPCountBounds Count21Payload Count21Frontier

abbrev Coordinates := Nat × Nat × Nat × Nat × Nat

def coordinates (p : BinaryILP.Instance) : Coordinates :=
  (p.n,p.rows.length,BinaryILP.nonzeros p,p.coefficientBits,p.rhsBits)

def Componentwise (a b : Coordinates) : Prop :=
  a.1≤b.1 ∧ a.2.1≤b.2.1 ∧ a.2.2.1≤b.2.2.1 ∧ a.2.2.2.1≤b.2.2.2.1 ∧ a.2.2.2.2≤b.2.2.2.2

instance (a b : Coordinates) : Decidable (Componentwise a b) := by
  unfold Componentwise
  infer_instance

def Dominates (a b : BinaryILP.Instance) : Prop :=
  a.n≤b.n ∧ a.rows.length≤b.rows.length ∧ BinaryILP.nonzeros a≤BinaryILP.nonzeros b ∧
    a.coefficientBits≤b.coefficientBits ∧ a.rhsBits≤b.rhsBits

theorem dominates_trans {a b c : BinaryILP.Instance} (left : Dominates a b) (right : Dominates b c) :
    Dominates a c := by
  obtain ⟨n₁,m₁,z₁,a₁,b₁⟩ := left
  obtain ⟨n₂,m₂,z₂,a₂,b₂⟩ := right
  exact ⟨Nat.le_trans n₁ n₂,Nat.le_trans m₁ m₂,Nat.le_trans z₁ z₂,
    Nat.le_trans a₁ a₂,Nat.le_trans b₁ b₂⟩

theorem payload_mono {a b : BinaryILP.Instance} (better : Dominates a b) :
    BinaryILP.payload a≤BinaryILP.payload b := by
  obtain ⟨n,m,_,A,B⟩ := better
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul n m) A) (Nat.mul_le_mul m B)

theorem one_row_dominates (a b : BinaryILP.Instance) (ca : models a=21) (cb : models b=21)
    (ma : a.rows.length=1) (mb : b.rows.length=1) (n : a.n≤b.n)
    (A : a.coefficientBits≤b.coefficientBits) (B : a.rhsBits≤b.rhsBits) : Dominates a b := by
  have nnz : BinaryILP.nonzeros a≤BinaryILP.nonzeros b := by
    rw [one_row_nonzeros a ca ma,one_row_nonzeros b cb mb]
    exact n
  exact ⟨n,by simp [ma,mb],nnz,A,B⟩

theorem product_sizes : exactProduct.n=5 ∧ exactProduct.rows.length=2 ∧
    BinaryILP.nonzeros exactProduct=5 ∧ exactProduct.coefficientBits=1 ∧ exactProduct.rhsBits=1 := by decide

theorem small_fields : exactOneRow.coefficientBits=3 ∧ exactOneRow.rhsBits=1 := by
  have rhs : exactOneRow.rhsBits=1 := by
    change SignedWidths.fieldWidth [0]=1
    rw [SignedWidths.field_singleton,SignedWidths.zero_width]
  have payload := exact_one_row_attained.2.2
  change 5*1*exactOneRow.coefficientBits+1*exactOneRow.rhsBits=16 at payload
  rw [rhs] at payload
  exact ⟨by omega,rhs⟩

def exactPoints : List BinaryILP.Instance :=
  [exactProduct,exactOneRow,rowTarget tenWeights (-8),rowTarget mixedTwentyWeights 0,
   rowTarget unitTwentyWeights (-19)]

theorem row_coordinates (weights : List Int) (rhs : Int) :
    coordinates (rowTarget weights rhs)=
      (weights.length,1,(weights.filter (fun z => decide (z≠0))).length,
        SignedWidths.fieldWidth weights,SignedWidths.width rhs) := by
  obtain ⟨n,m,z,a,b,_⟩ := row_target_sizes weights rhs
  simp only [coordinates,n,m,z,a,b]

def exactVectors : List Coordinates :=
  [(5,2,5,1,1),(5,1,5,3,1),(10,1,10,2,4),(20,1,20,2,1),(20,1,20,1,6)]

theorem exact_point_vectors : exactPoints.map coordinates=exactVectors := by
  have product : coordinates exactProduct=(5,2,5,1,1) := by
    obtain ⟨n,m,z,a,b⟩ := product_sizes
    simp only [coordinates,n,m,z,a,b]
  have small : coordinates exactOneRow=(5,1,5,3,1) := by
    have support := one_row_nonzeros exactOneRow exact_one_row_attained.1 rfl
    simp only [coordinates,support,small_fields.1,small_fields.2] <;> rfl
  simp only [exactPoints,exactVectors,List.map_cons,List.map_nil,product,small,row_coordinates,
    ten_fields.1,ten_fields.2,mixed_twenty_fields.1,mixed_twenty_fields.2,
    unit_twenty_fields.1,unit_twenty_fields.2] <;> rfl

theorem exact_frontier_incomparable :
    exactPoints.Pairwise (fun a b => ¬Dominates a b ∧ ¬Dominates b a) := by
  have vectors : exactVectors.Pairwise (fun a b => ¬Componentwise a b ∧ ¬Componentwise b a) := by decide
  rw [← exact_point_vectors,List.pairwise_map] at vectors
  exact vectors

theorem exact_frontier_covers (p : BinaryILP.Instance) (count : models p=21) :
    ∃ q∈exactPoints, models q=21 ∧ Dominates q p := by
  have b : 1≤p.rhsBits := p.rhsPositive
  have a : 1≤p.coefficientBits := p.coefficientPositive
  by_cases one : p.rows.length=1
  · rcases (exact_one_row_frontier p count one).2 with big | medium | wide | units
    · refine ⟨exactOneRow,by simp [exactPoints],exact_one_row_attained.1,?_⟩
      apply one_row_dominates _ _ exact_one_row_attained.1 count rfl one big.1
      · rw [small_fields.1]; exact big.2
      · rw [small_fields.2]; exact b
    · refine ⟨rowTarget tenWeights (-8),by simp [exactPoints],ten_attained_count,?_⟩
      have sizes := row_target_sizes tenWeights (-8)
      apply one_row_dominates _ _ ten_attained_count count rfl one medium.1
      · rw [sizes.2.2.2.1,ten_fields.1]; exact medium.2.1
      · rw [sizes.2.2.2.2.1,ten_fields.2]; exact medium.2.2
    · refine ⟨rowTarget mixedTwentyWeights 0,by simp [exactPoints],mixed_twenty_attained_count,?_⟩
      have sizes := row_target_sizes mixedTwentyWeights 0
      apply one_row_dominates _ _ mixed_twenty_attained_count count rfl one wide.1
      · rw [sizes.2.2.2.1,mixed_twenty_fields.1]; exact wide.2
      · rw [sizes.2.2.2.2.1,mixed_twenty_fields.2]; exact b
    · refine ⟨rowTarget unitTwentyWeights (-19),by simp [exactPoints],unit_twenty_attained_count,?_⟩
      have sizes := row_target_sizes unitTwentyWeights (-19)
      apply one_row_dominates _ _ unit_twenty_attained_count count rfl one units.1
      · rw [sizes.2.2.2.1,unit_twenty_fields.1]; exact a
      · rw [sizes.2.2.2.2.1,unit_twenty_fields.2]; exact units.2
  · have atLeastOne := rows_required p 1 (by simpa using count)
    obtain ⟨N,M,Z,_⟩ := exact_multiple_rows p count (by omega)
    obtain ⟨n,m,z,coeff,rhs⟩ := product_sizes
    refine ⟨exactProduct,by simp [exactPoints],exact_attained.1,?_⟩
    exact ⟨by simpa only [n] using N,by simpa only [m] using M,by simpa only [z] using Z,
      by simpa only [coeff] using a,by simpa only [rhs] using b⟩

theorem compression_dominates (p : BinaryILP.Instance) : Dominates (ILPColumnCompression.emit p) p := by
  obtain ⟨dimension,rows,nonzeros⟩ := ILPColumnCompression.dimensions p
  obtain ⟨a,b⟩ := ILPColumnCompression.field_bounds p
  exact ⟨by omega,by omega,by omega,a,b⟩

theorem strict_useful_frontier (p : BinaryILP.Instance) (factor : Nat) (strict : 1<factor)
    (count : models p=21*factor) :
    (models (negativeOR 6)=21*3 ∧ Dominates (negativeOR 6) p) ∨
    (∃ q, models q=21 ∧ Dominates q p ∧ BinaryILP.payload q<BinaryILP.payload p) := by
  by_cases dense : 6≤BinaryILP.nonzeros p
  · apply Or.inl
    refine ⟨strict_attained.1,?_⟩
    have n := strict_variables p factor strict count
    have rows := rows_required p factor count
    obtain ⟨vars,m,nnz,a,b,_⟩ := negative_parameters 6
    exact ⟨by simpa only [vars] using n,by simpa only [m] using rows,by simpa only [nnz] using dense,
      by simpa only [a] using Nat.succ_le_of_lt p.coefficientPositive,
      by simpa only [b] using Nat.succ_le_of_lt p.rhsPositive⟩
  · apply Or.inr
    obtain ⟨exactCount,smaller⟩ := strict_sparse_compression p factor strict count (by omega)
    exact ⟨ILPColumnCompression.emit p,exactCount,compression_dominates p,smaller⟩

theorem strict_portfolio_covers (p : BinaryILP.Instance) (factor : Nat) (strict : 1<factor)
    (count : models p=21*factor) :
    (models (negativeOR 6)=21*3 ∧ Dominates (negativeOR 6) p) ∨
    (∃ q∈exactPoints, models q=21 ∧ Dominates q p ∧ BinaryILP.payload q<BinaryILP.payload p) := by
  rcases strict_useful_frontier p factor strict count with dense | ⟨compressed,exactCount,smaller,payload⟩
  · exact Or.inl dense
  · obtain ⟨q,member,exactCount',dominates⟩ := exact_frontier_covers compressed exactCount
    exact Or.inr ⟨q,member,exactCount',dominates_trans dominates smaller,
      Nat.lt_of_le_of_lt (payload_mono dominates) payload⟩

end NPFormal.Count21ILPOptima
