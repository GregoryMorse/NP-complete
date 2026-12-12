import SetRelationILP
import NPFormal.ILPCountBounds
import NPFormal.ILPCosts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SetRelationExtremes
open BinaryILP SetRelationILP

def cube (n : Nat) : BinaryILP.Instance := pack n []

theorem full_cube (n : Nat) : ILPCountBounds.models (cube n)=2^n := by
  change ((CanonicalColumns.columns n).values.filter (fun _ => true)).length=2^n
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  exact CanonicalColumns.columns_length n

theorem actual_cube (p : SetPackingBridge.Instance) (labels : List (Fin p.elements))
    (zero : p.bound≤0) (disjoint : activeSupports (incidence p) labels=[]) :
    packingOutput p labels=cube p.rows := by
  have fits : ¬ (p.rows : Int)<p.bound := by omega
  have trivial : ¬ 0<p.bound := by omega
  simp only [packingOutput,ite_eq_right fits,packingLive,packingRows,disjoint,List.map_nil,
    ite_eq_right trivial,List.nil_append]
  rfl

theorem cube_minimum (n : Nat) (target : BinaryILP.Instance) (many : 2^n≤ILPCountBounds.models target) :
    ILPCosts.Below (cube n) target := by
  have capacity : ILPCountBounds.models target≤2^target.n := CountCubes.count_le (ILPCountBounds.truth target)
  have variables := (Nat.pow_le_pow_iff_right (by decide : 1<(2 : Nat))).mp (Nat.le_trans many capacity)
  exact ⟨variables,Nat.zero_le _,Nat.zero_le _,target.coefficientPositive,target.rhsPositive,Nat.zero_le _⟩

theorem exact_minimum (p : SetPackingBridge.Instance) (labels : List (Fin p.elements))
    (zero : p.bound≤0) (disjoint : activeSupports (incidence p) labels=[])
    (target : BinaryILP.Instance)
    (equal : ILPCountBounds.models target=ILPCountBounds.models (packingOutput p labels)) :
    ILPCosts.Below (packingOutput p labels) target := by
  rw [actual_cube p labels zero disjoint,full_cube] at equal
  rw [actual_cube p labels zero disjoint]
  exact cube_minimum p.rows target (Nat.le_of_eq equal.symm)

theorem strict_minimum (n q : Nat) (target : BinaryILP.Instance)
    (strict : 1<q) (scaled : ILPCountBounds.models target=2^n*q) :
    ILPCosts.Below (cube (n+1)) target := by
  apply cube_minimum
  rw [scaled,Nat.pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem strict_attained (n : Nat) : ILPCountBounds.models (cube (n+1))=2^n*2 := by
  rw [full_cube,Nat.pow_succ]

theorem decision_attained (n : Nat) :
    Nonempty (Solutions BinaryILP.problem (cube n)) ↔
      Nonempty (Solutions BinaryILP.problem trueInstance) :=
  ⟨fun _ => ⟨⟨emptyWord,true_accepts _⟩⟩,fun _ => ⟨⟨fun _ => false,rfl⟩⟩⟩

theorem obstruction_minimum (p : SetPackingBridge.Instance) (labels : List (Fin p.elements))
    (tooHigh : (p.rows : Int)<p.bound) (target : BinaryILP.Instance) (empty : ∀ w, ¬accepts target w) :
    ILPCosts.Below (packingOutput p labels) target := by
  rw [packingOutput,ite_eq_left tooHigh]
  exact ILPCosts.false_minimum target empty

end NPFormal.SetRelationExtremes
