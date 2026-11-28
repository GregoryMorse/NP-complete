import NPFormal.RetainedCores
set_option linter.unusedSimpArgs false
namespace NPFormal.PrivateUnit
open GadgetSubstitution UnitElimination

def fiberCount {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) (x : Fin n → Bool) : Nat :=
  CountCubes.count (fun y => evaluate .cnf rows (Sum.elim x y))

theorem overwrite_private {n h : Nat} (x : Fin n → Bool) (y : Fin h → Bool) (v : Fin h) (b : Bool) :
    overwrite (Sum.elim x y) (Sum.inr v) b=Sum.elim x (overwrite y v b) := by
  funext i
  cases i <;> simp [overwrite]

/-- A private unit leaves retained ports fixed. Its freed declared helper
    coordinate is an explicit reconstruction tag in every boundary fiber. -/
def fiberEquiv {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) (v : Fin h) (b : Bool)
    (unit : [⟨Sum.inr v,b⟩] ∈ rows) (x : Fin n → Bool) :
    WitnessEquiv {y // evaluate .cnf (residual (Sum.inr v) b rows) (Sum.elim x y)=true}
      ({y // evaluate .cnf rows (Sum.elim x y)=true} × Bool) :=
  ((WitnessEquiv.refl (Fin h → Bool)).restrict _ _ (fun y => by
    change evaluate .cnf (residual (Sum.inr v) b rows) (Sum.elim x y)=true ↔
      evaluate .cnf rows (Sum.elim x (overwrite y v b))=true
    rw [semantics,overwrite_private])).trans
    (forcedEquiv (fun y => evaluate .cnf rows (Sum.elim x y)=true) v b (fun y valid => by
      simpa using forces (⟨Sum.inr v,b⟩ : Signed (Sum (Fin n) (Fin h))) rows unit (Sum.elim x y) valid))

theorem count_factor {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) (v : Fin h) (b : Bool)
    (unit : [⟨Sum.inr v,b⟩] ∈ rows) (x : Fin n → Bool) :
    fiberCount (residual (Sum.inr v) b rows) x=fiberCount rows x*2 := by
  classical
  let Q := {y : Fin h → Bool // evaluate .cnf rows (Sum.elim x y)=true} × Bool
  letI : BEq Q := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq Q := {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have result := witness_count_eq (fiberEquiv rows v b unit x)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns h)
      (fun y => evaluate .cnf (residual (Sum.inr v) b rows) (Sum.elim x y)))
    ((FiniteModels.filterEnumeration (CanonicalColumns.columns h)
      (fun y => evaluate .cnf rows (Sum.elim x y))).product BooleanGadgets.boolEnumeration)
  simpa only [Enumeration.product_length,FiniteModels.filterEnumeration_length,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil,CountCubes.count,fiberCount] using result

theorem distinct_port {n : Nat} (two : 2≤n) (i : Fin n) : ∃ j : Fin n, j≠i := by
  by_cases zero : i.val=0
  · exact ⟨⟨1,by omega⟩,fun eq => by have := congrArg Fin.val eq; simp at this; omega⟩
  · exact ⟨⟨0,by omega⟩,fun eq => by have := congrArg Fin.val eq; simp at this; omega⟩

theorem boundary_unit_impossible {n h : Nat} (two : 2≤n) (rows : Formula (Sum (Fin n) (Fin h)))
    (valid : RetainedCores.ZeroHot rows) (i : Fin n) (b : Bool) (unit : [⟨Sum.inl i,b⟩] ∈ rows) : False := by
  cases b with
  | false =>
    obtain ⟨y,hy⟩ := valid.2 i
    have forced := forces (⟨Sum.inl i,false⟩ : Signed (Sum (Fin n) (Fin h))) rows unit
      (Sum.elim (fun j => j==i) y) hy
    simp at forced
  | true =>
    obtain ⟨j,ne⟩ := distinct_port two i
    obtain ⟨y,hy⟩ := valid.2 j
    have forced := forces (⟨Sum.inl i,true⟩ : Signed (Sum (Fin n) (Fin h))) rows unit
      (Sum.elim (fun k => k==j) y) hy
    have eq : i=j := by simpa using forced
    exact ne eq.symm

end NPFormal.PrivateUnit
