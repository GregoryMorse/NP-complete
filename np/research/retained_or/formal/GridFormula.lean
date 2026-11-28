import GridLocal
import NPFormal.FiniteCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GridFormula
open GadgetSubstitution ForwardBlocks

abbrev Clause (n : Nat) := List (Signed (Fin n))

def litValues {n : Nat} (row : Clause n) (x : Fin n → Bool) : Fin row.length → Bool :=
  fun i => (row.get i).eval x

def rowTruth {n : Nat} (row : Clause n) (x : Fin n → Bool) : Prop := ∃ p,litValues row x p=true

theorem source_iff {n : Nat} (cs : Formula (Fin n)) (x : Fin n → Bool) :
    evaluate .cnf cs x=true ↔ ∀ row∈cs,rowTruth row x := by
  simp only [evaluate,List.all_eq_true,GadgetSubstitution.rowTruth,List.any_map,Function.comp_def,id_eq,rowTruth,litValues]
  constructor
  · intro each row found
    obtain ⟨lit,mem,yes⟩ := List.any_eq_true.mp (each row found)
    obtain ⟨i,same⟩ := List.mem_iff_get.mp mem
    exact ⟨i,same ▸ yes⟩
  · intro each row found
    obtain ⟨i,yes⟩ := each row found
    exact List.any_eq_true.mpr ⟨row.get i,List.mem_iff_get.mpr ⟨i,rfl⟩,yes⟩

private def narrow {n : Nat} (row : Clause n) : Block n :=
  ⟨0,substitute (fun v => ⟨.inl v,true⟩) [row]⟩

private theorem narrow_iff {n : Nat} (row : Clause n) (x : Fin n → Bool) (y : Fin 0 → Bool) :
    evaluate .cnf (narrow row).rows (Sum.elim x y)=true ↔ rowTruth row x := by
  change evaluate .cnf (substitute (fun i => ⟨.inl i,true⟩) [row]) (Sum.elim x y)=true ↔ _
  rw [evaluate_substitute]
  change evaluate .cnf [row] x=true ↔ _
  simpa only [List.mem_singleton,forall_eq] using (source_iff [row] x)

private def narrowWitness {n : Nat} (row : Clause n) (x : Fin n → Bool) (good : rowTruth row x) :
    WitnessEquiv Unit (Fibre (narrow row) x) where
  encode _ := ⟨Fin.elim0,(narrow_iff row x _).mpr good⟩
  decode _ := ()
  decode_encode u := by cases u; rfl
  encode_decode w := by apply Subtype.ext; funext i; exact Fin.elim0 i

private def wide {n : Nat} (row : Clause n) (shape : GridLocal.Shape row.length) (first : Bool) : Block n :=
  ⟨GridLocal.helperCount shape.r shape.s,
    substitute (PrivateLayout.wire row.get) (GridLocal.grid row.length shape.r shape.s first).rows⟩

private def wideWitness {n : Nat} (row : Clause n) (shape : GridLocal.Shape row.length) (first : Bool)
    (x : Fin n → Bool) : WitnessEquiv (Fibre (wide row shape first) x)
      (Fibre (GridLocal.grid row.length shape.r shape.s first) (litValues row x)) :=
  (WitnessEquiv.refl _).restrict _ _ (fun y => by
    change evaluate .cnf (substitute (PrivateLayout.wire row.get) (GridLocal.grid row.length shape.r shape.s first).rows)
        (Sum.elim x y)=true ↔ _
    have same := PrivateLayout.wire_semantics row.get (GridLocal.grid row.length shape.r shape.s first).rows x
      (show Fin (GridLocal.helperCount shape.r shape.s) → Bool from y)
    exact ⟨fun h => same.symm.trans h,fun h => same.trans h⟩)

def plan {n : Nat} (first : Bool) (row : Clause n) : Block n :=
  if small : row.length≤3 then narrow row else wide row (GridLocal.balanced row.length (by omega)) first

theorem row_sound {n : Nat} (first : Bool) (row : Clause n) (x : Fin n → Bool)
    (target : Fibre (plan first row) x) : rowTruth row x := by
  unfold plan at target
  split at target
  · exact (narrow_iff row x _).mp target.property
  · exact GridLocal.applicable first _ ((wideWitness row _ first x).encode target)

def row_exact {n : Nat} (row : Clause n) (x : Fin n → Bool) (good : rowTruth row x) :
    WitnessEquiv Unit (Fibre (plan true row) x) := by
  unfold plan
  split
  · exact narrowWitness row x good
  · rename_i long
    let shape := GridLocal.balanced row.length (by omega)
    exact (GridLocal.exactWitness (litValues row x) shape.cover good).trans (wideWitness row shape true x).symm

def row_decision {n : Nat} (row : Clause n) (x : Fin n → Bool) (good : rowTruth row x) :
    Fibre (plan false row) x := by
  unfold plan
  split
  · exact (narrowWitness row x good).encode ()
  · rename_i long
    let shape := GridLocal.balanced row.length (by omega)
    let found := GridSelection.earliest (litValues row x) good
    exact (wideWitness row shape false x).decode
      ((GridLocal.decisionWitness (litValues row x) shape.cover).encode ⟨found.val,found.property.1⟩)

theorem plan_width {n : Nat} (first : Bool) (row : Clause n) : ClauseCosts.width (plan first row).rows≤3 := by
  by_cases small : row.length≤3
  · rw [plan,dite_eq_left small]
    simpa [narrow,substitute,ClauseCosts.width] using small
  · rw [plan,dite_eq_right small]
    exact (by simpa only [wide,GridLocal.grid,ClauseCosts.width_substitute] using
      (GridRows.costs row.length (GridLocal.balanced row.length (by omega)).r
        (GridLocal.balanced row.length (by omega)).s first).2.2)

def compiled {n : Nat} (first : Bool) (cs : Formula (Fin n)) : Block n := concat (cs.map (plan first))

abbrev Source {n : Nat} (cs : Formula (Fin n)) := {x : Fin n → Bool // evaluate .cnf cs x=true}

theorem sound {n : Nat} {first : Bool} {cs : Formula (Fin n)} (x : Fin n → Bool)
    (w : Fibre (compiled first cs) x) : evaluate .cnf cs x=true := by
  apply (source_iff cs x).mpr
  intro row found
  obtain ⟨localModel⟩ := project x (cs.map (plan first)) w _ (List.mem_map.mpr ⟨row,found,rfl⟩)
  exact row_sound first row x localModel

def exactStructured {n : Nat} (cs : Formula (Fin n)) :
    WitnessEquiv (Source cs) ((x : Fin n → Bool) × Fibre (compiled true cs) x) where
  encode x := ⟨x.val,(witnesses x.val cs (plan true) (fun r found =>
    row_exact r x.val ((source_iff cs x.val).mp x.property r found))).encode ()⟩
  decode y := ⟨y.1,sound y.1 y.2⟩
  decode_encode _ := rfl
  encode_decode y := by
    let unique := witnesses y.1 cs (plan true) (fun r found =>
      row_exact r y.1 ((source_iff cs y.1).mp (sound y.1 y.2) r found))
    change (⟨y.1,unique.encode ()⟩ : (x : Fin n → Bool) × Fibre (compiled true cs) x)=y
    have same : unique.encode ()=y.2 := by
      have law := unique.encode_decode y.2
      cases unique.decode y.2
      exact law
    exact congrArg (Sigma.mk y.1) same

def decisionStructured {n : Nat} (cs : Formula (Fin n)) (x : Source cs) : Fibre (compiled false cs) x.val :=
  pack x.val cs (plan false) (fun r found => row_decision r x.val ((source_iff cs x.val).mp x.property r found))

theorem compiled_parameters {n : Nat} (cs : Formula (Fin n)) (first : Bool) :
    (compiled first cs).helpers=(cs.map fun row => (plan first row).helpers).sum ∧
      (compiled first cs).rows.length=(cs.map fun row => (plan first row).rows.length).sum ∧
      ClauseCosts.cost id (compiled first cs).rows=(cs.map fun row => ClauseCosts.cost id (plan first row).rows).sum ∧
      ClauseCosts.width (compiled first cs).rows≤3 := by
  have sizes := parameters (cs.map (plan first))
  rw [List.map_map,List.map_map,List.map_map] at sizes
  exact ⟨sizes.1,sizes.2.1,sizes.2.2,width _ 3 (fun b found => by
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp found
    exact plan_width first row)⟩

end NPFormal.GridFormula
