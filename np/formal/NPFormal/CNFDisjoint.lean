import NPFormal.SupportCompression
namespace NPFormal.CNFDisjoint
open GadgetSubstitution CountCubes SupportCompression

def pairModels {A B : Type} (p : A → Prop) (q : B → Prop) :
    WitnessEquiv {ab : A × B // p ab.1 ∧ q ab.2} ({a // p a} × {b // q b}) where
  encode ab := (⟨ab.val.1,ab.property.1⟩,⟨ab.val.2,ab.property.2⟩)
  decode ab := ⟨(ab.1.val,ab.2.val),ab.1.property,ab.2.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem evaluate_append {n : Nat} (a b : Formula (Fin n)) (x : Fin n → Bool) :
    evaluate .cnf (a++b) x = (evaluate .cnf a x && evaluate .cnf b x) := by
  simp [evaluate,List.all_append]

theorem evaluate_members {V : Type} (kind : Kind) (left right : Formula V)
    (same : ∀ row, row ∈ left ↔ row ∈ right) : evaluate kind left=evaluate kind right := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [evaluate,List.all_eq_true]
  exact ⟨fun h row hr => h row ((same row).mpr hr),fun h row hr => h row ((same row).mp hr)⟩

/-- A declared coordinate split gives a model product, including every free
    coordinate in the complement. No solution multiplicity is discarded. -/
def modelEquiv {n : Nat} (p : Fin n → Bool) (lp : 0<size p) (rp : 0<size (fun i => !p i))
    (left right : Formula (Fin n))
    (usedLeft : ∀ row ∈ left, ∀ l ∈ row, p l.var=true)
    (usedRight : ∀ row ∈ right, ∀ l ∈ row, (!p l.var)=true) :
    WitnessEquiv {x // evaluate .cnf (left++right) x=true}
      ({a // evaluate .cnf (compress p lp left) a=true} ×
        {b // evaluate .cnf (compress (fun i => !p i) rp right) b=true}) :=
  ((split p).restrict _ _ (fun x => by
    change evaluate .cnf (left++right) x=true ↔
      evaluate .cnf (compress p lp left) (restrict p x)=true ∧
      evaluate .cnf (compress (fun i => !p i) rp right) (restrict (fun i => !p i) x)=true
    rw [evaluate_append,semantics p lp left usedLeft,semantics (fun i => !p i) rp right usedRight]
    simp only [Bool.and_eq_true])).trans (pairModels _ _)

theorem count_product {n : Nat} (p : Fin n → Bool) (lp : 0<size p) (rp : 0<size (fun i => !p i))
    (left right : Formula (Fin n))
    (usedLeft : ∀ row ∈ left, ∀ l ∈ row, p l.var=true)
    (usedRight : ∀ row ∈ right, ∀ l ∈ row, (!p l.var)=true) :
    count (evaluate .cnf (left++right)) = count (evaluate .cnf (compress p lp left)) *
      count (evaluate .cnf (compress (fun i => !p i) rp right)) := by
  classical
  let Q := {a // evaluate .cnf (compress p lp left) a=true} ×
    {b // evaluate .cnf (compress (fun i => !p i) rp right) b=true}
  letI : BEq Q := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq Q := {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have h := witness_count_eq (modelEquiv p lp rp left right usedLeft usedRight)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (evaluate .cnf (left++right)))
    ((FiniteModels.filterEnumeration (CanonicalColumns.columns (size p)) (evaluate .cnf (compress p lp left))).product
      (FiniteModels.filterEnumeration (CanonicalColumns.columns (size (fun i => !p i))) (evaluate .cnf (compress (fun i => !p i) rp right))))
  simpa only [Enumeration.product_length,FiniteModels.filterEnumeration_length,count] using h

theorem selected_positive {n : Nat} (p : Fin n → Bool) (i : Fin n) (hi : p i=true) : 0<size p :=
  List.length_pos_of_mem ((selected p).complete ⟨i,hi⟩)

end NPFormal.CNFDisjoint
