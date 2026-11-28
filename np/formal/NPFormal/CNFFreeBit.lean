import NPFormal.CountCubes
import NPFormal.FiniteModels
namespace NPFormal.CNFFreeBit
open GadgetSubstitution CountCubes

def rows {n : Nat} (formula : Formula (Fin n)) : Formula (Fin (n+1)) :=
  substitute (fun i => ⟨i.castSucc,true⟩) formula

theorem semantics {n : Nat} (formula : Formula (Fin n)) (a : Fin n → Bool) (b : Bool) :
    evaluate .cnf (rows formula) (Fin.lastCases b a) = evaluate .cnf formula a := by
  rw [rows,evaluate_substitute]
  have pull : pullback (fun i : Fin n => (⟨i.castSucc,true⟩ : Signed (Fin (n+1)))) (Fin.lastCases b a)=a := by
    funext i
    simp [pullback,Signed.eval]
  rw [pull]

def modelEquiv {n : Nat} (formula : Formula (Fin n)) :
    WitnessEquiv {a // evaluate .cnf (rows formula) a=true} ({a // evaluate .cnf formula a=true} × Bool) where
  encode a := (⟨fun i => a.val i.castSucc,by
    have h := semantics formula (fun i => a.val i.castSucc) (a.val (Fin.last n))
    have restore : Fin.lastCases (a.val (Fin.last n)) (fun i => a.val i.castSucc)=a.val := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [restore] at h
    rw [← h]; exact a.property⟩,a.val (Fin.last n))
  decode p := ⟨Fin.lastCases p.2 p.1.val,by rw [semantics]; exact p.1.property⟩
  decode_encode a := by
    apply Subtype.ext
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  encode_decode p := by
    apply Prod.ext
    · apply Subtype.ext; funext i; simp
    · simp

theorem count_factor {n : Nat} (formula : Formula (Fin n)) :
    count (evaluate .cnf (rows formula)) = count (evaluate .cnf formula)*2 := by
  classical
  let Q := {a : Fin n → Bool // evaluate .cnf formula a=true} × Bool
  letI : BEq Q := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq Q := {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have h := witness_count_eq (modelEquiv formula)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns (n+1)) (evaluate .cnf (rows formula)))
    ((FiniteModels.filterEnumeration (CanonicalColumns.columns n) (evaluate .cnf formula)).product BooleanGadgets.boolEnumeration)
  simpa only [Enumeration.product_length,FiniteModels.filterEnumeration_length,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil,count] using h

theorem parameters {n : Nat} (formula : Formula (Fin n)) :
    (rows formula).length=formula.length ∧ ((rows formula).map List.length).sum=(formula.map List.length).sum := by
  have h := substitution_sizes (fun i : Fin n => (⟨i.castSucc,true⟩ : Signed (Fin (n+1)))) formula
  exact ⟨h.1,congrArg List.sum h.2⟩

theorem width {n k : Nat} (formula : Formula (Fin n)) (w : ∀ row ∈ formula, row.length≤k) :
    ∀ row ∈ rows formula, row.length≤k := substitution_width _ formula k w

end NPFormal.CNFFreeBit
