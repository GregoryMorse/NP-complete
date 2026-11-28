import NPFormal.FiniteModels
import NPFormal.Composition
set_option linter.unusedSimpArgs false

namespace NPFormal.FlatPadding
open Complexity.SAT

/-- Increasing the declared finite domain leaves all old variable IDs intact.
    The fresh final coordinate is an explicit global count tag. -/
theorem semantics (n : Nat) (cs : Complexity.SAT.CNF) (below : FlatCompiler.Below n cs)
    (a : Fin n → Bool) (b : Bool) :
    evalCNF (PalomarBridge.extend (Fin.lastCases b a)) cs =
      evalCNF (PalomarBridge.extend a) cs := by
  have same : ∀ i, i<n → PalomarBridge.extend (Fin.lastCases b a) i=PalomarBridge.extend a i := by
    intro i hi
    simp only [PalomarBridge.extend,dite_eq_left hi,dite_eq_left (Nat.lt_trans hi (Nat.lt_succ_self n))]
    change Fin.lastCases b a (⟨i,hi⟩ : Fin n).castSucc = a ⟨i,hi⟩
    exact Fin.lastCases_castSucc _
  exact (FlatCompiler.source_congr n cs _ _ below same).1

def witnesses (n : Nat) (cs : Complexity.SAT.CNF) (below : FlatCompiler.Below n cs) :
    WitnessEquiv (FiniteModels.Model (n+1) cs) (FiniteModels.Model n cs × Bool) where
  encode w := (⟨fun i => w.val i.castSucc,by
    have h := semantics n cs below (fun i => w.val i.castSucc) (w.val (Fin.last n))
    have restore : Fin.lastCases (w.val (Fin.last n)) (fun i => w.val i.castSucc)=w.val := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [restore] at h
    rw [← h]
    exact w.property⟩,w.val (Fin.last n))
  decode w := ⟨Fin.lastCases w.2 w.1.val,by rw [semantics n cs below]; exact w.1.property⟩
  decode_encode w := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  encode_decode w := by
    apply Prod.ext
    · apply Subtype.ext; funext i; simp
    · simp

theorem count_factor (n : Nat) (cs : Complexity.SAT.CNF) (below : FlatCompiler.Below n cs) :
    EncodingBounds.modelCount (n+1) cs = EncodingBounds.modelCount n cs*2 := by
  classical
  letI : BEq (FiniteModels.Model n cs × Bool) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (FiniteModels.Model n cs × Bool) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have h := witness_count_eq (witnesses n cs below) (FiniteModels.enumeration (n+1) cs)
    ((FiniteModels.enumeration n cs).product BooleanGadgets.boolEnumeration)
  simpa only [FiniteModels.enumeration_length,Enumeration.product_length,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil] using h

end NPFormal.FlatPadding
